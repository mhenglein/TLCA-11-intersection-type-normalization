import Lean
import FrontierResearch

open Lean Elab Command

set_option maxHeartbeats 3000000 in
run_cmd do
  let text ← IO.FS.readFile "audit.json"
  let json ← ofExcept (Json.parse text)
  let rows ← ofExcept (json.getObjVal? "declarations" >>= Json.getArr?)
  let env ← getEnv
  let mut data := #[]
  for row in rows do
    let s ← ofExcept (row.getObjValAs? String "name")
    let n := s.toName
    let some idx := env.getModuleIdxFor? n | throwError "no module"
    let md := env.header.moduleNames[idx.toNat]!.toString
    let path := (if md.startsWith "OneRedex" then "standalone/" else "formal/") ++
      md.replace "." "/" ++ ".lean"
    let some ranges ← findDeclarationRanges? n | throwError "missing range: {n}"
    let ty := (← getConstInfo n).type
    let type ← liftTermElabM do
      pure (← Meta.ppExpr ty).pretty
    data := data.push (Json.mkObj [
      ("name", toJson s),
      ("file", toJson path),
      ("line", toJson ranges.selectionRange.pos.line),
      ("type", toJson type)
    ])
  IO.println (Json.arr data).pretty
