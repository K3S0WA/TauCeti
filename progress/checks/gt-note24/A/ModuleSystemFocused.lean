import Lean

open Lean

/-- Read `isModule` out of `modData` in its own frame. -/
@[noinline] def getIsModule (modData : Lean.ModuleData) : BaseIO Bool :=
  return modData.isModule

/-- Did module `m` opt into the module system? -/
def moduleIsOptedIn (m : Name) : IO (Option Bool) := do
  let olean ← findOLean m
  if !(← olean.pathExists) then return none
  let (data, region) ← readModuleData olean
  let isModule ← getIsModule data
  unsafe region.free
  return some isModule

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules := #[`TauCeti.Geometry.Diffeomorphism.SmoothApprox]
  let mut bad : Array Name := #[]
  for m in modules do
    match ← moduleIsOptedIn m with
    | some true => pure ()
    | some false => bad := bad.push m
    | none => IO.eprintln s!"module-system: no `.olean` for {m}"
              bad := bad.push m
  if bad.isEmpty then
    IO.println s!"module-system: all {modules.size} TauCeti module(s) opt into the module system."
    return 0
  else
    IO.eprintln s!"module-system: {bad.size} module(s) do not opt into the module system."
    return 1
