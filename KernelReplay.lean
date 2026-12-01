import LeanChecker

open Lean

/-! Replays one compiled module in the Lean kernel, using the pinned `leanchecker`. -/

unsafe def replayExactModule : IO Unit := do
  initSearchPath (← findSysroot)
  let some name ← IO.getEnv "REPLAY_MODULE"
    | throw (IO.userError "Set REPLAY_MODULE to a module name")
  replayFromImports name.toName

#eval replayExactModule
