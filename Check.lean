import MathlibOnly.Results

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_1_1

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_1_2

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_1_3

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_1_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_1_4

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_1_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_1_6

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_1_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_1_7

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_11_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_11_5

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_12_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_12_2

/-- info: 'PLaplaceGenus.MathlibOnly.theorem_A_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PLaplaceGenus.MathlibOnly.theorem_A_1

namespace PLaplaceGenus.Validation

open Lean

/-- Follow constants in a statement and its definitions, including inserted
instance arguments. The proof bodies of lemmas are checked by the axiom audit. -/
private partial def checkStatementDeps (env : Environment) (theoremName : Name)
    (seen : NameSet) (pending : List Name) : Except String Unit := do
  match pending with
  | [] => return ()
  | name :: rest =>
    if seen.contains name then
      checkStatementDeps env theoremName seen rest
    else
      let some info := env.find? name | throw s!"Unknown constant {name} in {theoremName}"
      let owner := (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!
      if owner.any (fun moduleName => moduleName.getRoot == `TauCeti) then
        throw s!"{theoremName} depends on {name} from {owner.getD .anonymous}"
      let dependencies := info.type.getUsedConstantsAsSet.toList
      let definitions := match info with
        | .defnInfo defn => defn.value.getUsedConstantsAsSet.toList
        | .opaqueInfo defn => defn.value.getUsedConstantsAsSet.toList
        | .inductInfo induct => induct.ctors
        | _ => []
      checkStatementDeps env theoremName (seen.insert name) (definitions ++ dependencies ++ rest)

run_cmd do
  let env ← getEnv
  for name in [`PLaplaceGenus.MathlibOnly.theorem_1_1, `PLaplaceGenus.MathlibOnly.theorem_1_2,
      `PLaplaceGenus.MathlibOnly.theorem_1_3, `PLaplaceGenus.MathlibOnly.theorem_1_4,
      `PLaplaceGenus.MathlibOnly.theorem_1_6, `PLaplaceGenus.MathlibOnly.theorem_1_7,
      `PLaplaceGenus.MathlibOnly.theorem_11_5, `PLaplaceGenus.MathlibOnly.theorem_12_2,
      `PLaplaceGenus.MathlibOnly.theorem_A_1] do
    let some (.thmInfo result) := env.find? name | throwError m!"Missing theorem {name}"
    if let .error message := checkStatementDeps env name {} result.type.getUsedConstantsAsSet.toList then
      logError message

end PLaplaceGenus.Validation
