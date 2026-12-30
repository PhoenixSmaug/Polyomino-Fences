import Fences.GeneralAll
import Fences.LimitShapeAll
/-! Prints the main statements and fails if a theorem of this folder uses an axiom other than propext, Classical.choice, Quot.sound. -/
open Fences
#check @general_disc
#check @general_gap
#check @general_subballistic
#check @general_small
#check @general_upper
#check @general_upper_area
#check @limit_exact
#check @limit_iff
#check @limit_local
#check @limit_two
#check @limit_pattern
#check @limit_window
#check @limit_symm
#check @limit_regular
#check @limit_phi
#check @limit_phi_cond
#check @limit_glue
#check @limit_nogo
#check @limit_tilt
#check @limit_avg
#check @limit_inf
#check @limit_UH
#check @limit_K
#check @limit_ang
#check @limit_vertex
#check @limit_shrink
#check @limit_simon
#check @limit_rp
#check @limit_rigid
#check @limit_kappa
#check @limit_sharp
#check @limit_family
#check @limit_sector_lemma
#check @limit_finite
#check @limit_sector
#check @limit_complex
#check @limit_ff
#check @limit_zc
#check @limit_prop
#check @limit_ref
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (c, i) in env.constants.map₁.toList do
    if let some k := env.getModuleIdxFor? c then
      if (`Fences).isPrefixOf env.header.moduleNames[k.toNat]! then
        if i matches .axiomInfo _ then throwError "axiom {c} in this folder"
        if i matches .thmInfo _ then
          n := n + 1
          for a in ← liftCoreM (collectAxioms c) do
            unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do throwError "{c} uses the axiom {a}"
  logInfo m!"{n} theorems; all of them use only the axioms propext, Classical.choice, Quot.sound"
