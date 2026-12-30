/-! (untrusted) prints Lean source: the check for small n split into steps with literal results. Appended to the data by stage.sh -/
namespace Fences
def sI (z : Int) : String := if z < 0 then s!"({z})" else toString z
def sL {α} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"
def sTup (t : Tup) : String := s!"⟨{t.a}, {t.c}, {sI t.D}, {t.B}, {sI t.d}⟩"
def sSO (o : SO) : String := s!"⟨{o.g}, {sI o.y}, {o.code}, {sI o.D}, {o.B}, {sI o.d}⟩"
def sSt (s : St) : String := s!"⟨{s.code}, {sI s.D}, {s.B}, {sI s.d}, {sI s.p}⟩"
def sItem (i : Item) : String := s!"⟨{i.m}, {sSO i.b}, {sL sSO i.devs}⟩"

def stage (n : Nat) (P : Par) (A R : Nat) (cert : List (List Cls × List Int)) (br : List Int) : IO Unit := do
  let ks := repsN n
  let os := ks.map fun k => (optsFree (decodeN n k)).getD []
  IO.println s!"def ks : List Nat := {ks}"
  IO.println "theorem hks : repsN n = ks := by decide +kernel"
  for (o, j) in os.zipIdx do
    IO.println s!"def o{j} : List Tup := {sL sTup o}"
    IO.println s!"theorem ho{j} : optsFree (decodeN n {ks[j]!}) = some o{j} := by decide +kernel"
  let idx := List.range ks.length
  IO.println s!"def os : List (List Tup) := {sL (fun j => s!"o{j}") idx}"
  IO.println s!"theorem hos : List.Forall₂ (fun k o => optsFree (decodeN n k) = some o) ks os := {String.join (idx.map fun j => s!".cons ho{j} <| ")}.nil"
  IO.println "theorem hpar : parOK P A n os = true := by decide +kernel"
  let tys := os.map fun l => l.map P.so
  for (t, j) in tys.zipIdx do
    IO.println s!"def t{j} : List SO := {sL sSO t}"
    IO.println s!"theorem ht{j} : o{j}.map P.so = t{j} := by decide +kernel"
  IO.println s!"def tys : List (Nat × List SO) := {sL (fun j => s!"(1, t{j})") idx}"
  IO.println s!"theorem htys : (os.map fun l => (1, l.map P.so)) = tys := by simp only [os, tys, List.map_cons, List.map_nil, {", ".intercalate (idx.map fun j => s!"ht{j}")}]"
  let ty : List (Nat × List SO) := tys.map fun t => (1, t)
  for ((l, u), v) in (br.zip br.tail).zipIdx do
    let lam := l + u
    let bud := (ty.map fun t => (t.1 : Int) * (bestO lam (t.2.headD default) t.2).score lam).sum + 32 * P.H * P.mu - l * u - 64 * P.H * P.T
    if bud < 0 then
      IO.println s!"theorem iv{v} : IntervalOK P A tys 0 {sI l} {sI u} := interval_empty (by decide +kernel)"
    else
      let nm := s!"v{v}"
      let items := ty.map (mkItem lam bud)
      let t0 := (Array.replicate (4 * R + 4) (bud + 1)).setIfInBounds (2 * R) 0
      let w := Nat.log2 (bud + 1).toNat + 1
      let pack := fun (t : Array Int) => t.toList.foldr (fun v (acc : Nat) => acc * 2 ^ w + v.toNat) 0
      let its := (tables lam R (bud + 1) t0 (items.filter fun i => !i.devs.isEmpty)).2
      let k := its.length
      for (t, j) in ((its.map (·.2)) ++ [t0]).zipIdx do IO.println s!"def {nm}t{j} : Nat := {pack t}"
      for (i, j) in items.zipIdx do IO.println s!"def {nm}I{j} : Item := {sItem i}"
      IO.println s!"def {nm}items : List Item := {sL (fun j => s!"{nm}I{j}") (List.range items.length)}"
      for (i, j) in items.zipIdx do
        IO.println s!"theorem {nm}b{j} : bestO ({sI l} + {sI u}) (t{j}.headD default) t{j} = {sSO i.b} := by decide +kernel"
        IO.println s!"theorem {nm}d{j} : (t{j}.filter fun o => decide (SO.score ({sI l} + {sI u}) {sSO i.b} - o.score ({sI l} + {sI u}) ≤ {bud}) && decide (o ≠ {sSO i.b})) = {sL sSO i.devs} := by decide +kernel"
        IO.println s!"theorem {nm}m{j} : mkItem ({sI l} + {sI u}) {bud} (1, t{j}) = {nm}I{j} := mkItem_eq {nm}b{j} {nm}d{j}"
      IO.println s!"theorem {nm}mk : tys.map (mkItem ({sI l} + {sI u}) {bud}) = {nm}items := by simp only [tys, {nm}items, List.map_cons, List.map_nil, {", ".intercalate ((List.range items.length).map fun j => s!"{nm}m{j}")}]"
      let mut ch := ""
      let mut jj := 0
      let mut real : List Nat := []
      for (i, q) in items.zipIdx do
        if i.devs.isEmpty then ch := ch ++ "Chain.skip rfl <| " else
          let st := (i.steps lam).zipIdx
          for (e, m) in st do
            IO.println s!"theorem {nm}c{jj}_{m} : stepOKN {w} R {nm}t{jj} ({sI e.1}, {e.2.1}, {sI e.2.2}) = true := by decide +kernel"
          IO.println s!"theorem {nm}e{jj} : {nm}I{q}.steps ({sI l} + {sI u}) = {sL (fun (e : Int × Nat × Int) => s!"({sI e.1}, {e.2.1}, {sI e.2.2})") (i.steps lam)} := by decide +kernel"
          IO.println s!"theorem {nm}c{jj} : (({nm}I{q}.steps ({sI l} + {sI u})).all fun e => stepOKN {w} R {nm}t{jj} e) = true := by"
          IO.println s!"  rw [{nm}e{jj}]; simp only [List.all_cons, List.all_nil, Bool.and_true, {", ".intercalate (st.map fun x => s!"{nm}c{jj}_{x.2}")}]"
          IO.println s!"theorem {nm}l{jj} : leN {w} R {nm}t{jj} {nm}t{jj+1} = true := by decide +kernel"
          ch := ch ++ s!"phiN_cons {nm}c{jj} {nm}l{jj} <| "
          real := real ++ [q]
          jj := jj + 1
      IO.println s!"theorem {nm}ch : Chain ({sI l} + {sI u}) {nm}items {sL (fun (x : Nat × Nat) => s!"({nm}I{x.1}, phiN {w} R {nm}t{x.2})") real.zipIdx} (phiN {w} R {nm}t0) := {ch}Chain.nil (by decide +kernel)"
      let s0 : St := ⟨(items.map fun i => i.m * i.b.code).sum, (items.map fun i => (i.m : Int) * i.b.D).sum, (items.map fun i => i.m * i.b.B).sum % 2, (items.map fun i => (i.m : Int) * i.b.d).sum, 0⟩
      let mut S := [s0]
      IO.println s!"def {nm}S0 : List St := {sL sSt S}"
      for ((i, t), j) in its.zipIdx do
        S := iterS (stepS lam bud (phiT R (bud + 1) t) i.b i.devs) i.m S
        IO.println s!"def {nm}S{j+1} : List St := {sL sSt S}"
        IO.println s!"theorem {nm}f{j} : iterS (stepS ({sI l} + {sI u}) {bud} (phiN {w} R {nm}t{j}) {nm}I{real[j]!}.b {nm}I{real[j]!}.devs) {nm}I{real[j]!}.m {nm}S{j} = {nm}S{j+1} := by decide +kernel"
      let fin := S.filter fun s => s.D = 4 && s.B = 0
      for (s, j) in fin.zipIdx do
        let M := decodeCode P.bits A s.code
        IO.println s!"theorem {nm}x{j} : ∃ lam, excl (decodeCode P.bits A {s.code}) ({sI s.d} + 0) P.T lam = true := ⟨{lookupLam cert M}, by decide +kernel⟩"
      IO.println s!"theorem {nm}fin : ∀ s ∈ {nm}S{k}, s.D = 4 → s.B = 0 → ∃ lam, excl (decodeCode P.bits A s.code) (s.d + 0) P.T lam = true := by"
      IO.println s!"  intro s hs hD hB"
      IO.println s!"  have key : s ∈ {sL sSt fin} := by"
      IO.println s!"    have h := (List.mem_filter (p := fun s : St => decide (s.D = 4) && decide (s.B = 0))).mpr ⟨hs, by simp [hD, hB]⟩"
      IO.println s!"    have e : ({nm}S{k}.filter fun s => decide (s.D = 4) && decide (s.B = 0)) = {sL sSt fin} := by decide +kernel"
      IO.println s!"    rw [e] at h; exact h"
      IO.println s!"  simp only [List.mem_cons, List.not_mem_nil, or_false] at key"
      if fin.isEmpty then pure () else
        IO.println s!"  rcases key with {" | ".intercalate (fin.map fun _ => "rfl")}"
        for (_, j) in fin.zipIdx do IO.println s!"  · exact {nm}x{j}"
      IO.println s!"theorem iv{v} : IntervalOK P A tys 0 {sI l} {sI u} := interval_steps {bud} {nm}items {sSt s0} {nm}S{k} (by decide +kernel) {nm}mk {nm}ch"
      IO.println s!"  (by decide +kernel) ({String.join ((List.range k).map fun j => s!"fold_step {nm}f{j} <| ")}rfl) {nm}fin"
  IO.println s!"theorem upper \{F} (hF : IsFence n F) \{R} (hR : IsRegion F R) : R.card < P.T :="
  IO.println s!"  upper_steps (by decide) (by decide) hks hos hpar htys (by decide +kernel) (by decide +kernel : ((tys.map fun ty => ty.1 * maxG ty.2).sum : Int) < lastI (br.headD 1) br.tail) ({String.join ((List.range (br.length - 1)).map fun v => s!"⟨iv{v}, ")}trivial{String.join ((List.range (br.length - 1)).map fun _ => "⟩")}) hF hR"
end Fences
