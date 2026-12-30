import Fences.Compute
/-! (untrusted) prints the multisets that step 1 finds, in the format of find_multipliers.cpp -/
namespace Fences
def dump (P : Par) (A R : Nat) (tys : List (Nat × List SO)) (dd l u : Int) : List String × Bool × Nat × Nat :=
  let lam := l + u
  let base := (tys.map fun ty => (ty.1 : Int) * (bestO lam (ty.2.headD default) ty.2).score lam).sum
  let bud := base + 8 * P.H * dd + 32 * P.H * P.mu - l * u - 64 * P.H * P.T
  if bud < 0 then ([], true, 0, 0) else
  let items := tys.map (mkItem lam bud)
  let s0 : St := ⟨(items.map fun i => i.m * i.b.code).sum, (items.map fun i => (i.m:Int) * i.b.D).sum,
    (items.map fun i => i.m * i.b.B).sum % 2, (items.map fun i => (i.m:Int) * i.b.d).sum, 0⟩
  let cap := bud + 1
  let t0 := (Array.replicate (4 * R + 4) cap).setIfInBounds (2 * R) 0
  let its := (tables lam R cap t0 (items.filter fun i => !i.devs.isEmpty)).2
  let S := its.foldl (fun S i => iterS (stepS lam bud (phiT R cap i.2) i.1.b i.1.devs) i.1.m S) [s0]
  let ok := tablesOK lam R cap t0 its
  (S.filterMap fun s => if s.D = 4 && s.B = 0 then
      let M := decodeCode P.bits A s.code
      if (Phi64 M : Int) + 8 * (s.d + dd) - 64 * P.T < 0 then none else
        some (toString (s.d + dd) ++ String.join (M.map fun c => s!" {c.a} {c.c} {c.m}")) else none, ok, S.length, its.length)
end Fences
