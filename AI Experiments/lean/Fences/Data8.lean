import Fences.Compute

/-! Parameters for the check of the upper bound for n = 8, written by gen/gen.py. Nothing in this file has to be trusted. -/

namespace Fences.Data8

def P : Par := ⟨[⟨6, 4, 3⟩, ⟨7, 7, 4⟩, ⟨8, 0, 3⟩, ⟨8, 2, 38⟩, ⟨8, 4, 72⟩, ⟨8, 6, 25⟩, ⟨10, 0, 20⟩, ⟨10, 2, 69⟩, ⟨10, 4, 54⟩, ⟨10, 6, 19⟩, ⟨12, 0, 15⟩, ⟨12, 2, 27⟩, ⟨12, 4, 12⟩, ⟨14, 0, 3⟩, ⟨14, 2, 4⟩, ⟨16, 0, 1⟩], 17937296, 19, 10, 279379⟩
def A : Nat := 16
def R : Nat := 60
def br : List Int := [0, 17929701, 17938461]
def cert : List (List Cls × List Int) := [([⟨6, 4, 3⟩, ⟨7, 7, 4⟩, ⟨8, 0, 3⟩, ⟨8, 2, 38⟩, ⟨8, 4, 72⟩, ⟨8, 6, 25⟩, ⟨10, 0, 20⟩, ⟨10, 2, 69⟩, ⟨10, 4, 54⟩, ⟨10, 6, 19⟩, ⟨12, 0, 15⟩, ⟨12, 2, 27⟩, ⟨12, 4, 12⟩, ⟨14, 0, 3⟩, ⟨14, 2, 4⟩, ⟨16, 0, 1⟩], [-1484, -228, 348, -308, 1674, 652, -652, -652, -496, 1148, 0])]

end Fences.Data8
