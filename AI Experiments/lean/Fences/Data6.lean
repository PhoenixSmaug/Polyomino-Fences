import Fences.Compute

/-! Parameters for the check of the upper bound for n = 6, written by gen/gen.py. Nothing in this file has to be trusted. -/

namespace Fences.Data6

def P : Par := ⟨[⟨5, 5, 4⟩, ⟨6, 2, 4⟩, ⟨6, 4, 1⟩, ⟨8, 0, 3⟩, ⟨8, 2, 11⟩, ⟨8, 4, 6⟩, ⟨10, 0, 2⟩, ⟨10, 2, 3⟩, ⟨12, 0, 1⟩], 106660, 8, 7, 1598⟩
def A : Nat := 12
def R : Nat := 24
def br : List Int := [0, 106073, 106491, 106909]
def cert : List (List Cls × List Int) := [([⟨5, 5, 3⟩, ⟨6, 2, 4⟩, ⟨6, 4, 2⟩, ⟨7, 5, 1⟩, ⟨8, 0, 3⟩, ⟨8, 2, 11⟩, ⟨8, 4, 5⟩, ⟨10, 0, 2⟩, ⟨10, 2, 3⟩, ⟨12, 0, 1⟩], [156, -254, 228, -326, 454, 18, -278]), ([⟨5, 5, 4⟩, ⟨6, 2, 4⟩, ⟨6, 4, 1⟩, ⟨8, 0, 3⟩, ⟨8, 2, 11⟩, ⟨8, 4, 6⟩, ⟨10, 0, 2⟩, ⟨10, 2, 3⟩, ⟨12, 0, 1⟩], [29, -107, 186, -268, 165, 4])]

end Fences.Data6
