import Fences.Compute

/-! Parameters for the check of the upper bound for n = 5, written by gen/gen.py. Nothing in this file has to be trusted. -/

namespace Fences.Data5

def P : Par := ⟨[⟨5, 5, 3⟩, ⟨6, 0, 1⟩, ⟨6, 2, 4⟩, ⟨8, 0, 1⟩, ⟨8, 2, 2⟩, ⟨10, 0, 1⟩], 9474, 8, 5, 129⟩
def A : Nat := 10
def R : Nat := 24
def br : List Int := [0, 9116, 9266, 9415, 9565]
def cert : List (List Cls × List Int) := [([⟨5, 5, 3⟩, ⟨6, 0, 2⟩, ⟨6, 2, 3⟩, ⟨7, 3, 1⟩, ⟨8, 0, 1⟩, ⟨8, 2, 1⟩, ⟨10, 0, 1⟩], [-240, -144, 108, 272]), ([⟨5, 3, 1⟩, ⟨5, 5, 3⟩, ⟨6, 0, 2⟩, ⟨6, 2, 2⟩, ⟨8, 0, 1⟩, ⟨8, 2, 2⟩, ⟨10, 0, 1⟩], [-33, -28, 34, 27])]

end Fences.Data5
