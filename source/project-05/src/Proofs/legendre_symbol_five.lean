module
public import Proofs.fibonacci_prime_divisibility
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace bounded_height_framework.squarefree_gap_density

namespace legendre_symbol_five

private instance fact_prime_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem legendre_sym_5_formula (p : ℕ) (hp : p % 5 ≠ 0) :
    legendreSym 5 p = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
  rw [legendreSym.mod]
  have hcast : ((p : ℤ) % ((5 : ℕ) : ℤ)) = ((p % 5 : ℕ) : ℤ) := by push_cast; rfl
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [hcast]
  generalize p % 5 = r at hp hlt ⊢
  interval_cases r <;> first | exact absurd rfl hp | decide

end legendre_symbol_five

public theorem quadratic_residue_5_mod_p_proof : legendre_symbol_five := by
  intro p hp hp2 p_ge_five
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  have house_pow_le_pow_house : ((legendreSym p 5 : ℤ) : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    simpa using legendreSym.eq_pow p 5
  have hrec : legendreSym p 5 = legendreSym 5 p := by
    simpa using legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
  have infimum_related_value : p % 5 ≠ 0 := by
    intro h
    exact p_ge_five ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  rw [← house_pow_le_pow_house, hrec, legendre_symbol_five.legendre_sym_5_formula p infimum_related_value]
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    push_cast
    exact ZMod.neg_one_ne_one

end bounded_height_framework.squarefree_gap_density
