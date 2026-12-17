module
public import Proofs.fibonacci_prime_divisibility
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace prime_nonzero_in_zmod

private lemma prime_ne_zero_in_zmod {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end prime_nonzero_in_zmod

open prime_nonzero_in_zmod in
theorem prime_ne_zero_in_zmod_instance : prime_nonzero_in_zmod := by
  intro jacobian_eq iterate_lower_bound p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, spectrum_map_composition_2⟩ := jacobian_eq p hp h2
  have left_factor_ne_zero : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast prime_ne_zero_in_zmod hp Nat.prime_two h2
  have five_ne_zero : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast prime_ne_zero_in_zmod hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have last_component_2 : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p five_ne_zero with hu | hu
  · have infimum_related_value : p % 5 = 1 ∨ p % 5 = 4 := (iterate_lower_bound p hp h2 h5).mp hu
    have hidx : neighbor_of_five_residue p = p - 1 := by simp [neighbor_of_five_residue, infimum_related_value]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF spectrum_map_composition_2
    have h_main_result_3 : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [spectrum_map_composition_2]; ring
      exact mul_left_cancel₀ left_factor_ne_zero h
    rw [last_component_2, Nat.cast_add, hF] at h_main_result_3
    simpa using h_main_result_3
  · have kernel_nonzero : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply left_factor_ne_zero
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have infimum_related_value : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => kernel_nonzero ((iterate_lower_bound p hp h2 h5).mpr h)
    have hidx : neighbor_of_five_residue p = p + 1 := by simp [neighbor_of_five_residue, infimum_related_value]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at spectrum_map_composition_2
    exact (mul_eq_zero.mp spectrum_map_composition_2).resolve_left left_factor_ne_zero

end bounded_height_framework.squarefree_gap_density
