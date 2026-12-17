import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open NumberField IsDedekindDomain

namespace valuation_height_bounds_3

theorem valuation_decomposition_valuation_height_bounds_8 {L : Type} [Field L] (v : L → ℝ) (y : L) :
    number_field_height_closure.truncated_valuation_sum v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold number_field_height_closure.truncated_valuation_sum
  linarith

theorem valuation_one_implies_zero_valuation_height_bounds_8 {L : Type} [Field L] [NumberField L] (w :
    number_field_height_closure.height_one_spectrum_number_field_height_closure L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : number_field_height_closure.valuation_ratio w q y = 0 := by
  simp [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log, h]

theorem height_bound_one_minus_x {F : Type} [Field F] [NumberField F] (x : F) :
    diophantine_approximation_height_bounds.ht x ≤ diophantine_approximation_height_bounds.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end valuation_height_bounds_3

open valuation_height_bounds_3 in
theorem implication_chain_to_opaque_prop_step : valuation_height_bounds_3 := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have h_sigma_exists : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw h_sigma_exists
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold number_field_height_closure.averaged_log_height at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [valuation_decomposition_valuation_height_bounds_8, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (number_field_height_closure.valuation_ratio (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, number_field_height_closure.valuation_ratio (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra q_in_set
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [valuation_one_implies_zero_valuation_height_bounds_8 _ _ (hS q q_in_set g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (number_field_height_closure.valuation_ratio (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (number_field_height_closure.valuation_ratio (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra q_in_set
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [valuation_one_implies_zero_valuation_height_bounds_8 _ _ (hS q q_in_set g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (number_field_height_closure.valuation_ratio (w q) q (g (σ x)) + max (number_field_height_closure.valuation_ratio (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, number_field_height_closure.valuation_ratio (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (number_field_height_closure.valuation_ratio (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, number_field_height_closure.valuation_ratio (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [height_bound_one_minus_x x]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
