module
public import Proofs.valuation_power_conditions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
open Module

public theorem public_valuation_subring_main_results : valuation_power_condition := by
  intro F E K _ _ _ _ f O δ hfin total_coeff_degree y hy
  classical
  have not_indep_x : ¬ LinearIndependent F (fun i : Fin (δ + 1) => y ^ (i : ℕ)) := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at not_indep_x
  obtain ⟨c, hc, i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := not_indep_x
  set a : Fin (δ + 1) → K := fun i => f (algebraMap F E (c i)) * f y ^ (i : ℕ) with ha
  have hsum : ∑ i, a i = 0 := by
    have := congrArg f hc
    simp only [map_sum, map_zero, Algebra.smul_def, map_mul, map_pow] at this
    exact this
  have hy0 : O.valuation (f y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 hy)
  have complex_sign_to_zmod2 : ∀ i, O.valuation (a i) = O.valuation (f (algebraMap F E (c i))) * O.valuation (f y) ^ (i : ℕ) :=
    fun i => by rw [ha, map_mul, map_pow]
  have key : ∀ p q : Fin (δ + 1), (p : ℕ) < q → O.valuation (a p) = O.valuation (a q) →
      O.valuation (a q) ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ c : F, c ≠ 0 ∧
        O.valuation (f y) ^ k = O.valuation (f (algebraMap F E c)) := by
    intro p q hpq boolean_component_weight zero_character_bounded_denominator
    have cq_ne_zero : c q ≠ 0 := fun h => zero_character_bounded_denominator (by rw [complex_sign_to_zmod2, h]; simp)
    have hcp : c p ≠ 0 := fun h => zero_character_bounded_denominator (by rw [← boolean_component_weight, complex_sign_to_zmod2, h]; simp)
    have h_val_ne_zero_2 : O.valuation (f (algebraMap F E (c q))) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 ((_root_.map_ne_zero _).2 cq_ne_zero))
    refine ⟨q - p, by omega, by have := q.2; omega, c p / c q, div_ne_zero hcp cq_ne_zero, ?_⟩
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at boolean_component_weight
    rw [map_div₀, map_div₀, map_div₀, eq_div_iff h_val_ne_zero_2]
    apply mul_right_cancel₀ (pow_ne_zero (p : ℕ) hy0)
    rw [boolean_component_weight, mul_comm (O.valuation (f y) ^ (q - p : ℕ)), mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (a i))
    ⟨i0, Finset.mem_univ _⟩
  have hj0 : O.valuation (a j) ≠ 0 := by
    have h1 := hj i0 (Finset.mem_univ _)
    have h2 : O.valuation (a i0) ≠ 0 := by
      rw [complex_sign_to_zmod2]
      exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 ((_root_.map_ne_zero _).2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi)))
        (pow_ne_zero _ hy0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hex : ∃ i, i ≠ j ∧ O.valuation (a i) = O.valuation (a j) := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have := Valuation.map_sum_eq_of_lt O.valuation (Finset.mem_univ j) fun i hi =>
      lt_of_le_of_ne (hj i (Finset.mem_univ _)) (kernel_nonzero i (by simpa using hi))
    rw [hsum, map_zero] at this
    exact hj0 this.symm
  obtain ⟨i, hij, boolean_component_weight⟩ := hex
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact key i j h boolean_component_weight hj0
  · exact key j i h boolean_component_weight.symm (boolean_component_weight ▸ hj0)

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
