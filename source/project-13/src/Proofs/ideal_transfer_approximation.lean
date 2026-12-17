import Proofs.rational_approximation_lift
import Proofs.witt_vector_polynomials_2
import Proofs.height_degree_monotonicity

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant bounded_height_framework.V bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization Polynomial NumberField

theorem ideal_transfer_proposition_parametrized_height_bounds_3_3 : transfer_ideal_property_teichmuller_lift_construction := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE cylinder_indicator hτ hℬ hB F _ _ J c t ϑ a b hD hc h_extra_3 htJ h_threshold_pos h_d_nonempty hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have eval_nonzero : (𝒜.W.map (eval_split_vars_hom c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (eval_split_vars_hom c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact cylinder_indicator F c t ϑ hc h_d_nonempty hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [poly_eval_via_split_hom, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := aeval_shifted_eval_one hN hE hτ F
  have hBD : eval_split_vars_hom c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h h_d_nonempty eval_nonzero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have boolean_component_weight := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at boolean_component_weight
  rw [ht't] at boolean_component_weight
  simp only [show t' (.inr none) = ϑ from rfl] at boolean_component_weight
  obtain ⟨u, hu, -, boolean_component_weight⟩ := boolean_component_weight
  have hη : (𝒜.W.map (eval_split_vars_hom c t)).eval ϑ * u = 0 := by rw [eval_nonzero, zero_mul]
  have hAD : eval_split_vars_hom c t 𝒜.D ≠ 0 := h_d_nonempty
  have beta_eq_sum : ∀ f, poly_eval_via_split_hom c t' 0 (ℬ.β f) / eval_split_vars_hom c t' ℬ.D =
      poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D := by
    intro f
    obtain ⟨-, h_unit_def, -⟩ := boolean_component_weight f
    have h := h_unit_def (poly_eval_via_split_hom c t' 0 (ℬ.β f) / eval_split_vars_hom c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, eval_split_vars_hom c t' ℬ.D * Z w = poly_eval_via_split_hom c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = poly_eval_via_split_hom c t ϑ (𝒜.z f i) / eval_split_vars_hom c t 𝒜.D := by
    intro f Z morphism_evaluation_at_points
    obtain ⟨h_lattice_mem, -, weight_component⟩ := boolean_component_weight f
    obtain ⟨h1, h2, h3, h4⟩ := weight_component Z morphism_evaluation_at_points
    simp only [hη, neg_zero] at h1 h2 h3
    have h_eval_ne_zero_3 : ((𝒜.β f).map (eval_split_vars_hom c t)).eval ϑ ≠ 0 := h_lattice_mem.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ h_eval_ne_zero_3 (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left h_eval_ne_zero_3)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have morphism_evaluation_at_points : ∀ f w, eval_split_vars_hom c t' ℬ.D * (poly_eval_via_split_hom c t' 0 (ℬ.z f w) / eval_split_vars_hom c t' ℬ.D) =
      poly_eval_via_split_hom c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have h_approx_bound_12 : diophantine_approximation_height_bounds.ht (0 : F) ≤ C * J := by
    have h0 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ diophantine_approximation_height_bounds.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans h_threshold_pos
  refine hB F J c t' 0 a b hD hc h_extra_3 ?_ h_approx_bound_12 hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, h_threshold_pos, htJ _]
  · rw [poly_eval_via_split_hom, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := beta_eq_sum f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finite_place_integral_le_one_place_height_bounds w (hzf w) (key (b w) _ (morphism_evaluation_at_points (b w)) i)
  · intro v i
    exact infinite_place_bound_on_special_values_witt_vector_valuation_filtration_2 v (hzi v) (key (a v) _ (morphism_evaluation_at_points (a v)) i)
  · rw [show (fun f => poly_eval_via_split_hom c t' 0 (ℬ.β f) / eval_split_vars_hom c t' ℬ.D) = _ from funext beta_eq_sum]
    exact hδ

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_3 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.witt_vector_monotonicity (witt_condition_monotone_in_k_witt_vector_monotonicity height_le_mono)
open Fintype (card)

namespace lift_preservation_proposition

theorem diophantine_approximation_monotonicity (hL : height_bound_monotonicity_number_field_height_approximation) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : solution_structure_number_field_height_approximation den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (left_kernel_of_one_minus_eps : 0 ≤ J) : solution_structure_number_field_height_approximation den num k' B' ρ J c z τ M where
  lift_scale_factor := ((hL F).2 B').2.2 B hB |>.trans h.lift_scale_factor
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  positive_det_nonzero_entry := h.positive_det_nonzero_entry
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) left_kernel_of_one_minus_eps)⟩

end lift_preservation_proposition

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
  bounded_height_framework.V.number_field_p_adic_transfer
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_growth_bound_algebraic_independence_bounding)
open Fintype (card)

namespace ideal_scaling_transfer

theorem ideal_pointwise_unit_transfer {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := finsupp_weight_filtration.scaled_eval_expansion (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have h_log_height_nonneg_3 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := finsupp_weight_filtration.scaled_eval_expansion (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have poly_sum_expr : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [poly_sum_expr, h_log_height_nonneg_3, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem norm_le_sup_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : normalized_norm x ≤ log_house x := by
  have h := ((bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normalized_norm
  rw [div_le_iff₀ hd]
  linarith

end ideal_scaling_transfer

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main

end
