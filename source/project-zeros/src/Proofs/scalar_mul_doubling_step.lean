module

public import Proofs.uniform_distribution_property

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_predicate

open spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem scalar_mul_commutes_uniform_distribution_predicate (c t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min_remainder (c * t) j (c * x) = c * min_remainder t j x := by
  unfold min_remainder
  rw [show (j : ℝ≥0) * (c * t) = c * (j * t) by ring, ← mul_tsub, mul_min_of_nonneg _ _ (by positivity)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem inductive_step_doubling {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n r : ℕ} {σ : Type}
    [Fintype σ] {A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : bounded_coefficient_condition_additive_combinatorics_sieve ω S n A) {s : ℝ≥0}
    (hs : 2 * (s : ℝ) ≤ S) (hcard : (2 : ℝ) ^ (r + 2) * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {Q₀ Q₁ Q₂ : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q₁ α)] [∀ α, NeZero (Q₂ α)]
    (prod_monic : w.parameter_size_constraints_complexity_degree_bounds ω S n Q₀) (hQ₁ : w.parameter_size_constraints_complexity_degree_bounds ω S n Q₁) (hQ₂ : w.parameter_size_constraints_complexity_degree_bounds ω S n Q₂)
    (height_zero_one_bound_2 : ∀ α, (Q₁ α : ℝ) * S ^ 20 ≤ Q₀ α) (h12 : ∀ α, (Q₂ α : ℝ) * S ^ 20 ≤ Q₁ α)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₂ α) {B e : ℝ} (hB : B + S ^ 30 ≤ G) (he : e + 1 / S ≤ 1)
    (h : uniform_distribution_property w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder (2 * s) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₀ i.1) B e) :
    uniform_distribution_property w ω S n (fun P (i : (σ × Fin (2 ^ (r + 1))) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder s i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => Q₂ i.1) (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have h_self_pow : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_inv_submult : (0 : ℝ) ≤ 1 / S := by positivity
  have hs0 : (0 : ℝ) ≤ s := s.2
  set c : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ 2 ^ r * c := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) * c = 4 * (2 ^ r * c) := by ring
  have h_basis_ext : (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * c := by
    rw [hc]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hF : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder (2 * s) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).min_remainder _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have := NNReal.coe_le_coe.2 (f_bounded_by_threshold (2 * s) i.1.2 (A P (i.1.1, i.2) m μ))
      push_cast at this
      linarith
    · rw [h_basis_ext]
      linarith
  have c_lt_two_pow : 2 * (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_basis_ext]
    linarith
  have h_growth_conditions_2 : ∀ α : σ × Fin (2 ^ r), ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q₁ α.1 := by
    intro α P hP
    have h_pow_le_pow_48 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have := h12 α.1
    have := h_det_norm_lower_bound α.1 P hP
    have : (Q₂ α.1 : ℝ) ≤ Q₂ α.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_pow_le_pow_48
    linarith
  have h_theta_maps_to_s : (s : ℝ) ≤ S := by linarith
  have p_adic_instances : B ≤ 3 * G := by linarith
  have h_ratio_bound_6 : e ≤ 5 / 2 := by linarith
  have h1 := uniform_distribution_property.split hreg hF c_lt_two_pow (q := fun i => Q₀ i.1) (q' := fun i => Q₁ i.1) (fun i => prod_monic i.1)
    (fun i => hQ₁ i.1) (fun i => height_zero_one_bound_2 i.1) h_growth_conditions_2 (θ := s) h_theta_maps_to_s p_adic_instances h_ratio_bound_6 h
  have hF₁ := shifted_weight_preserves_condition hF c_lt_two_pow s
  have h_card_bound_55 : 2 * (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have : (Fintype.card (((σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) × (L ≃ₐ[ℚ] L)) : ℝ) =
        2 * Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this, h_basis_ext]
    linarith
  have hfst : ∀ x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)),
      (prod_sum_distrib_equiv σ r x).1 = Sum.elim (fun i => i.1) (fun i => i.1) x := by
    rintro (⟨α, j⟩ | ⟨α, j⟩) <;> simp [prod_sum_distrib_equiv_inl, prod_sum_distrib_equiv_inr]
  have h_param_constraints_11 : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) fun i : σ × Fin (2 ^ r) => Q₁ i.1) := by
    rintro (x | x)
    exacts [prod_monic x.1, hQ₁ x.1]
  have h_eq_q : ∀ x, ((Q₂ (prod_sum_distrib_equiv σ r x).1 : ℕ) : ℝ) * S ^ 20 ≤
      (Sum.elim (fun i : σ × Fin (2 ^ r) => Q₀ i.1) (fun i : σ × Fin (2 ^ r) => Q₁ i.1) x : ℕ) := by
    intro x
    rw [hfst x]
    rcases x with x | x
    · have h_pow_le_pow_48 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have := h12 x.1
      have := height_zero_one_bound_2 x.1
      have : (Q₁ x.1 : ℝ) ≤ Q₁ x.1 * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) h_pow_le_pow_48
      simp only [Sum.elim_inl]
      linarith
    · exact h12 x.1
  have h2 := uniform_distribution_property.convex_combination_toward_point hreg hF₁ h_card_bound_55 h_param_constraints_11 (q' := fun x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) => Q₂ (prod_sum_distrib_equiv σ r x).1) (fun x => hQ₂ _) h_eq_q
    (fun x => h_det_norm_lower_bound _) (by linarith) (by linarith) h1
  have h3 := reindex_exponent_function_via_equiv hF₁ (prod_sum_distrib_equiv σ r) (q' := fun i => Q₂ i.1) h2
  have key : ∀ P (x : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r))) (τ : L ≃ₐ[ℚ] L) m μ,
      Sum.elim (fun α (j : ℕ) μ => min (min_remainder (2 * s) α.2 (A P (α.1, τ) j μ)) s)
        (fun α (j : ℕ) μ => min_remainder (2 * s) α.2 (A P (α.1, τ) j μ) - s) x m μ =
      min_remainder s (prod_sum_distrib_equiv σ r x).2 (A P ((prod_sum_distrib_equiv σ r x).1, τ) m μ) := by
    rintro P (⟨α, j⟩ | ⟨α, j⟩) τ m μ
    · simp only [Sum.elim_inl, prod_sum_distrib_equiv_inl, fin_sum_equiv_left_even, min_doubling_theta_identity]
    · simp only [Sum.elim_inr, prod_sum_distrib_equiv_inr, fin_sum_equiv_right_odd, subtraction_doubling_theta_identity]
  refine monotonicity_of_bounds_in_predicate (congruence_of_weight_function h3 fun P _ => ?_) (by linarith) (by
    have : (3 : ℝ) / S = 1 / S + 2 / S := by ring
    linarith)
  funext i m μ
  obtain ⟨k, τ⟩ := i
  have := key P ((prod_sum_distrib_equiv σ r).symm k) τ m μ
  rw [Equiv.apply_symm_apply] at this
  exact this

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_predicate
