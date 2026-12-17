module

public import Proofs.filter_construction_orthogonality
public import Proofs.predicate_height_bounds
public import Proofs.factorization_stability
public import Proofs.entropy_norm_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.fiber_variance_encoding

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def fiber_finset (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem fiber_eq_iff_same_image_fiber_variance_encoding (f : Γ → β) (a b : Γ) : fiber_finset f a = fiber_finset f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ fiber_finset f a := by simp [fiber_finset]
    rw [h] at ha
    simpa [fiber_finset] using ha
  · intro h
    ext y
    simp [fiber_finset, h]

end Classes

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem fiber_composition_identity {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : product_finite_type → Γ) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => fiber_finset f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => fiber_finset f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => fiber_eq_iff_same_image_fiber_variance_encoding f (X a) (X b)
  unfold kernel_quotient_path_construction
  rw [hk]

theorem subadditivity_of_weight {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (additive_combinatorics_sieve.sieve_entropy_norm_bounds.subadditivity_of_seminorm _ _).trans (add_le_add le_rfl ih)

theorem variance_bound_by_sigma {Θ : Type} {Z : product_finite_type → Θ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ σ := by
  have h2 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) one_point_weighted_sum_probabilistic_independence_bounds
  have h0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section linear_map_valuation_transfer

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def fiber_of_composed_map (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  fiber_finset fun x => filter_truncation v i (T x)

theorem encoding_monotone_fiber_refinement (v : option_int_type) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : filter_truncation v j x = filter_truncation v j y) : filter_truncation v i x = filter_truncation v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem loc_composed_preserved (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : product_finite_type → Γ} (hX : Loc X) :
    Loc fun o => fiber_of_composed_map v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show fiber_of_composed_map v T i (X x) = fiber_of_composed_map v T i (X y)
  rw [hI hxy]

theorem entropy_bound_composed (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    H (fun o => fiber_of_composed_map v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => fiber_of_composed_map v T i (X o)) ≤ H X :=
    entropy_deterministic_map hX.1 fun ω ω' h => by simp only [h]
  rw [uniform_random_variable.H hX] at h1
  exact h1.trans hH

def iterate_step_fiber_variance_encoding (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → approximation_data_field_sieve_construction w Γ
  | 0 => matrix_word_data.zero_2
  | k + 1 => perturbed_element_construction 1 (fiber_of_composed_map v T k) (iterate_step_fiber_variance_encoding v T k)

theorem iterate_Y_expansion (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) (k : ℕ) :
    (iterate_step_fiber_variance_encoding (w := w) v T k).Y X =
      span_of_finset_pairwise (Finset.range k) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => fiber_of_composed_map v T i (X o) := by
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := spectral_character_approximation.sieve_equidistribution.step_function_inner_product.factorization_stability (w := w) X hX (fiber_of_composed_map v T) (by
    intro i j hij a b hab
    simp only [fiber_of_composed_map, fiber_eq_iff_same_image_fiber_variance_encoding] at hab ⊢
    exact encoding_monotone_fiber_refinement v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, convex_finset_sum_and_digit_independence.finsum_empty_is_zero]
  | succ k ih =>
    rw [convex_finset_sum_and_digit_independence.finsum_range_succ cone_indep_bounds (fun i _ => hmem i), ← ih]
    show (iterate_step_fiber_variance_encoding (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => fiber_of_composed_map v T k (X o)) = _
    rw [one_smul]

theorem iterate_m_Y_expansion (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) :
    (make_filter_object (w := w) m v T).Y X =
      span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => fiber_of_composed_map v T i (X o) := by
  show filter_family_construction (w := w) v T X = _
  unfold filter_family_construction
  congr 1
  funext i
  exact (fiber_composition_identity (w := w) (fun x => filter_truncation v i (T x)) X).symm

theorem iterate_bound_with_params {S S₁ δ σ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (corollary_Q : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (diophantine_approximation_property_holds_integral_extension_auto : k * b ≤ S / 10 ^ 9) :
    shift_invariance_bounds (iterate_step_fiber_variance_encoding (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.zero_2 w.f_prime_additive, by simp [iterate_step_fiber_variance_encoding, matrix_word_data.zero_2]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have h_pow_mul_bound : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at diophantine_approximation_property_holds_integral_extension_auto ⊢; nlinarith) diophantine_approximation_property_holds_integral_extension_auto
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.h_height_lower_bound_2
      simp only [NNReal.coe_one]
      linarith
    have step := predicate_compose_map_bound hr 1 h1 (fiber_of_composed_map v T k) hσ h_growth_2 (entropy_bound_composed v T k hH) hk' h_pow_mul_bound (ih hk' h_pow_mul_bound)
    refine predicate_monotone_upper_predicate_height_bounds step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem uniform_constant_exists_fiber_variance_encoding : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    parameter_constraints_predicate_height_bounds S S₁ δ → ∀ (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    shift_invariance_bounds (make_filter_object (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
                            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      y_common_value (make_filter_object (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ h_growth_2 hH hR hD
  have hS₁ := hr.h_height_lower_bound_2
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.delta_lower_bound
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div h_delta_nonneg_3).mpr (le_trans hr.delta_le_one_3 hσ))
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
  have corollary_Q : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_le_7
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have integrality_from_condition : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have h_poly_coeff_nonneg : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := iterate_bound_with_params (w := w) hr v T hσ h_growth_2 hH rfl rfl ha0 corollary_Q m (integrality_from_condition.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [iterate_m_Y_expansion, ← iterate_Y_expansion (w := w) v T X hX m]
    refine predicate_monotone_upper_predicate_height_bounds hacc integrality_from_condition hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : product_finite_type → Γ, uniform_random_variable X
    · obtain ⟨X, hX⟩ := hex
      rw [y_common_value_witness _ X hX, iterate_m_Y_expansion]
      calc norm_from_origin (span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => fiber_of_composed_map v T i (X o))
          ≤ ∑ i ∈ Finset.range m, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => fiber_of_composed_map v T i (X o)) :=
            subadditivity_of_weight _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            variance_bound_by_sigma (loc_composed_preserved v T i hX.1) (by linarith) (entropy_bound_composed v T i hH X hX)
        _ = m * σ := by simp
    · unfold y_common_value
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end linear_map_valuation_transfer

end spectral_character_approximation.Base.fiber_variance_encoding
