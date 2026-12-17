module
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_bounds
public import Proofs.bounded_coefficient_cond
public import Proofs.uniform_random_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.approx_sum_elim {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {V : σ → product_finite_type → ℤ} {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (V' : σ' → product_finite_type → ℤ) :
    w.approximation_with_fixed_radius ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  refine ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have hsa : ∀ x, decreasing_truncated_sequence_prop n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact base_case_base_case_and_polynomial_bound n
  have h0 : w.cone_module_from_family P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β)) (fun β => E (Sum.inr β)) = 0 :=
    main_construction_data_additive_combinatorics_sieve.cone_zero_weight_gives_zero w P h7 (injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds Sum.inr_injective hE.1)
  rw [main_construction_data_additive_combinatorics_sieve.sum_type_decomposition w P h7 hsa hE.1, h0, op_zero_right]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.approx_weight_increase {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hb : bounded_coefficient_condition_additive_combinatorics_sieve ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.defect_log (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → product_finite_type → ℤ} {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a V B e) : w.approximation_with_fixed_radius ω S n b V B (e + r) := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (rational_in_zmultiples_implies_zero P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    have hd := main_construction_data_additive_combinatorics_sieve.transform_distance_formula_cone_evaluation_decomposition w P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.cone_module_from_family P n (a P) E) (w.cone_module_from_family P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.cone_module_from_family P n (a P) E) (y := w.cone_module_from_family P n (b P) E)]
    calc dist (w.A.field_map P y) (w.cone_module_from_family P n (b P) E)
        ≤ dist (w.A.field_map P y) (w.cone_module_from_family P n (a P) E) + dist (w.cone_module_from_family P n (a P) E) (w.cone_module_from_family P n (b P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.forget_restriction {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S j a) {V : σ → product_finite_type → ℤ} {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S j a V B e) : w.approximation_with_fixed_radius ω S n a V B e := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  refine ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, fun P hP E hE => ?_⟩
  rw [main_construction_data_additive_combinatorics_sieve.restriction_truncation_compatibility w P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.residual_map hjn)

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.restrict_parameters_to_smaller_exponent {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → product_finite_type → ℤ} (ht : chain_and_tails_property ω S n a V) (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S j a) {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a V B e) : w.approximation_with_fixed_radius ω S j a V B (e + 1 / S) := by
  unfold main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction at h ⊢
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : 0 < S := by linarith
  have term_nairsn : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_symm_zero : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have h_intro_59 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (rational_in_zmultiples_implies_zero P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, h_remaining_assumption, H, hH⟩ := htP P hP
    have h_apply_3 := hH.residual_map (j := j) hjn
    have h_apply_2 := hst.1 P hP
    have h1 : dist (w.A.field_map P y) (w.cone_module_from_family P j (a P) (fun α o => residual_map (P : ℕ) j (H α o))) ≤ f P := by
      rw [← main_construction_data_additive_combinatorics_sieve.restriction_truncation_compatibility w P hjn h_apply_2.1 hH.1]
      exact hf P hP H hH
    have g_nonzero_tau : 0 ≤ delta_i S := by unfold delta_i; positivity
    have hτ1 : delta_i S ≤ S⁻¹ := by unfold delta_i; exact pow_le_of_le_one h_symm_zero term_nairsn (by norm_num)
    have log_witness_bound : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h_mem_p : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) log_witness_bound) h_remaining_assumption
    have kernel_nonzero_2 : ∀ α, probability_x (fun o => residual_map (P : ℕ) j (H α o) ≠ E α o) ≤ delta_i S + delta_i S := fun α =>
      exceptional_set_density_prop.disagreement_bound_field_sieve_construction ⟨componentwise h_apply_3.1 α, h_apply_3.2 α⟩ ⟨componentwise hE.1 α, hE.2 α⟩
    have h2 := main_construction_data_additive_combinatorics_sieve.distance_bound_via_agreement w P h_apply_2.1 h_apply_2.2 h_apply_3.1 hE.1 (by linarith) (by linarith) kernel_nonzero_2
    have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h (delta_i S + delta_i S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := cubic_quartic_inequality hS (by linarith) (by linarith : delta_i S + delta_i S ≤ 5 * delta_i S)
      (mul_nonneg (Nat.cast_nonneg _) log_witness_bound) h_mem_p
    have h4 : 4 * S * (Fintype.card σ : ℝ) * sqrt_three_tau_power_plus_tau_h (delta_i S + delta_i S) (j * Real.log P) ≤
        4 * S * S * sqrt_three_tau_power_plus_tau_h (delta_i S + delta_i S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) h_nonneg_expression
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one h_symm_zero term_nairsn (by norm_num)
    calc dist (w.A.field_map P y) (w.cone_module_from_family P j (a P) E)
        ≤ dist (w.A.field_map P y) (w.cone_module_from_family P j (a P) (fun α o => residual_map (P : ℕ) j (H α o))) +
          dist (w.cone_module_from_family P j (a P) (fun α o => residual_map (P : ℕ) j (H α o))) (w.cone_module_from_family P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end additive_combinatorics_sieve
