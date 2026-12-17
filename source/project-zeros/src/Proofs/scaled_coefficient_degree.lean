module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_estimate
public import Proofs.binomial_triangular_matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.galois_compositum_lift
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section section_start_9

private theorem eigenvalue_multiplicity_uniqueness {g : Parameters} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i) (hj : μ ∈ g.pairing_map j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.pairing_map a → μ ∈ g.pairing_map b → False := by
    intro a b hab ha hb
    unfold Parameters.pairing_map at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.h_eta_pos_4.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.beta_pos_x.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem scaled_coefficient_identity (g : Parameters) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * scaled_weighted_indicator_sum g f r l j μ = truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f) l j μ := by
  have eval_sum_result : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold scaled_weighted_indicator_sum truncation_cone_approximation.taylor_coefficient_matrix weighted_sum_over_partition
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.pairing_map i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.pairing_map i := fun i _ kernel_nonzero_2 h_is_integral_8 =>
      kernel_nonzero_2 (eigenvalue_multiplicity_uniqueness h_is_integral_8 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi kernel_nonzero_2 => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi kernel_nonzero_2), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi kernel_nonzero_2 => by rw [if_neg (hoff i hi kernel_nonzero_2)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ eval_sum_result]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.pairing_map i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem coefficient_degree_bound_via_polynomial (g : Parameters) (f : ℕ → ℕ) {r n : ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    decreasing_truncated_sequence_prop n (truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f) l) := by
  have hmeas : Measurable (weighted_sum_over_partition g f) := by
    unfold weighted_sum_over_partition
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold Parameters.pairing_map; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, weighted_sum_over_partition g f μ ≤ n := by
    intro μ
    unfold weighted_sum_over_partition
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.pairing_map i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ kernel_nonzero_2 => by
        rw [if_neg (fun h_is_integral_8 => kernel_nonzero_2 (eigenvalue_multiplicity_uniqueness h_is_integral_8 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact bilinear_form_neg_left i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold truncation_cone_approximation.taylor_coefficient_matrix
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold truncation_cone_approximation.taylor_coefficient_matrix
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - weighted_sum_over_partition g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold truncation_cone_approximation.taylor_coefficient_matrix
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - weighted_sum_over_partition g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - weighted_sum_over_partition g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold truncation_cone_approximation.taylor_coefficient_matrix
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem scaled_coefficient_degree_bound (g : Parameters) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (bilinear_form_neg_left : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : decreasing_truncated_sequence_prop n (scaled_weighted_indicator_sum g f r l) := by
  have eval_sum_result : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : scaled_weighted_indicator_sum g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f) l j μ := by
    funext j μ
    rw [← scaled_coefficient_identity g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ eval_sum_result, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := coefficient_degree_bound_via_polynomial g f bilinear_form_neg_left l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f) l j μ = 0
  rw [h4 j hj]
  simp

end section_start_9

theorem scaled_sum_equals_polynomial_sum (g : Parameters) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (bilinear_form_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    (10 * r : ℝ≥0) • sieve_equidistribution.conditional_main_term (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => scaled_weighted_indicator_sum g f r l) E (some 0) =
      build_cone_element_from_a (w := w) n (truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f)) P E := by
  unfold sieve_equidistribution.conditional_main_term build_cone_element_from_a
  split_ifs with h7
  · have height_product_bound_height_invariance_and_dependence : ∀ u : Unit → (w.core P).W'.M.F, span_of_finset_pairwise Finset.univ u = u () := by
      intro u
      unfold span_of_finset_pairwise
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [normed_smul_metric_space.op_zero_right]
    rw [height_product_bound_height_invariance_and_dependence]
    show (10 * r : ℝ≥0) • cone_with_integer_shift (w.sys P h7) n (fun l : Fin (r + 1) => scaled_weighted_indicator_sum g f r l)
      (fun o l => E o ((), l)) 0 = _
    unfold cone_with_integer_shift
    have pair_shift_succ : (fun ω => binomial_power_matrix (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold binomial_power_matrix
      rw [spectral_character_approximation.cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]
    rw [pair_shift_succ]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : uniform_random_variable fun ω l => E ω ((), l) := independent_family_measure.indep_equiv_map hE e
    rw [← additive_combinatorics_sieve.Cone.smul_rational_approximation_construction (S := w.sys P h7) (hA := fun l => scaled_coefficient_degree_bound g f hr bilinear_form_neg_left l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact scaled_coefficient_identity g f hr l j μ
  · simp

end spectral_character_approximation.normalization_structure.galois_compositum_lift
