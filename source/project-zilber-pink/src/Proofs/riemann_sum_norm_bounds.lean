module

public import Proofs.step_function_integration_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

theorem sum_Ioc_split_last_entropy_decomposition_determinant_3 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem telescoping_sum_Ioc_entropy_decomposition_determinant_3 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Ioc_split_last_entropy_decomposition_determinant_3, ih]; push_cast; ring_nf

theorem integral_vs_riemann_sum_bound {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (minimizer_stability : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, sum_Ioc_split_last_entropy_decomposition_determinant_3,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (minimizer_stability t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

private theorem ceil_lower_bound {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem ceil_strict_upper_bound {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem bounded_support_step.mono {x : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (h : bounded_support_step x R) (le : R ≤ R') : bounded_support_step x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem bounded_support_step.smul {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : bounded_support_step x R) (ξ : ℝ≥0) : bounded_support_step (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [zero_step_in_distinguished_subset] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_eq_apply hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem bounded_support_step.norm_bound_idempotent {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ≥0} (h : bounded_support_step x R) : x.is_rat_trunc R = x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [restrict_step_eq_ite]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem bounded_support_step.ball_bounds {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : bounded_support_step x R) (hR : 0 ≤ R) (hm : lift_sum_formula L ≤ 1) :
    p_adic_norm_formula x ≤ R := by
  nlinarith [norm_nonneg_normed_cone_structure_3 x, step_bounded_by_radius (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem step_approx_le_step (x : step_function_structure_entropy_decomposition_determinant L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.quantize_step δ 0 hδ).step a ≤ x.step a := by
  rw [ceil_shift_step_eq, zero_add, sub_zero]
  exact x.anti (ceil_lower_bound hδ a)

theorem bounded_support_step.quantize_step {x : step_function_structure_entropy_decomposition_determinant L} {R δ : ℝ} (h : bounded_support_step x R) (hδ : 0 < δ) :
    bounded_support_step (x.quantize_step δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [ceil_shift_step_eq, zero_add, sub_zero]
  · exact h.low _ (by linarith [ceil_strict_upper_bound hδ a])
  · exact h.high _ (by linarith [ceil_lower_bound hδ a])

theorem bounded_support_step.step_approx_finite_range {x : step_function_structure_entropy_decomposition_determinant L} {R δ : ℝ} (h : bounded_support_step x R) (hδ : 0 < δ) :
    (range (x.quantize_step δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [ceil_shift_step_eq, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem bounded_support_step.integral_step_approx_eq_sum {x : step_function_structure_entropy_decomposition_determinant L} {R δ : ℝ} (h : bounded_support_step x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.quantize_step δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.quantize_step hδ
  rw [integral_of_step_function_via_riemann_sum hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [ceil_shift_step_eq, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [ceil_shift_step_eq, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem bounded_support_step.integral_step_riemann_error_bound {x : step_function_structure_entropy_decomposition_determinant L} {R φ ε δ : ℝ} (h : bounded_support_step x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (minimizer_stability : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * lift_sum_formula L + 2 * K * ε) := by
  have h_symplectic_hypothesis : 0 ≤ (K : ℝ) * δ := by positivity
  have H := integral_vs_riemann_sum_bound hδ hφ
    (fun a b => (step_function_character_composition_integrable fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => val_monotone_orthogonal_pair_lattice_steps_3 (x.anti hab)) minimizer_stability (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold lift_sum_formula
  gcongr
  exact sub_le_self _ (val_nonneg_orthogonal_pair_lattice_steps_3 _)

theorem dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 (hm : lift_sum_formula L = 1) (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : dist (x.translate_step c) x = |c| := by
  have hsq : dist (x.translate_step c) x ^ 2 = c ^ 2 := by
    rw [integral_distance_squared_formula, shift_first_coord, joint_measure_diagonal, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, marginal_total_mass, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem abs_val_le_dist (hm : lift_sum_formula L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : |x.step_mean - y.step_mean| ≤ dist x y := by
  have : IsProbabilityMeasure (joint_step_measure x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using product_measure_real_univ_eq_base x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint_step_measure x y) := (fst_memLp_two_product_measure x y).sub (snd_memLp_two_product_measure x y)
  have boolean_component_weight := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (joint_step_measure x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at boolean_component_weight
  rw [← Real.sqrt_sq dist_nonneg, integral_distance_squared_formula, x_mean_via_measure x y, y_mean_via_measure x y,
    ← integral_sub (pair_fst_integrable x y) (pair_snd_integrable x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at boolean_component_weight
  linarith

theorem dist_proj_le_two_dist (hm : lift_sum_formula L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : dist x.is_rat_of y.is_rat_of ≤ 2 * dist x y := by
  have e : y.is_rat_of = (y.translate_step (-x.step_mean)).translate_step (x.step_mean - y.step_mean) := by
    rw [step_add_compose, step_function_structure_entropy_decomposition_determinant.is_rat_of]; ring_nf
  calc dist x.is_rat_of y.is_rat_of ≤ dist x.is_rat_of (y.translate_step (-x.step_mean)) + dist (y.translate_step (-x.step_mean)) y.is_rat_of :=
        dist_triangle _ _ _
    _ = dist x y + |x.step_mean - y.step_mean| := by
        rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, dist_preserved_under_step_map, e, dist_comm (y.translate_step (-x.step_mean)), dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm]
    _ ≤ 2 * dist x y := by linarith [abs_val_le_dist hm x y]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
