module

public import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

theorem sum_Ioc_split_last_entropy_decomposition_determinant_2 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem telescoping_sum_Ioc_entropy_decomposition_determinant_2 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_split_last_entropy_decomposition_determinant_2, ih]
    push_cast
    ring_nf

theorem integral_approximation_bound_entropy_decomposition_determinant {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (realized_L_lipschitz : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (realized_L_lipschitz s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [sum_Ioc_split_last_entropy_decomposition_determinant_2, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem bounded_support_step.mono {x : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (h : bounded_support_step x R) (le : R ≤ R') : bounded_support_step x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem bounded_support_step.smul {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : bounded_support_step x R) (ξ : ℝ≥0) : bounded_support_step (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => const_step_eq_top_le (by simpa using ha), fun a ha => const_step_eq_bot_gt ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [smul_step_eq_step_div hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem bounded_support_step.scale_by_idempotent {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ≥0} (h : bounded_support_step x R) : x.is_unit_dilation R = x := by
  ext a
  rw [restrict_step_eq_ite]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem bounded_support_step.bounded_z_le_R {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : bounded_support_step x R) (hR : 0 ≤ R) (hm : top_val L ≤ 1) : norm_from_origin x ≤ R :=
  (sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 x) hR).1 <| (second_moment_bound_by_R (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem step_round_le_step (x : step_function_structure_entropy_decomposition_determinant L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.is_unit_modulation δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem bounded_support_step.is_unit_modulation {x : step_function_structure_entropy_decomposition_determinant L} {R δ : ℝ} (h : bounded_support_step x R) (hδ : 0 < δ) : bounded_support_step (x.is_unit_modulation δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((step_round_le_step x hδ a).trans (h.high a (by linarith)).le)

theorem bounded_support_step.round_step_finite_range {x : step_function_structure_entropy_decomposition_determinant L} {R δ : ℝ} (h : bounded_support_step x R) (hδ : 0 < δ) :
    (range (x.is_unit_modulation δ 0 hδ).step).Finite := by
  have := perturbation_has_finite_range x 0 hδ (R + δ).toNNReal
  rwa [((h.is_unit_modulation hδ).mono (Real.le_coe_toNNReal _)).scale_by_idempotent] at this

theorem bounded_support_step.round_integral_equals_sum {x : step_function_structure_entropy_decomposition_determinant L} {R δ : ℝ} (h : bounded_support_step x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.is_unit_modulation δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have clamped_quantized_step : ∀ i : ℤ, (x.is_unit_modulation δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [ceil_shift_step_eq, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.is_unit_modulation hδ).mono hK
  rw [integral_step_function_as_sum_entropy_decomposition_determinant hδ (r := K) (fun a => by rw [clamped_quantized_step, ceil_shift_step_eq, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, clamped_quantized_step]

theorem bounded_support_step.step_integral_approximation_bound {x : step_function_structure_entropy_decomposition_determinant L} {R φ ε δ : ℝ} (h : bounded_support_step x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (realized_L_lipschitz : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * top_val L + 2 * K * ε) := by
  have int := step_function_integrable_orthogonal_pair_lattice_steps_2 fin χ h₀ h₁
  have main := integral_approximation_bound_entropy_decomposition_determinant hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => val_monotone_modular_lattice_metric_2 (x.anti hab)) realized_L_lipschitz (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [val_le_top (x.step (-(K * δ))), val_nonneg_orthogonal_pair_lattice_steps_2 (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 (hm : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : dist (x.is_unit_translation c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, pairing_add_const_right,
    pairing_add_const_left, pairing_add_const_right, mass_add_const, hm]
  congr 1
  ring

theorem abs_coord_le_dist (hm : top_val L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : |x.step_mean - y.step_mean| ≤ dist x y := by
  have h := bregman_abs_lipschitz (const 1) x y
  have e : norm_from_origin (const 1 : step_function_structure_entropy_decomposition_determinant L) = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _), ← dist_self_eq_norm_sq, pairing_const_left, mass_const, hm]
    simp
  rwa [pairing_const_left, pairing_const_left, e, one_mul, one_mul, one_mul] at h

theorem dist_round_le_two_dist (hm : top_val L = 1) (x y : step_function_structure_entropy_decomposition_determinant L) : dist x.shift_by_neg_mean y.shift_by_neg_mean ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.shift_by_neg_mean (y.is_unit_translation (-x.step_mean)) y.shift_by_neg_mean
  have h₂ : dist x.shift_by_neg_mean (y.is_unit_translation (-x.step_mean)) = dist x y := shift_preserves_distance_orthogonal_pair_lattice_steps x y _
  have h₃ : dist (y.is_unit_translation (-x.step_mean)) y.shift_by_neg_mean = |y.step_mean - x.step_mean| := by
    rw [← dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 hm y.shift_by_neg_mean, shift_by_neg_mean, shift_add_compose_orthogonal_pair_lattice_steps]
    congr 2
    ring
  have h₄ := abs_coord_le_dist hm y x
  rw [dist_comm] at h₄
  linarith

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
