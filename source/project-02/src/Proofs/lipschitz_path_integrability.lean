module

public import Proofs.bounded_path_discretization

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant valued_lattice

variable {L : Type*} [valued_complete_lattice L]

structure extended_subadditive_lipschitz_structure (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  rank_lower_semi_continuous : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => join_meet_val_diff (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure subadditive_lipschitz_structure (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  realized_L_lipschitz : ∀ x y, f x - f y ≤ N * join_meet_val_diff x y

namespace subadditive_lipschitz_structure
variable {N : ℝ} {f : L → ℝ} {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ}

private theorem antitone_step_plus_lipschitz (hf : subadditive_lipschitz_structure N f) (x : step_function_structure_entropy_decomposition_determinant L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.realized_L_lipschitz (x.step b) (x.step a)
  rw [dist_eq_rank_sub (x.anti hab)] at h
  dsimp only
  linarith

private theorem antitone_val_along_path (x : step_function_structure_entropy_decomposition_determinant L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  valued_lattice.val_monotone_modular_lattice_metric_2 (x.anti h)

theorem D_step_measurable (hf : subadditive_lipschitz_structure N f) (x : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitone_step_plus_lipschitz x).measurable.fun_sub ((antitone_val_along_path x).measurable.const_mul N)

theorem interval_integrable_step_composition_step_composition_integrability_2 (hf : subadditive_lipschitz_structure N f) (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitone_step_plus_lipschitz x).intervalIntegrable.sub ((step_interval_integrable x a b).const_mul N)

theorem support_in_bounded_interval (hf : subadditive_lipschitz_structure N f) (hx : step_function_bounded_support_probabilistic_independence_bounds x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.step_eq_top_beyond_bound h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrability_step_minus_step_function (hf : subadditive_lipschitz_structure N f) (hx : step_function_bounded_support_probabilistic_independence_bounds x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_in_bounded_interval hx)).1 (hf.interval_integrable_step_composition_step_composition_integrability_2 x (-R) R).1

private theorem negated_integral_identity (hf : subadditive_lipschitz_structure N f) (hx : step_function_bounded_support_probabilistic_independence_bounds x R) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrability_step_minus_step_function hx).integrableOn
    (hf.integrability_step_minus_step_function hx).integrableOn]

private theorem integral_lipschitz_bound_step_composition_integrability (hf : subadditive_lipschitz_structure N f) (hN : 0 ≤ N) (hm : top_val L = 1) (hx : step_function_bounded_support_probabilistic_independence_bounds x R)
    (hy : step_function_bounded_support_probabilistic_independence_bounds y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.nonneg_order_subring hm]
  have hi := (step_interval_integrable y (-R) R).sub (step_interval_integrable x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_in_bounded_interval hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_in_bounded_interval hy),
    ← intervalIntegral.integral_sub (hf.interval_integrable_step_composition_step_composition_integrability_2 x _ _) (hf.interval_integrable_step_composition_step_composition_integrability_2 y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_difference_le_dist hm (hx.nonneg_order_subring hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.realized_L_lipschitz (x.step a) (y.step a)
  have h₂ := hf.realized_L_lipschitz (y.step a) (x.step a)
  rw [dist_comm_modular_lattice_metric_2] at h₂
  rw [dist_eq_rank_sub (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem integral_subadditivity_step_composition_integrability (hf : subadditive_lipschitz_structure N f) (hN : 0 ≤ N) (hm : top_val L = 1) (hx : step_function_bounded_support_probabilistic_independence_bounds x R) (hy : step_function_bounded_support_probabilistic_independence_bounds y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.nonneg_order_subring hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.is_unit_modulation hδ
    have hy' := hy.is_unit_modulation hδ
    have fin := sup_convolution_degree_inequality (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.round_step_finite_range hδ) (hy.round_step_finite_range hδ)
    rw [hf.negated_integral_identity hx', hf.negated_integral_identity hy', hf.negated_integral_identity (hx'.concat_bounded_by_sum hy')] at fin
    have formal_derivative_of_bivariate_poly : dist x (x.is_unit_modulation δ 0 hδ) ≤ δ := by simpa [hm] using floor_shift_dist_bound (θ := 0) hδ x
    have vanishing_on_invertible_R_matrices : dist y (y.is_unit_modulation δ 0 hδ) ≤ δ := by simpa [hm] using floor_shift_dist_bound (θ := 0) hδ y
    have fourier_transform_sum_b_identity := (shift_isometry x y _ _).trans (add_le_add formal_derivative_of_bivariate_poly vanishing_on_invertible_R_matrices)
    have ex := hf.integral_lipschitz_bound_step_composition_integrability hN hm hx' (hx.shift_by_real (by linarith)) (step_round_le_step hδ x)
    have eval_mv_poly_map := hf.integral_lipschitz_bound_step_composition_integrability hN hm hy' (hy.shift_by_real (by linarith)) (step_round_le_step hδ y)
    have matrix_dim := hf.integral_lipschitz_bound_step_composition_integrability hN hm (hx'.concat_bounded_by_sum hy') ((hx.concat_bounded_by_sum hy).shift_by_real (by linarith))
      (concat_step_monotone (step_round_le_step hδ x) (step_round_le_step hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 eval_mv_poly_map).2, (abs_le.1 matrix_dim).1, mul_le_mul_of_nonneg_left formal_derivative_of_bivariate_poly hN,
      mul_le_mul_of_nonneg_left vanishing_on_invertible_R_matrices hN, mul_le_mul_of_nonneg_left fourier_transform_sum_b_identity hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end subadditive_lipschitz_structure

def approximate_def (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * join_meet_val_diff x y)

theorem approximate_def_le_self (D : L → ℝ≥0∞) (N : ℕ) (x : L) : approximate_def D N x ≤ D x :=
  iInf_le_of_le x (by simp [dist_self_eq_zero_modular_lattice_metric])

theorem approximate_def_monotone_in_n (D : L → ℝ≥0∞) (x : L) : Monotone fun N => approximate_def D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact val_pair_nonneg x y

private theorem ennreal_ofreal_scaled_distance_additivity (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * join_meet_val_diff x y + N * join_meet_val_diff x' y') =
    ENNReal.ofReal (N * join_meet_val_diff x y) + ENNReal.ofReal (N * join_meet_val_diff x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (val_pair_nonneg _ _)) (mul_nonneg N.cast_nonneg (val_pair_nonneg _ _))

theorem approx_triangle_inequality (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    approximate_def D N x ≤ approximate_def D N x' + ENNReal.ofReal (N * join_meet_val_diff x x') := by
  rw [approximate_def, approximate_def, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← ennreal_ofreal_scaled_distance_additivity, ← mul_add, add_comm (join_meet_val_diff x' y)]
  gcongr
  exact triangle_inequality_relation x x' y

namespace extended_subadditive_lipschitz_structure
variable {D : L → ℝ≥0∞}

theorem approx_ne_infinity (hD : extended_subadditive_lipschitz_structure D) (N : ℕ) (x : L) : approximate_def D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * join_meet_val_diff x y)) ⊥)

private theorem approx_submodular (hD : extended_subadditive_lipschitz_structure D) (N : ℕ) (x x' : L) :
    approximate_def D N (x ⊔ x') + approximate_def D N (x ⊓ x') ≤ approximate_def D N x + approximate_def D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ennreal_ofreal_scaled_distance_additivity, ← ennreal_ofreal_scaled_distance_additivity, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (val_pair_four_element_ineq x y x' y') N.cast_nonneg))

theorem approx_is_additive (hD : extended_subadditive_lipschitz_structure D) (N : ℕ) : subadditive_lipschitz_structure N fun x => (approximate_def D N x).toReal where
  bot := by rw [le_zero_iff.1 ((approximate_def_le_self D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((approximate_def_le_self D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.approx_ne_infinity N _) (hD.approx_ne_infinity N _),
      ← ENNReal.toReal_add (hD.approx_ne_infinity N _) (hD.approx_ne_infinity N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.approx_ne_infinity N _, hD.approx_ne_infinity N _⟩) (hD.approx_submodular N x y)
  realized_L_lipschitz x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.approx_ne_infinity N _, ENNReal.ofReal_ne_top⟩)
      (approx_triangle_inequality D N x y)
    rw [ENNReal.toReal_add (hD.approx_ne_infinity N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (val_pair_nonneg _ _))] at h
    linarith

theorem approx_sup_equals_D (hD : extended_subadditive_lipschitz_structure D) (x : L) : ⨆ N, approximate_def D N x = D x := by
  refine le_antisymm (iSup_le fun N => approximate_def_le_self D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => approximate_def D N x) N).trans_lt hc)
  refine hD.rank_lower_semi_continuous y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => val_pair_nonneg _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, dist_comm_modular_lattice_metric_2]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem approx_step_measurable (hD : extended_subadditive_lipschitz_structure D) (N : ℕ) (x : step_function_structure_entropy_decomposition_determinant L) :
    Measurable fun a => approximate_def D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.approx_ne_infinity N _)] using ((hD.approx_is_additive N).D_step_measurable x).ennreal_ofReal

theorem D_step_measurable (hD : extended_subadditive_lipschitz_structure D) (x : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => D (x.step a) := by
  simpa [hD.approx_sup_equals_D] using Measurable.iSup fun N => hD.approx_step_measurable N x

private theorem lintegral_approx_step_eq_integral (hD : extended_subadditive_lipschitz_structure D) (N : ℕ) {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : step_function_bounded_support_probabilistic_independence_bounds x R) :
    ∫⁻ a, approximate_def D N (x.step a) = ENNReal.ofReal (∫ a, (approximate_def D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.approx_is_additive N).integrability_step_minus_step_function hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.approx_ne_infinity N _)]

theorem lintegral_D_step_subadditive (hD : extended_subadditive_lipschitz_structure D) (hm : top_val L = 1) {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : step_function_bounded_support_probabilistic_independence_bounds x R)
    (hy : step_function_bounded_support_probabilistic_independence_bounds y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, approximate_def D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.approx_step_measurable N _) fun _ _ h a => approximate_def_monotone_in_n D _ h]
    simp only [hD.approx_sup_equals_D]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => approximate_def_le_self D N _) (lintegral_mono fun a => approximate_def_le_self D N _))
  rw [hD.lintegral_approx_step_eq_integral N hx, hD.lintegral_approx_step_eq_integral N hy, hD.lintegral_approx_step_eq_integral N (hx.concat_bounded_by_sum hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.approx_is_additive N).integral_subadditivity_step_composition_integrability N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end extended_subadditive_lipschitz_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
