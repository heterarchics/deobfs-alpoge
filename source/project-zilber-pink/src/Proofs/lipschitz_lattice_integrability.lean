module

public import Proofs.bounded_path_discretization

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant valued_lattice
variable {L : Type*} [valued_complete_lattice L]
structure lower_semi_additive_function (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  rank_lower_semi_continuous : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => D1_lt_d (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure lipschitz_lattice_function (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  minimizer_stability : ∀ x y, f x - f y ≤ N * D1_lt_d x y
namespace lipschitz_lattice_function
variable {N : ℝ} {f : L → ℝ} {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ}
private theorem lipschitz_step_antitone (hf : lipschitz_lattice_function N f) (x : step_function_structure_entropy_decomposition_determinant L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.minimizer_stability (x.step b) (x.step a)
  rw [dist_of_le (x.anti h)] at this
  linarith
theorem D_measurable_along_path (hf : lipschitz_lattice_function N f) (x : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => f (x.step a) := by
  convert (hf.lipschitz_step_antitone x).measurable.sub
    ((Antitone.measurable fun _ _ h => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (x.anti h)).const_mul N) using 1
  ext; simp
theorem interval_integrable_step_composition_step_composition_integrability_3 (hf : lipschitz_lattice_function N f) (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.lipschitz_step_antitone x).intervalIntegrable (a := a) (b := b)).sub
    ((interval_integrable_step x a b).const_mul N) using 1
  ext; simp
theorem support_of_step_composition_bounded (hf : lipschitz_lattice_function N f) (hx : step_function_threshold_probabilistic_independence_bounds x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.step_above_radius_is_top h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem integrable_step_composition_step_composition_integrability_3 (hf : lipschitz_lattice_function N f) (hx : step_function_threshold_probabilistic_independence_bounds x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_of_step_composition_bounded hx)).1
    (hf.interval_integrable_step_composition_step_composition_integrability_3 x (-R) R).1
private theorem integral_neg_step_composition (hf : lipschitz_lattice_function N f) (hx : step_function_threshold_probabilistic_independence_bounds x R) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.integrable_step_composition_step_composition_integrability_3 hx
  rw [degree_integral_orthogonal_pair_lattice_steps, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem integral_step_lipschitz_bound (hf : lipschitz_lattice_function N f) (hN : 0 ≤ N) (hm : lift_sum_formula L = 1)
    (hx : step_function_threshold_probabilistic_independence_bounds x R) (hy : step_function_threshold_probabilistic_independence_bounds y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.s_nonneg hm
  have e : ∀ z : step_function_structure_entropy_decomposition_determinant L, step_function_threshold_probabilistic_independence_bounds z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.support_of_step_composition_bounded hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.interval_integrable_step_composition_step_composition_integrability_3 x _ _)
    (hf.interval_integrable_step_composition_step_composition_integrability_3 y _ _)]
  have hI := (hf.interval_integrable_step_composition_step_composition_integrability_3 x (-R) R).sub (hf.interval_integrable_step_composition_step_composition_integrability_3 y (-R) R)
  have hV := ((interval_integrable_step y (-R) R).sub
    (interval_integrable_step x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.minimizer_stability (y.step a) (x.step a)
        rw [dist_comm_modular_lattice_metric_3] at h₂
        rw [← dist_of_le (h a), abs_le]
        constructor <;> linarith [hf.minimizer_stability (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_diff_le_dist hm hR hx hy) hN
theorem integral_step_subadditive (hf : lipschitz_lattice_function N f) (hN : 0 ≤ N) (hm : lift_sum_formula L = 1) (hx : step_function_threshold_probabilistic_independence_bounds x R)
    (hy : step_function_threshold_probabilistic_independence_bounds y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.s_nonneg hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have slice_by_bool := hx.quantize_step hδ; have rotated_exponential := hy.quantize_step hδ
    have hc := sup_convolution_degree_subadditivity (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.step_approx_finite_range hδ) (hy.step_approx_finite_range hδ)
    rw [integral_neg_step_composition hf slice_by_bool, integral_neg_step_composition hf rotated_exponential, integral_neg_step_composition hf (slice_by_bool.add_bounded_doubles_radius rotated_exponential)] at hc
    have d : ∀ z : step_function_structure_entropy_decomposition_determinant L, N * dist z (z.quantize_step δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using approx_point_within_delta hδ z) hN
    have e₁ := hf.integral_step_lipschitz_bound hN hm slice_by_bool (hx.shift_error_bound (by linarith)) (step_approx_le_step hδ x)
    have e₂ := hf.integral_step_lipschitz_bound hN hm rotated_exponential (hy.shift_error_bound (by linarith)) (step_approx_le_step hδ y)
    have e₃ := hf.integral_step_lipschitz_bound hN hm (slice_by_bool.add_bounded_doubles_radius rotated_exponential) ((hx.add_bounded_doubles_radius hy).shift_error_bound (by linarith))
      (add_monotone_step (step_approx_le_step hδ x) (step_approx_le_step hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (shift_preserves_distance_orthogonal_shift_algebra x y (x.quantize_step δ 0 hδ) (y.quantize_step δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end lipschitz_lattice_function
def lipschitz_envelope (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * D1_lt_d x y)
theorem lipschitz_envelope_le_self (D : L → ℝ≥0∞) (N : ℕ) (x : L) : lipschitz_envelope D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * D1_lt_d x y)) x).trans (by simp [dist_self_eq_zero_modular_lattice_metric])
theorem lipschitz_envelope_monotone_in_N (D : L → ℝ≥0∞) (x : L) : Monotone fun N => lipschitz_envelope D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (dist_nonneg_modular_lattice_metric x y)))
theorem lipschitz_envelope_triangle (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    lipschitz_envelope D N x ≤ lipschitz_envelope D N x' + ENNReal.ofReal (N * D1_lt_d x x') := by
  rw [lipschitz_envelope, lipschitz_envelope, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [edist_triangle_inequality x x' y]) N.cast_nonneg
namespace lower_semi_additive_function
variable {D : L → ℝ≥0∞}
theorem lipschitz_envelope_finite (hD : lower_semi_additive_function D) (N : ℕ) (x : L) : lipschitz_envelope D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * D1_lt_d x y)) ⊥)
private theorem lipschitz_envelope_submodular (hD : lower_semi_additive_function D) (N : ℕ) (x x' : L) :
    lipschitz_envelope D N (x ⊔ x') + lipschitz_envelope D N (x ⊓ x') ≤ lipschitz_envelope D N x + lipschitz_envelope D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (dist_nonneg_modular_lattice_metric _ _)) (mul_nonneg N.cast_nonneg (dist_nonneg_modular_lattice_metric _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (four_element_inequality x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem lipschitz_envelope_lipschitz (hD : lower_semi_additive_function D) (N : ℕ) : lipschitz_lattice_function N fun x => (lipschitz_envelope D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((lipschitz_envelope_le_self D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((lipschitz_envelope_le_self D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.lipschitz_envelope_finite N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.lipschitz_envelope_submodular N a b) (t _) (t _)
  minimizer_stability a b := by
    have h := ENNReal.toReal_le_add (lipschitz_envelope_triangle D N a b) (hD.lipschitz_envelope_finite N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (dist_nonneg_modular_lattice_metric a b))] at h
    linarith
theorem lipschitz_envelope_sup_equals_D (hD : lower_semi_additive_function D) (x : L) : ⨆ N, lipschitz_envelope D N x = D x := by
  set c := ⨆ N, lipschitz_envelope D N x
  refine le_antisymm (iSup_le fun N => lipschitz_envelope_le_self D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => lipschitz_envelope D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.rank_lower_semi_continuous y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg_modular_lattice_metric _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (dist_nonneg_modular_lattice_metric _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [dist_comm_modular_lattice_metric_3, le_div_iff₀ (by positivity)]
  linarith
private theorem lipschitz_envelope_measurable_along_path (hD : lower_semi_additive_function D) (N : ℕ) (x : step_function_structure_entropy_decomposition_determinant L) :
    Measurable fun a => lipschitz_envelope D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.lipschitz_envelope_finite] using
    ((hD.lipschitz_envelope_lipschitz N).D_measurable_along_path x).ennreal_ofReal
theorem D_measurable_along_path (hD : lower_semi_additive_function D) (x : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.lipschitz_envelope_sup_equals_D] using Measurable.iSup fun N => hD.lipschitz_envelope_measurable_along_path N x
private theorem lintop_step_eq_integral_of_real (hD : lower_semi_additive_function D) (N : ℕ) {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hx : step_function_threshold_probabilistic_independence_bounds x R) :
    ∫⁻ a, lipschitz_envelope D N (x.step a) = ENNReal.ofReal (∫ a, (lipschitz_envelope D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.lipschitz_envelope_lipschitz N).integrable_step_composition_step_composition_integrability_3 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.lipschitz_envelope_finite]
theorem lintop_D_step_subadditive (hD : lower_semi_additive_function D) (hm : lift_sum_formula L = 1) {x y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ}
    (hx : step_function_threshold_probabilistic_independence_bounds x R) (hy : step_function_threshold_probabilistic_independence_bounds y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : step_function_structure_entropy_decomposition_determinant L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, lipschitz_envelope D N (z.step a) := fun z => by
    simp_rw [← hD.lipschitz_envelope_sup_equals_D]
    exact lintegral_iSup (fun N => hD.lipschitz_envelope_measurable_along_path N z) fun N M h a => lipschitz_envelope_monotone_in_N D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.lintop_step_eq_integral_of_real N (hx.add_bounded_doubles_radius hy), hD.lintop_step_eq_integral_of_real N hx, hD.lintop_step_eq_integral_of_real N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.lipschitz_envelope_lipschitz N).integral_step_subadditive (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end lower_semi_additive_function

end entropy_decomposition_determinant.probabilistic_independence_bounds
