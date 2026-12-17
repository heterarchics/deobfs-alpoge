module

public import Proofs.step_function_distance

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem fatou_lemma_limsup_integral {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (build_step_result : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' build_step_result.frequently

theorem step_value_integral_bound (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ a, ENNReal.ofReal (join_meet_val_diff (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(top_val L) * symmetric_distance_orthogonal_pair_lattice_steps x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_distance_step x y) (.of_forall fun a => symmetric_rel_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_distance_bound x y)

theorem summable_implies_ae_summable_step {x y : ℕ → step_function_structure_entropy_decomposition_determinant L} (h : Summable fun n => symmetric_distance_orthogonal_pair_lattice_steps (x n) (y n)) :
    ∀ᵐ a, Summable fun n => join_meet_val_diff ((x n).step a) ((y n).step a) := by
  have lp_element_measurable : ∀ n, Measurable fun a => ENNReal.ofReal (join_meet_val_diff ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_distance_step _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (join_meet_val_diff ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (lp_element_measurable n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => step_value_integral_bound (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (symmetric_distance_nonnegative _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum lp_element_measurable) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (symmetric_rel_nonneg _ _)] using ENNReal.summable_toReal ha.ne

theorem convergence_subsequence_step_values {x : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L} (h : Tendsto (fun n => symmetric_distance_orthogonal_pair_lattice_steps (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => join_meet_val_diff ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => symmetric_distance_orthogonal_pair_lattice_steps (x (k n)) y :=
    .of_nonneg_of_le (fun n => symmetric_distance_nonnegative _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (summable_implies_ae_summable_step (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem cauchy_sequence_converges_step_function_convergence {s : ℕ → L} (h : Summable fun n => join_meet_val_diff (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => join_meet_val_diff (s n) b) atTop (𝓝 0) := by
  let := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L)
  have cauchy_schwarz_pos_def : CauchySeq s := cauchySeq_of_summable_dist h
  exact full_limit_construction s (Metric.cauchySeq_iff.1 cauchy_schwarz_pos_def)

theorem antitone_limit_construction {u : ℕ → step_function_structure_entropy_decomposition_determinant L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => join_meet_val_diff ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => join_meet_val_diff ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => join_meet_val_diff ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    tendsto_le_of_eventually_le_modular_lattice_metric_2 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have val_antitone : Antitone fun a => val (y a) := fun a b h => valued_lattice.val_monotone_modular_lattice_metric_2 (anti h)
    filter_upwards [h, val_antitone.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using valued_lattice.val_monotone_modular_lattice_metric_2 (below a ha b hb)
    exact val_antisymm (above a ha) le ▸ hs a ha

theorem tail_measure_integral_bound (x : step_function_structure_entropy_decomposition_determinant L) : ∫⁻ t in Ioi (0:ℝ), x.C_measure_equals {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.C_measure_equals) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.C_measure_equals (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (identity_memLp2 x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem lintee_step_val_bound_by_weak_norm_sq (x : step_function_structure_entropy_decomposition_determinant L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.C_measure_equals) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (tail_measure_integral_bound x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← real_icI_eq_val_step, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem integral_step_bound_step_integral_minimizer (x : step_function_structure_entropy_decomposition_determinant L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (top_val L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.C_measure_equals) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (tail_measure_integral_bound x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← real_iio_eq_total_minus_step, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_val {s : ℕ → L} {b : L} (h : Tendsto (fun n => join_meet_val_diff (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_diff_le_dist_modular_lattice_metric_2 _ _) h)

theorem nonneg_lower_bound_zero {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem antitone_limit_bounded_moment {u : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => join_meet_val_diff ((u n).step a) (y a)) atTop (𝓝 0)) (build_step_result : ∀ n, ∫ s, s ^ 2 ∂(u n).C_measure_equals ≤ B) :
    step_function_props y := by
  have lp_element_measurable : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => valued_lattice.val_monotone_modular_lattice_metric_2 (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun entropy_bound_m g₀ le => ⟨(measurable_id'.mul entropy_bound_m).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (lp_element_measurable anti) (fun _ => valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _) <| fatou_lemma_limsup_integral
      (fun n => measurable_id'.mul (lp_element_measurable (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val ht).const_mul t))
      (.of_forall fun n => (lintee_step_val_bound_by_weak_norm_sq (u n)).trans (ENNReal.ofReal_le_ofReal (build_step_result n)))
  have neg : IntegrableOn (fun t => t * (top_val L - val (y (-t)))) (Ioi 0) :=
    finite (((lp_element_measurable anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (valued_complete_lattice.val_le_top _)) <|
      fatou_lemma_limsup_integral (fun n => measurable_id'.mul (((lp_element_measurable (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_val ht).const_sub _).const_mul t))
        (.of_forall fun n => (integral_step_bound_step_integral_minimizer (u n)).trans (ENNReal.ofReal_le_ofReal (build_step_result n)))
  refine ⟨anti, left, valued_complete_lattice.val_ge_diameter_eq_top (sub_nonpos.1 (le_of_eq ?_)), valued_complete_lattice.val_nonpos_eq_bot (le_of_eq ?_), pos, ?_⟩
  · exact nonneg_lower_bound_zero neg (sub_nonneg.2 (valued_complete_lattice.val_le_top _))
      fun t => sub_le_sub_left (valued_lattice.val_monotone_modular_lattice_metric_2 (le_iSup y _)) _
  · exact nonneg_lower_bound_zero pos (valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 _) fun t => valued_lattice.val_monotone_modular_lattice_metric_2 (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem second_moment_triangle_inequality_step_function_convergence_2 (x y : step_function_structure_entropy_decomposition_determinant L) : ∫ s, s ^ 2 ∂x.C_measure_equals ≤ 2 * symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.C_measure_equals := by
  have i₁ := (difference_memLp_two x y).integrable_sq.const_mul 2
  have i₂ := (snd_memLp2_coupling x y).integrable_sq.const_mul 2
  rw [← coupling_fst_map_eq x y, ← coupling_snd_map_eq x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), squared_distance_integral_identity, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (fst_memLp2_coupling x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem triangle_inequality_with_integral_bound (x y v : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    cross_rel x y r + cross_rel y x r ≤ cross_rel x v r + cross_rel v x r + ∫ a, join_meet_val_diff (v.step a) (y.step a) := by
  have h₁ := distance_triangle_inequality_step_function_convergence x v y r 0
  have h₂ := distance_triangle_inequality_step_function_convergence y v x 0 r
  have h₃ := integral_add (rel_of_step_functions_integrable v y 0) (rel_of_step_functions_integrable y v 0)
  simp only [add_zero, zero_add, sub_zero, ← symmetric_rel_decomposition, cross_rel] at *
  linarith

theorem integral_of_distance_sum_equals_half_sq (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (cross_rel x y r + cross_rel y x r) = ENNReal.ofReal (symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => cross_rel x y r + cross_rel y x r) (Ioi 0) := (integrable_on_positive_reals_of_pair_function x y).add (integrable_on_positive_reals_of_pair_function y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps _ _ _) (distance_nonneg_orthogonal_pair_lattice_steps _ _ _)),
    squared_distance_as_two_integrals, integral_add (integrable_on_positive_reals_of_pair_function x y) (integrable_on_positive_reals_of_pair_function y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem distance_limit_bound_step_function_convergence_2 {x y : step_function_structure_entropy_decomposition_determinant L} {v : ℕ → step_function_structure_entropy_decomposition_determinant L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, join_meet_val_diff ((v n).step a) (y.step a)) atTop (𝓝 0))
    (build_step_result : ∀ᶠ n in atTop, symmetric_distance_orthogonal_pair_lattice_steps x (v n) ≤ C) : symmetric_distance_orthogonal_pair_lattice_steps x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => cross_rel x (v n) r + cross_rel (v n) x r) atTop (𝓝 (cross_rel x y r + cross_rel y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := triangle_inequality_with_integral_bound x y (v n) r
    have h₂ := triangle_inequality_with_integral_bound x (v n) y r
    simp only [dist_comm_modular_lattice_metric_2 (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have integrable_limit_nonneg := fatou_lemma_limsup_integral (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (pair_function_antitone x (v n)).measurable.fun_add (pair_function_antitone (v n) x).measurable) (.of_forall conv)
    (build_step_result.mono fun n hn => by
      rw [integral_of_distance_sum_equals_half_sq]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact symmetric_distance_nonnegative _ _))
  rw [integral_of_distance_sum_equals_half_sq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at integrable_limit_nonneg
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_val_of_ultraproduct (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => join_meet_val_diff (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => join_meet_val_diff p (s n)) atTop (𝓝 (join_meet_val_diff p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := triangle_inequality_relation p (s n) b
  have h₂ := triangle_inequality_relation p b (s n)
  rw [dist_comm_modular_lattice_metric_2 b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem cauchy_sequence_has_limit_step_function_convergence (u : ℕ → step_function_structure_entropy_decomposition_determinant L) (h : ∀ N n m, N ≤ n → N ≤ m → symmetric_distance_orthogonal_pair_lattice_steps (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => symmetric_distance_orthogonal_pair_lattice_steps (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => symmetric_distance_orthogonal_pair_lattice_steps (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => symmetric_distance_nonnegative _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := antitone_limit_construction ((summable_implies_ae_summable_step sum).mono fun a => cauchy_sequence_converges_step_function_convergence)
  have build_step_result : ∀ n, ∫ s, s ^ 2 ∂(u n).C_measure_equals ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).C_measure_equals := fun n => by
    refine (second_moment_triangle_inequality_step_function_convergence_2 (u n) (u 0)).trans ?_
    gcongr
    exacts [symmetric_distance_nonnegative _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : step_function_structure_entropy_decomposition_determinant L := .of_fintype_sum s (antitone_limit_bounded_moment anti left lim build_step_result)
  have of_target : ∀ n, ∀ᶠ m in atTop, symmetric_distance_orthogonal_pair_lattice_steps (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have is_isometric_embedding_convex_comb : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, join_meet_val_diff ((u n).step a) (y.step a) ≤ √(top_val L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_distance_step _ y) (.of_forall fun a => symmetric_rel_nonneg _ _)]
    refine fatou_lemma_limsup_integral (fun m => measurable_distance_step (u n) (u m)) (lim.mono fun a => tendsto_val_of_ultraproduct _)
      ((of_target n).mono fun m hm => (step_value_integral_bound _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, join_meet_val_diff ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => symmetric_rel_nonneg _ _) one (by simpa using is_isometric_embedding_convex_comb.const_mul √(top_val L))
  exact ⟨y, squeeze_zero (fun n => symmetric_distance_nonnegative _ _) (fun n => distance_limit_bound_step_function_convergence_2 (by positivity) l1 (of_target n)) is_isometric_embedding_convex_comb⟩

end entropy_decomposition_determinant.step_function_convergence
