module

public import Proofs.step_function_distance_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem fatou_lemma_ennreal {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' extract_witness_from_existential_bounded_field_degree_framework.frequently

theorem integral_step_function_distance_bound (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ a, ENNReal.ofReal (D1_lt_d (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(lift_sum_formula L) * symmetric_distance_orthogonal_pair_lattice_steps x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_step_distance x y)
    (ae_of_all _ fun _ => dist_nonneg_modular_lattice_metric _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integral_step_distance_bound x y))

theorem summable_implies_ae_summable_steps {x y : ℕ → step_function_structure_entropy_decomposition_determinant L} (h : Summable fun n => symmetric_distance_orthogonal_pair_lattice_steps (x n) (y n)) :
    ∀ᵐ a, Summable fun n => D1_lt_d ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (D1_lt_d ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurable_step_distance _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => integral_step_function_distance_bound _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (symmetric_distance_nonnegative _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (measurable_step_distance (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (dist_nonneg_modular_lattice_metric _ _)] using ENNReal.summable_toReal ha.ne

theorem subsequence_convergence_ae {x : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L}
    (h : Tendsto (fun n => symmetric_distance_orthogonal_pair_lattice_steps (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => D1_lt_d ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => symmetric_distance_orthogonal_pair_lattice_steps (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (summable_implies_ae_summable_steps (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => symmetric_distance_nonnegative _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem cauchy_convergence_existence {s : ℕ → L} (h : Summable fun n => D1_lt_d (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => D1_lt_d (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := valued_lattice.metric_space_instance_modular_lattice_metric_3
  have _ := valued_lattice.is_adic_complete_span_p (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem exists_antitone_step_limit {u : ℕ → step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => D1_lt_d ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => D1_lt_d ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => D1_lt_d ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => D1_lt_d ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have h_weight_symmetric : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    tendsto_le_of_eventually_le_modular_lattice_metric_3 (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have solve_linear_system : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => h_weight_symmetric a ha c hc.1 hc.2.le
  have zmod_two : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (zmod_two a ha a' h'))
    rw [← valued_lattice.antisymmetry_of_val (solve_linear_system a ha) hle]
    exact hw a ha

theorem tail_integral_sq_bound (x : step_function_structure_entropy_decomposition_determinant L) : ∫⁻ t in Ioi (0:ℝ), x.measure_m_equals_opaque_constant {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.measure_m_equals_opaque_constant) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.measure_m_equals_opaque_constant) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (identity_memLp_two x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem lintegral_step_bound_step_integral_minimizer (x : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.measure_m_equals_opaque_constant) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (tail_integral_sq_bound x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← real_icI_eq_val_step, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem lintegral_neg_step_bound (x : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (lift_sum_formula L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.measure_m_equals_opaque_constant) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (tail_integral_sq_bound x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← real_iio_eq_total_minus_step, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendsto_val_of_rep {s : ℕ → L} {b : L} (h : Tendsto (fun n => D1_lt_d (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact abs_val_diff_le_dist_modular_lattice_metric_3 _ _) h

theorem nonneg_integrand_lower_bound_zero {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra kernel_nonzero
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact kernel_nonzero (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem integrable_on_limit_dominated {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (g_at_base : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ g_at_base))).2 ((fatou_lemma_ennreal hf lim (.of_forall extract_witness_from_existential_bounded_field_degree_framework)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem antitone_limit_integrable {u : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => D1_lt_d ((u n).step a) (y a)) atTop (𝓝 0))
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ n, ∫ s, s ^ 2 ∂(u n).measure_m_equals_opaque_constant ≤ B) :
    step_function_props y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    integrable_on_limit_dominated (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val_of_rep ht).const_mul t))
      fun n => (lintegral_step_bound_step_integral_minimizer (u n)).trans (ENNReal.ofReal_le_ofReal (extract_witness_from_existential_bounded_field_degree_framework n))
  have step_mean_zero_7 : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (lift_sum_formula L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have h_diophantine_approx : IntegrableOn (fun t => t * (lift_sum_formula L - val (y (-t)))) (Ioi 0) :=
    integrable_on_limit_dominated (f := fun n t => t * (lift_sum_formula L - val ((u n).step (-t))))
      (fun n => step_mean_zero_7 _ (u n).anti) (step_mean_zero_7 y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_le_diameter _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((tendsto_val_of_rep ht).const_sub _).const_mul t))
      fun n => (lintegral_neg_step_bound (u n)).trans (ENNReal.ofReal_le_ofReal (extract_witness_from_existential_bounded_field_degree_framework n))
  have bot : ⨅ a, y a = ⊥ := valued_complete_lattice.nonpositive_implies_bot (le_of_eq
    (nonneg_integrand_lower_bound_zero (g := fun t => val (y t)) hPos (step_function_structure_entropy_decomposition_determinant.val_nonneg_orthogonal_pair_lattice_steps_3 _)
      fun t => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := valued_complete_lattice.val_ge_diameter_eq_top (by
    linarith [nonneg_integrand_lower_bound_zero (g := fun t => lift_sum_formula L - val (y (-t))) h_diophantine_approx
      (sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_le_diameter (⨆ a, y a)))
      fun t => sub_le_sub_left (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using h_diophantine_approx.neg

theorem second_moment_triangle_inequality_step_function_convergence_3 (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫ s, s ^ 2 ∂x.measure_m_equals_opaque_constant ≤ 2 * symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.measure_m_equals_opaque_constant := by
  have h1 := ((difference_memLp_two x y).integrable_sq).const_mul 2
  have h2 := ((snd_memLp_two_product_measure x y).integrable_sq).const_mul 2
  rw [← joint_measure_fst_marginal_eq x y, ← product_measure_snd_eq_second x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), sq_eq_integral_diff_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (fst_memLp_two_product_measure x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem cross_distance_inequality_step_function_convergence (x y v : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    cross_rel x y r + cross_rel y x r ≤ cross_rel x v r + cross_rel v x r + ∫ a, D1_lt_d (v.step a) (y.step a) := by
  have h1 := shift_distance_triangle_step_function_convergence x v y r 0
  have h2 := shift_distance_triangle_step_function_convergence y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : cross_rel v y 0 + cross_rel y v 0 = ∫ a, D1_lt_d (v.step a) (y.step a) := by
    simpa [step_function_structure_entropy_decomposition_determinant.cross_rel, dist_eq_rel_add] using (integral_add (integrable_rel_step v y 0) (integrable_rel_step y v 0)).symm
  linarith

theorem directed_distance_integral_identity (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (cross_rel x y r + cross_rel y x r) =
      ENNReal.ofReal (symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 / 2) := by
  rw [sq_eq_sum_integrals, ← integral_add (integrable_on x y) (integrable_on y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => cross_rel x y r + cross_rel y x r)
      ((integrable_on x y).add (integrable_on y x))
      (ae_of_all _ fun r => add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 _ _ _) (nonneg_orthogonal_pair_lattice_steps_2 _ _ _))]

theorem distance_limit_bound_step_function_convergence_3 {x y : step_function_structure_entropy_decomposition_determinant L} {v : ℕ → step_function_structure_entropy_decomposition_determinant L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, D1_lt_d ((v n).step a) (y.step a)) atTop (𝓝 0))
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ᶠ n in atTop, symmetric_distance_orthogonal_pair_lattice_steps x (v n) ≤ C) : symmetric_distance_orthogonal_pair_lattice_steps x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, D1_lt_d ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => dist_nonneg_modular_lattice_metric _ _
  have hm : ∀ a b : step_function_structure_entropy_decomposition_determinant L, Measurable (cross_rel a b) := fun a b => (antitone_step_function_convergence_3 a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (cross_rel x y r + cross_rel y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine fatou_lemma_ennreal
      (f := fun n r => min (cross_rel x y r + cross_rel y x r) (cross_rel x (v n) r + cross_rel (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (extract_witness_from_existential_bounded_field_degree_framework.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (cross_rel x y r + cross_rel y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [cross_distance_inequality_step_function_convergence x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [directed_distance_integral_identity]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [symmetric_distance_nonnegative x (v n)])
  rw [directed_distance_integral_identity, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [symmetric_distance_nonnegative x y]

theorem dist_continuous (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => D1_lt_d (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => D1_lt_d p (s n)) atTop (𝓝 (D1_lt_d p b)) := by
  let _ : MetricSpace L := valued_lattice.metric_space_instance_modular_lattice_metric_3
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem cauchy_convergence_exponential (u : ℕ → step_function_structure_entropy_decomposition_determinant L)
    (h : ∀ N n m, N ≤ n → N ≤ m → symmetric_distance_orthogonal_pair_lattice_steps (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => symmetric_distance_orthogonal_pair_lattice_steps (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := exists_antitone_step_limit (u := u)
    ((summable_implies_ae_summable_steps (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => symmetric_distance_nonnegative _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      cauchy_convergence_existence (s := fun n => (u n).step a) ha)
  have hy : step_function_props y := antitone_limit_integrable (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).measure_m_equals_opaque_constant) anti left lim
    fun n => by
      nlinarith [second_moment_triangle_inequality_step_function_convergence_3 (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, symmetric_distance_nonnegative (u n) (u 0)]
  have to_transfer_data := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, D1_lt_d ((u m).step a) ((step_function_structure_entropy_decomposition_determinant.of_exists_and_bound y hy).step a) ≤ √(lift_sum_formula L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrable_step_distance (u m) (step_function_structure_entropy_decomposition_determinant.of_exists_and_bound y hy)) (ae_of_all _ fun a => dist_nonneg_modular_lattice_metric _ _)]
    exact fatou_lemma_ennreal (fun j => measurable_step_distance (u m) (u j))
      (lim.mono fun a ha => dist_continuous _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (integral_step_function_distance_bound _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have h_last_bound_4 : Tendsto (fun m => ∫ a, D1_lt_d ((u m).step a) ((step_function_structure_entropy_decomposition_determinant.of_exists_and_bound y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => dist_nonneg_modular_lattice_metric _ _) hl
      (by simpa using to_transfer_data.const_mul (√(lift_sum_formula L)))
  exact ⟨step_function_structure_entropy_decomposition_determinant.of_exists_and_bound y hy, squeeze_zero (fun n => symmetric_distance_nonnegative _ _) (fun n => distance_limit_bound_step_function_convergence_3
    (v := u) (by positivity) h_last_bound_4 ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    to_transfer_data⟩

end entropy_decomposition_determinant.step_function_convergence
