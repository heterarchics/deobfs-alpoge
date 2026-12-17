module
public import Proofs.depth_level_set_volume
public import Proofs.depth_measurable

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open MeasureTheory Set
open scoped ENNReal

private theorem depth_upper_bound_depth_threshold_counting_2 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    depth m c μ ≤ m / 8 * min μ 1 * Real.exp (-c) := by
  have hsub : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ} ⊆
      Ioo 0 (m / 8 * min μ 1 * Real.exp (-c)) := by
    rintro v ⟨boolean_component_weight, hlt⟩
    refine ⟨boolean_component_weight, ?_⟩
    have h1 := hlt.trans_le (integral_log_upper_bound hm boolean_component_weight hμ)
    rw [ENNReal.ofReal_lt_ofReal_iff'] at h1
    have hpos : 0 < m * min μ 1 / (8 * v) := by positivity
    have h2 := (Real.lt_log_iff_exp_lt hpos).1 h1.1
    rw [lt_div_iff₀ (by positivity)] at h2
    have he := Real.exp_pos c
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ he]
    nlinarith
  unfold depth
  have hfin : volume (Ioo 0 (m / 8 * min μ 1 * Real.exp (-c))) ≠ ⊤ := by simp [Real.volume_Ioo]
  calc (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ}).toReal
      ≤ (volume (Ioo 0 (m / 8 * min μ 1 * Real.exp (-c)))).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = m / 8 * min μ 1 * Real.exp (-c) := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]

theorem depth_integrable {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    IntegrableOn (fun c : ℝ => depth m c μ) (Ioi 0) := by
  have hg : IntegrableOn (fun c : ℝ => m / 8 * min μ 1 * Real.exp (-c)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  refine hg.mono' ((depth_antitone_in_mu hm μ).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold depth; exact ENNReal.toReal_nonneg)]
  exact depth_upper_bound_depth_threshold_counting_2 hm hμ

private theorem depth_integral_equals_lintegral {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = (∫⁻ v in Ioi 0, antitone_on_interval m v μ).toReal := by
  have hfin : ∀ v : ℝ, 0 < v → antitone_on_interval m v μ ≠ ⊤ := fun v boolean_component_weight =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (integral_log_upper_bound hm boolean_component_weight hμ)
  have hmeas : Measurable fun v : ℝ => antitone_on_interval m v μ :=
    Antitone.measurable fun v v' h => integral_antitone_in_v hm h μ
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun c => depth m c μ)
    (ae_of_all _ fun c => ENNReal.toReal_nonneg)
    (depth_measurable_depth_threshold_counting hm μ).aestronglyMeasurable]
  congr 1
  have h_integral_eq_4 : ∫⁻ v in Ioi 0, ENNReal.ofReal (antitone_on_interval m v μ).toReal =
      ∫⁻ t in Ioi 0, volume.restrict (Ioi (0 : ℝ)) {v | t < (antitone_on_interval m v μ).toReal} :=
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v => ENNReal.toReal_nonneg)
      hmeas.ennreal_toReal.aemeasurable
  have h1 : ∫⁻ v in Ioi 0, antitone_on_interval m v μ = ∫⁻ v in Ioi 0, ENNReal.ofReal (antitone_on_interval m v μ).toReal :=
    setLIntegral_congr_fun measurableSet_Ioi (fun v boolean_component_weight => (ENNReal.ofReal_toReal (hfin v boolean_component_weight)).symm)
  rw [h1, h_integral_eq_4]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun c hc => ?_)
  have hc : (0 : ℝ) < c := hc
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have h_set_eq_singleton : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ} =
      {v : ℝ | c < (antitone_on_interval m v μ).toReal} ∩ Ioi 0 := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi]
    constructor
    · rintro ⟨boolean_component_weight, h⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v boolean_component_weight)).1 h, boolean_component_weight⟩
    · rintro ⟨h, boolean_component_weight⟩
      exact ⟨boolean_component_weight, (ENNReal.ofReal_lt_iff_lt_toReal hc.le (hfin v boolean_component_weight)).2 h⟩
  have hsub : {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ} ⊆ Ioo 0 (m * min μ 1 / 8) := by
    rintro v ⟨boolean_component_weight, h⟩
    refine ⟨boolean_component_weight, ?_⟩
    by_contra hle
    push Not at hle
    rw [integral_vanishes_large_v hm hμ (by linarith : m * min μ 1 ≤ 8 * v)] at h
    simp at h
  have kernel_nonzero_2 : volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hsub)
  rw [depth, ENNReal.ofReal_toReal kernel_nonzero_2, h_set_eq_singleton]

private theorem measurable_depth_threshold_counting (m : ℝ) :
    Measurable fun p : ℝ × ℝ => cone_energy_form m p.1 p.2 := by
  unfold cone_energy_form
  fun_prop

private theorem lintegral_closed_form_depth_threshold_counting_2 {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    ∫⁻ v in Ioi 0, cone_energy_form m v u = ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) := by
  set k := 4 / (m * u) with k_def_2
  have hk : 0 < k := by positivity
  have h_sum_elim_eq : ∀ v : ℝ, 4 * v / (m * u) = k * v := fun v => by rw [k_def_2]; ring
  unfold cone_energy_form
  simp_rw [h_sum_elim_eq]
  set a := 1 - 2 * u with a_norm_sq
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun v boolean_component_weight => by
      have hv' : (0 : ℝ) < v := boolean_component_weight
      have : a - k * v ≤ 0 := by nlinarith
      simp [max_eq_right this])]
    simp
  · set T := a / k with newton_map
    have hT : 0 < T := div_pos ha hk
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h2 : ∫⁻ v in Ioi T, ENNReal.ofReal ((max (a - k * v) 0) ^ 2 / u) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun v boolean_component_weight => by
        have hv' : T < v := boolean_component_weight
        have : a < k * v := by
          have := (div_lt_iff₀ hk).1 hv'
          linarith
        simp [sub_nonpos.2 this.le])]
      simp
    rw [h2, add_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun v => ENNReal.ofReal ((a - k * v) ^ 2 / u))
      (fun v boolean_component_weight => by
        have hv' : v ≤ T := boolean_component_weight.2
        have : k * v ≤ a := by
          have := (le_div_iff₀ hk).1 hv'
          linarith
        simp only [max_eq_left (sub_nonneg.2 this)])]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Ioc (by fun_prop)))
      (by
        filter_upwards with v
        positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => (a - k * v) ^ 3 * (-1 / (3 * k * u)))
        (fun x _ => by
          have h1 : HasDerivAt (fun v => a - k * v) (-k) x := by
            simpa using ((hasDerivAt_id' x).const_mul k).const_sub a
          have h := (h1.pow 3).mul_const (-1 / (3 * k * u))
          convert h using 1
          field_simp
          ring)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [max_eq_left ha.le, newton_map, k_def_2]
    field_simp
    ring

private theorem lintegral_cubic_closed_form {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    ∫⁻ u in Ioc 0 s, ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) =
      ENNReal.ofReal (m / 96 * (1 - (1 - 2 * s) ^ 4)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun u => ENNReal.ofReal (m * (1 - 2 * u) ^ 3 / 12))
    (fun u hu => by
      have hu' : u ≤ s := hu.2
      have : 0 ≤ 1 - 2 * u := by linarith
      simp only [max_eq_left this])]
  rw [← ofReal_integral_eq_lintegral_ofReal ((Continuous.integrableOn_Ioc (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u ≤ s := hu.2
      have : 0 ≤ 1 - 2 * u := by linarith
      positivity)]
  congr 1
  rw [← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => (1 - 2 * u) ^ 4 * (-m / 96))
      (fun x _ => by
        have h1 : HasDerivAt (fun u => 1 - 2 * u) (-2) x := by
          simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
        have h := (h1.pow 4).mul_const (-m / 96)
        convert h using 1
        push_cast
        ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

private theorem lintegral_closed_form_depth_threshold_counting_3 {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫⁻ v in Ioi 0, antitone_on_interval m v μ = ENNReal.ofReal (m / 96 * (1 - (max (1 - μ) 0) ^ 4)) := by
  unfold antitone_on_interval
  rw [lintegral_lintegral_swap (measurable_depth_threshold_counting m).aemeasurable]
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun u hu => lintegral_closed_form_depth_threshold_counting_2 hm hu.1)]
  rcases le_or_gt μ 1 with h1 | h1
  · rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_cubic_closed_form hm (by positivity) (by linarith)]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - μ)]
    congr 2
    ring
  · rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 : ℝ) / 2 < μ / 2),
      lintegral_union measurableSet_Ioo
        (disjoint_left.2 fun x h1 h2 => absurd h2.1 (not_lt.2 h1.2))]
    have h2 : ∫⁻ u in Ioo (1 / 2) (μ / 2), ENNReal.ofReal (m * (max (1 - 2 * u) 0) ^ 3 / 12) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0) (fun u hu => by
        have hu' : (1 : ℝ) / 2 < u := hu.1
        have : 1 - 2 * u ≤ 0 := by linarith
        simp [max_eq_right this])]
      simp
    rw [h2, add_zero, lintegral_cubic_closed_form hm (by norm_num) le_rfl,
      max_eq_right (by linarith : 1 - μ ≤ 0)]
    norm_num

theorem depth_integral_closed_form {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    ∫ c in Ioi 0, depth m c μ = m / 96 * (1 - (max (1 - μ) 0) ^ 4) := by
  rw [depth_integral_equals_lintegral hm hμ, lintegral_closed_form_depth_threshold_counting_3 hm hμ,
    ENNReal.toReal_ofReal]
  have h1 : max (1 - μ) 0 ^ 4 ≤ 1 :=
    pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
  exact mul_nonneg (by positivity) (by linarith)

theorem depth_upper_bound_depth_threshold_counting_3 {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (hc : 0 ≤ c) :
    depth m c μ ≤ m / 8 * min μ 1 * Real.exp (-c) := by
  exact depth_upper_bound_depth_threshold_counting_2 hm hμ

theorem depth_tail_integral_bound {m μ Ω : ℝ} (hm : 1 ≤ m) (hμ : 0 < μ) (sym_implies : Real.log m ≤ Ω) :
    ∫ c in Ioi Ω, depth m c μ ≤ min μ 1 := by
  have hm0 : 0 < m := by linarith
  have h_omega_ne_zero : 0 ≤ Ω := (Real.log_nonneg hm).trans sym_implies
  have hint : IntegrableOn (fun c => depth m c μ) (Ioi Ω) :=
    (depth_integrable hm0 hμ).mono_set (Ioi_subset_Ioi h_omega_ne_zero)
  have hg : IntegrableOn (fun c : ℝ => m / 8 * min μ 1 * Real.exp (-c)) (Ioi Ω) :=
    (integrableOn_exp_neg_Ioi Ω).const_mul _
  have exists_orthogonal_nilpotent_element : 0 ≤ min μ 1 := by positivity
  have exp_nilpotent_intertiner : Real.exp (-Ω) ≤ 1 / m := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le hm0 ?_
    rw [← Real.exp_log hm0]
    exact Real.exp_le_exp.2 sym_implies
  calc ∫ c in Ioi Ω, depth m c μ ≤ ∫ c in Ioi Ω, m / 8 * min μ 1 * Real.exp (-c) :=
        setIntegral_mono_on hint hg measurableSet_Ioi
          (fun c hc => depth_upper_bound_depth_threshold_counting_3 hm0 hμ (h_omega_ne_zero.trans (le_of_lt hc)))
    _ = m / 8 * min μ 1 * Real.exp (-Ω) := by rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ m / 8 * min μ 1 * (1 / m) := by gcongr
    _ = min μ 1 / 8 := by field_simp
    _ ≤ min μ 1 := by linarith

private theorem vanishes_large_v {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) (hu : 0 < u) (hu' : u ≤ 4 * μ / m) : cone_energy_form m (j * μ) u = 0 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h_mu_bound_2 : m * u ≤ 4 * μ := by
    have := (le_div_iff₀ hm).1 hu'
    linarith
  have h1 : 1 ≤ 4 * (j * μ) / (m * u) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : max (1 - 2 * u - 4 * (j * μ) / (m * u)) 0 = 0 := max_eq_right (by linarith)
  rw [cone_energy_form, h2]
  simp

private theorem lintegral_interval_decomposition (f : ℝ → ℝ≥0∞) {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ u in Ioc (4 * μ / m) ((2 * N + 2) * μ / m), f u =
      ∑ B ∈ Finset.Icc 2 N, ∫⁻ u in Ioc (2 * B * μ / m) ((2 * B + 2) * μ / m), f u := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 4 * μ / m ≤ (2 * (N : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith
    have h2 : (2 * (N : ℝ) + 2) * μ / m ≤ (2 * ((N + 1 : ℕ) : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm.le
      push_cast
      nlinarith
    have h3 : 2 * ((N + 1 : ℕ) : ℝ) * μ / m = (2 * (N : ℝ) + 2) * μ / m := by
      push_cast
      ring
    rw [h3, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc h1 h2]

theorem interval_decomposition {B₁ : ℕ} {m μ : ℝ} (hm : m = 4 * ((B₁ : ℝ) + 1)) (hμ : 0 < μ) {j : ℕ}
    (hj : 1 ≤ j) :
    antitone_on_interval m (j * μ) μ = ∑ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), cone_energy_form m (j * μ) u := by
  have hm0 : 0 < m := by rw [hm]; positivity
  have half_r_s_eq : (2 * (B₁ : ℝ) + 2) * μ / m = μ / 2 := by
    rw [hm]
    field_simp
    ring
  have hcell : ∀ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), cone_energy_form m (j * μ) u =
        ∫⁻ u in Ioc (2 * B * μ / m) ((2 * B + 2) * μ / m), cone_energy_form m (j * μ) u :=
    fun B _ => setLIntegral_congr Ioo_ae_eq_Ioc
  rw [Finset.sum_congr rfl hcell, antitone_on_interval, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hz : ∀ a, a ≤ 4 * μ / m →
      ∫⁻ u in Ioc 0 a, cone_energy_form m (j * μ) u = 0 := by
    intro a ha
    rw [setLIntegral_congr_fun measurableSet_Ioc
      (fun u hu => vanishes_large_v hm0 hμ hj hu.1 (hu.2.trans ha))]
    simp
  rcases Nat.eq_zero_or_pos B₁ with h0 | hpos
  · subst h0
    have : μ / 2 ≤ 4 * μ / m := by
      rw [hm]
      norm_num
      linarith
    rw [hz _ this]
    simp
  · have h1 : (0 : ℝ) ≤ 4 * μ / m := by positivity
    have h2 : 4 * μ / m ≤ (2 * (B₁ : ℝ) + 2) * μ / m := by
      apply div_le_div_of_nonneg_right _ hm0.le
      have : (1 : ℝ) ≤ B₁ := by exact_mod_cast hpos
      nlinarith
    rw [← half_r_s_eq, ← Ioc_union_Ioc_eq_Ioc h1 h2,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hz _ le_rfl, zero_add,
      lintegral_interval_decomposition _ hm0 hμ                   hpos]

theorem integral_inverse_log {m μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) :
    ∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), u⁻¹ = Real.log (1 + 1 / B) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ha : 0 < 2 * B * μ / m := by positivity
  have hab : 2 * B * μ / m ≤ (2 * B + 2) * μ / m := by gcongr; linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (by positivity)]
  congr 1
  field_simp

end additive_combinatorics_sieve.CoefficientData
