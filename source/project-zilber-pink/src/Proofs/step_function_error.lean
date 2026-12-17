module
public import Proofs.lattice_valuation_measure

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.step_function_integral

structure step_function_properties_step_function_integral (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def inverse_level_set_sup (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem inverse_level_set_eq_when_monotone {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : inverse_level_set_sup e h = a := by
  rw [inverse_level_set_sup, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace step_function_properties_step_function_integral
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : step_function_properties_step_function_integral E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem s_nonneg (p : step_function_properties_step_function_integral E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem sup_nonneg (p : step_function_properties_step_function_integral E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.s_nonneg a).trans_eq (ha a le_rfl)

theorem inverse_galoisian_error (p : step_function_properties_step_function_integral E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ inverse_level_set_sup e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (inverse_level_set_sup e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (inverse_level_set_sup e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (inverse_level_set_sup e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem inverse_error_antitone (p : step_function_properties_step_function_integral E e) : AntitoneOn (inverse_level_set_sup e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.inverse_galoisian_error hh _).2 (le.trans ((p.inverse_galoisian_error hh' _).1 le_rfl))

theorem inverse_aemeasurable (p : step_function_properties_step_function_integral E e) : AEMeasurable (inverse_level_set_sup e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.inverse_error_antitone

theorem inverse_error_bounded (p : step_function_properties_step_function_integral E e) : ∃ C, ∀ h ∈ Ioc 0 E, |inverse_level_set_sup e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.inverse_galoisian_error hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : inverse_level_set_sup e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.inverse_galoisian_error hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem integrable_on_product_of_indicators (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    IntegrableOn (fun h => inverse_level_set_sup e h * inverse_level_set_sup e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.inverse_error_bounded p'.inverse_error_bounded
  refine Integrable.of_bound (p.inverse_aemeasurable.mul p'.inverse_aemeasurable).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem product_interval_integrable (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    IntervalIntegrable (fun h => inverse_level_set_sup e h * inverse_level_set_sup e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.sup_nonneg).2 (p.integrable_on_product_of_indicators p')

def measure_m_equals_opaque_constant (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (inverse_level_set_sup e h, inverse_level_set_sup e' h)

instance : IsFiniteMeasure (measure_m_equals_opaque_constant E e e') := by unfold measure_m_equals_opaque_constant; infer_instance
private theorem aemeasurable_pair_of_indicators (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    AEMeasurable (fun h => (inverse_level_set_sup e h, inverse_level_set_sup e' h)) (volume.restrict (Ioc 0 E)) :=
  p.inverse_aemeasurable.prodMk p'.inverse_aemeasurable

theorem measure_of_quadrant_set (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') (s t : ℝ) :
    (measure_m_equals_opaque_constant E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have h_set_eq_singleton : (fun h => (inverse_level_set_sup e h, inverse_level_set_sup e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.inverse_galoisian_error ⟨h0, hE⟩ s).1 hs, (p'.inverse_galoisian_error ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.inverse_galoisian_error ⟨h0, hE⟩ s).2 hs, (p'.inverse_galoisian_error ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [measure_m_equals_opaque_constant, measureReal_def, Measure.map_apply_of_aemeasurable (aemeasurable_pair_of_indicators p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, h_set_eq_singleton,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.s_nonneg s) (p'.s_nonneg t))]

theorem integrable_iff_comp_integrable (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (measure_m_equals_opaque_constant E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (aemeasurable_pair_of_indicators p p')).2 (p.integrable_on_product_of_indicators p')

theorem integral_mul_equals_interval_integral_product (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    ∫ z, z.1 * z.2 ∂measure_m_equals_opaque_constant E e e' = ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h := by
  rw [measure_m_equals_opaque_constant, integral_map (aemeasurable_pair_of_indicators p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.sup_nonneg]

theorem integral_additive_under_min_decomposition (perm_cond_apply : step_function_properties_step_function_integral E e) (pe' : step_function_properties_step_function_integral E e') (pf : step_function_properties_step_function_integral F f) (pf' : step_function_properties_step_function_integral F f')
    (growth_subalgebra : step_function_properties_step_function_integral G g) (h_fin_equiv : step_function_properties_step_function_integral G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, inverse_level_set_sup g h * inverse_level_set_sup g' h =
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h) + ∫ h in (0 : ℝ)..F, inverse_level_set_sup f h * inverse_level_set_sup f' h := by
  have hl : measure_m_equals_opaque_constant G g g' = measure_m_equals_opaque_constant E e e' + measure_m_equals_opaque_constant F f f' := step_function_structure_entropy_decomposition_determinant.Ici_determines_measure fun s t => by
    rw [measureReal_add_apply, growth_subalgebra.measure_of_quadrant_set h_fin_equiv, perm_cond_apply.measure_of_quadrant_set pe', pf.measure_of_quadrant_set pf', h]
  rw [← growth_subalgebra.integral_mul_equals_interval_integral_product h_fin_equiv, ← perm_cond_apply.integral_mul_equals_interval_integral_product pe', ← pf.integral_mul_equals_interval_integral_product pf', hl,
    integral_add_measure (perm_cond_apply.integrable_iff_comp_integrable pe') (pf.integrable_iff_comp_integrable pf')]

theorem integral_additive_under_pointwise_sum (perm_cond_apply : step_function_properties_step_function_integral E e) (pf : step_function_properties_step_function_integral F f) (growth_subalgebra : step_function_properties_step_function_integral G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, inverse_level_set_sup g h * inverse_level_set_sup g h =
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h) + ∫ h in (0 : ℝ)..F, inverse_level_set_sup f h * inverse_level_set_sup f h :=
  integral_additive_under_min_decomposition perm_cond_apply perm_cond_apply pf pf growth_subalgebra growth_subalgebra fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (growth_subalgebra.anti st), min_eq_right (perm_cond_apply.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (growth_subalgebra.anti st), min_eq_left (perm_cond_apply.anti st), min_eq_left (pf.anti st), h]

theorem zero_integral_implies_trivial_function (p : step_function_properties_step_function_integral E e) (h : ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.sup_nonneg,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.integrable_on_product_of_indicators p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, inverse_level_set_sup e x = 0 := fun c d hc hcd hd => by
    by_contra! kernel_nonzero
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, kernel_nonzero x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra kernel_nonzero
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.s_nonneg t).lt_of_ne' kernel_nonzero) (p.le t)
    linarith [(p.inverse_galoisian_error ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra kernel_nonzero
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.s_nonneg t) ((p.le t).lt_of_ne kernel_nonzero) le_rfl
    linarith [not_le.1 ((p.inverse_galoisian_error ⟨(p.s_nonneg t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem sq_diff_integral_expansion_probabilistic_independence_bounds_3 (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * inverse_level_set_sup e h - inverse_level_set_sup e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h) +
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e' h * inverse_level_set_sup e' h) - 2 * c * ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h := by
  have hq : (fun h => (c * inverse_level_set_sup e h - inverse_level_set_sup e' h) ^ 2) = fun h =>
      c ^ 2 * (inverse_level_set_sup e h * inverse_level_set_sup e h) + inverse_level_set_sup e' h * inverse_level_set_sup e' h - 2 * c * (inverse_level_set_sup e h * inverse_level_set_sup e' h) := by
    funext h
    ring
  have i_two_ge_one := (p.product_interval_integrable p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (i_two_ge_one.add (p'.product_interval_integrable p'))
    ((p.product_interval_integrable p').const_mul _), intervalIntegral.integral_add i_two_ge_one (p'.product_interval_integrable p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem cauchy_schwarz_inequality_step_function_measure (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h) * ∫ h in (0 : ℝ)..E, inverse_level_set_sup e' h * inverse_level_set_sup e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h) (c := ∫ h in (0 : ℝ)..E, inverse_level_set_sup e' h * inverse_level_set_sup e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.sup_nonneg
        fun h _ => sq_nonneg (c * inverse_level_set_sup e h - inverse_level_set_sup e' h)
      rw [p.sq_diff_integral_expansion_probabilistic_independence_bounds_3 p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end step_function_properties_step_function_integral
end entropy_decomposition_determinant.step_function_integral
