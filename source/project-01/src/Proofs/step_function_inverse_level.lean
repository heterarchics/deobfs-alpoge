module

public import Proofs.lattice_val_measure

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
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem nonneg_s (p : step_function_properties_step_function_integral E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem E_nonneg (p : step_function_properties_step_function_integral E e) : 0 ≤ E := (p.nonneg_s 0).trans (p.le 0)

theorem inverse_level_set_galois (p : step_function_properties_step_function_integral E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ inverse_level_set_sup e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, of_target⟩ := p.left (inverse_level_set_sup e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (inverse_level_set_sup e h) hε)
  exact (le_of_le_of_eq hs (of_target s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem inverse_antitone_on (p : step_function_properties_step_function_integral E e) : AntitoneOn (inverse_level_set_sup e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.inverse_level_set_galois h₁ _).2 (le.trans ((p.inverse_level_set_galois h₂ _).1 le_rfl))

theorem inverse_aemeasurable (p : step_function_properties_step_function_integral E e) : AEMeasurable (inverse_level_set_sup e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.inverse_antitone_on

theorem uniform_bound_exists_multivariable_power_series_bounds (p : step_function_properties_step_function_integral E e) : ∃ C, ∀ h ∈ Ioc 0 E, |inverse_level_set_sup e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.inverse_level_set_galois hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.inverse_level_set_galois hh b).1 le).trans_eq (hb b le_rfl))

theorem product_integrable_on (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    IntegrableOn (fun h => inverse_level_set_sup e h * inverse_level_set_sup e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.uniform_bound_exists_multivariable_power_series_bounds
  obtain ⟨C', hC'⟩ := p'.uniform_bound_exists_multivariable_power_series_bounds
  refine (integrable_const (C * C')).mono' (p.inverse_aemeasurable.mul p'.inverse_aemeasurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem product_interval_integrable (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    IntervalIntegrable (fun h => inverse_level_set_sup e h * inverse_level_set_sup e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.E_nonneg).2 (p.product_integrable_on p')

def ad_equiv_t_scalar_action (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (inverse_level_set_sup e h, inverse_level_set_sup e' h)

instance : IsFiniteMeasure (ad_equiv_t_scalar_action E e e') := by unfold ad_equiv_t_scalar_action; infer_instance

theorem pushforward_quadrant_measure (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') (s t : ℝ) :
    (ad_equiv_t_scalar_action E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have product_upper_set : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (inverse_level_set_sup e h, inverse_level_set_sup e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.inverse_level_set_galois hh s).1 h₁, (p'.inverse_level_set_galois hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.inverse_level_set_galois hh s).2 h₁, (p'.inverse_level_set_galois hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, ad_equiv_t_scalar_action, Measure.map_apply_of_aemeasurable (p.inverse_aemeasurable.prodMk p'.inverse_aemeasurable) product_upper_set,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.nonneg_s s) (p'.nonneg_s t))]

theorem rep_integrability_equivalence (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (ad_equiv_t_scalar_action E e e') :=
  (integrable_map_measure (by fun_prop) (p.inverse_aemeasurable.prodMk p'.inverse_aemeasurable)).2 (p.product_integrable_on p')

theorem integral_product_formula (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    ∫ z, z.1 * z.2 ∂ad_equiv_t_scalar_action E e e' = ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h := by
  rw [ad_equiv_t_scalar_action, integral_map (p.inverse_aemeasurable.prodMk p'.inverse_aemeasurable) (by fun_prop),
    intervalIntegral.integral_of_le p.E_nonneg]

theorem inner_product_additive_min_decomposition (perm_cond_apply : step_function_properties_step_function_integral E e) (pe' : step_function_properties_step_function_integral E e') (pf : step_function_properties_step_function_integral F f) (pf' : step_function_properties_step_function_integral F f')
    (poly_grade : step_function_properties_step_function_integral G g) (h_fin_equiv : step_function_properties_step_function_integral G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, inverse_level_set_sup g h * inverse_level_set_sup g' h =
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h) + ∫ h in (0 : ℝ)..F, inverse_level_set_sup f h * inverse_level_set_sup f' h := by
  have sum : ad_equiv_t_scalar_action G g g' = ad_equiv_t_scalar_action E e e' + ad_equiv_t_scalar_action F f f' := step_function_structure_entropy_decomposition_determinant.measure_eq_of_quadrant_eq fun s t => by
    rw [measureReal_add_apply, poly_grade.pushforward_quadrant_measure h_fin_equiv, perm_cond_apply.pushforward_quadrant_measure pe', pf.pushforward_quadrant_measure pf', h]
  rw [← poly_grade.integral_product_formula h_fin_equiv, ← perm_cond_apply.integral_product_formula pe', ← pf.integral_product_formula pf', sum,
    integral_add_measure (perm_cond_apply.rep_integrability_equivalence pe') (pf.rep_integrability_equivalence pf')]

theorem inner_product_additive_sum_decomposition (perm_cond_apply : step_function_properties_step_function_integral E e) (pf : step_function_properties_step_function_integral F f) (poly_grade : step_function_properties_step_function_integral G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, inverse_level_set_sup g h * inverse_level_set_sup g h =
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h) + ∫ h in (0 : ℝ)..F, inverse_level_set_sup f h * inverse_level_set_sup f h := by
  refine inner_product_additive_min_decomposition perm_cond_apply perm_cond_apply pf pf poly_grade poly_grade fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (poly_grade.anti st), min_eq_right (perm_cond_apply.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (poly_grade.anti st), min_eq_left (perm_cond_apply.anti st), min_eq_left (pf.anti st), h]

theorem zero_inner_product_self_implies_step_function (p : step_function_properties_step_function_integral E e) (h : ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.E_nonneg, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.product_integrable_on p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, inverse_level_set_sup e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.nonneg_s t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.inverse_level_set_galois ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, of_target⟩ := p.left t
    rw [← of_target (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.nonneg_s _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.inverse_level_set_galois ⟨(p.nonneg_s _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_difference_squared (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * inverse_level_set_sup e h - inverse_level_set_sup e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h) +
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e' h * inverse_level_set_sup e' h) - 2 * c * ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h := by
  have i₁ := (p.product_interval_integrable p).const_mul (c ^ 2)
  have i₂ := p'.product_interval_integrable p'
  have i₃ := (p.product_interval_integrable p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem inner_product_cauchy_schwarz (p : step_function_properties_step_function_integral E e) (p' : step_function_properties_step_function_integral E e') :
    (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h) * ∫ h in (0 : ℝ)..E, inverse_level_set_sup e' h * inverse_level_set_sup e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, inverse_level_set_sup e h * inverse_level_set_sup e' h) (c := ∫ h in (0 : ℝ)..E, inverse_level_set_sup e' h * inverse_level_set_sup e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * inverse_level_set_sup e h - inverse_level_set_sup e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.E_nonneg fun _ _ => sq_nonneg _
      rw [p.integral_difference_squared p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end step_function_properties_step_function_integral
end entropy_decomposition_determinant.step_function_integral
