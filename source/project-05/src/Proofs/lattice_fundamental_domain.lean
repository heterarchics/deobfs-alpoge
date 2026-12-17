module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_4

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def lattice_equiv_real_map : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma lattice_equiv_real_map_apply (w : ℂ) :
    lattice_equiv_real_map L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [lattice_equiv_real_map, Complex.real_smul]

private lemma lattice_equiv_real_map_injective : Function.Injective (lattice_equiv_real_map L) := by
  intro a b h
  rw [lattice_equiv_real_map_apply, lattice_equiv_real_map_apply] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma lattice_equiv_real_map_surjective : Function.Surjective (lattice_equiv_real_map L) :=
  (LinearMap.injective_iff_surjective (f := (lattice_equiv_real_map L : ℂ →ₗ[ℝ] ℂ))).1 (lattice_equiv_real_map_injective L)

private lemma lattice_equiv_real_map_determinant :
    (lattice_equiv_real_map L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lattice_equiv_real_map_apply]

private lemma lattice_map_real_parts_unique {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = lattice_equiv_real_map L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := lattice_equiv_real_map_injective L (by rw [← h, lattice_equiv_real_map_apply]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def open_fundamental_domain : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def closed_fundamental_domain : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma open_fundamental_domain_is_open : IsOpen open_fundamental_domain :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma open_fundamental_domain_volume : volume.real open_fundamental_domain = 1 / 2 := by
  have : open_fundamental_domain = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [open_fundamental_domain, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma fundamental_domain_boundary_measure_zero_valuation_height_bounds_5_2 : volume (closed_fundamental_domain \ open_fundamental_domain) = 0 := by
  have hsub : closed_fundamental_domain \ open_fundamental_domain ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [open_fundamental_domain, mem_ofPred_eq, not_and_or, not_lt] at h5
    simp only [measurableEquivRealProd, mem_preimage, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    rcases h5 with h | h | h | h
    · exact Or.inl (Or.inl (show w.re = 0 by linarith))
    · exact Or.inl (Or.inr (show w.re = 1 by linarith))
    · exact Or.inr (Or.inl (show w.im = 0 by linarith))
    · exact Or.inr (Or.inr (show w.im = 1 / 2 by linarith))
  refine measure_mono_null hsub ?_
  rw [volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_mul]
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1 / 2} : Set ℝ)).measure_zero, mul_zero]

private noncomputable def weierstrass_p_shifted (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (lattice_equiv_real_map L w) - W.b₂ / 12

private lemma weierstrass_p_shifted_satisfies_weierstrass_equation {W : WeierstrassCurve ℂ} (hL : period_pair_matches_invariants W L) {w : ℂ}
    (hw : lattice_equiv_real_map L w ∉ L.lattice) :
    weierstrass_cubic_polynomial W (weierstrass_p_shifted L W w) = L.derivWeierstrassP (lattice_equiv_real_map L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, weierstrass_p_shifted, weierstrass_cubic_polynomial, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma weierstrass_p_shifted_has_fderivative (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : lattice_equiv_real_map L w ∉ L.lattice) :
    HasFDerivAt (weierstrass_p_shifted L W)
      ((L.derivWeierstrassP (lattice_equiv_real_map L w) • ContinuousLinearMap.id ℝ ℂ).comp (lattice_equiv_real_map L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (lattice_equiv_real_map L w)) (lattice_equiv_real_map L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (lattice_equiv_real_map L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma det_scaled_composition_eq_norm_sq (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (lattice_equiv_real_map L)).det| =
      ‖p‖ ^ 2 * |(lattice_equiv_real_map L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (lattice_equiv_real_map L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma w_not_in_lattice {w : ℂ} (hw : w ∈ open_fundamental_domain) : lattice_equiv_real_map L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := lattice_map_real_parts_unique L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma inj_on_fundamental_domain (hF : weierstrass_p_surjectivity_and_fiber_structure) (W : WeierstrassCurve ℂ) :
    InjOn (weierstrass_p_shifted L W) open_fundamental_domain := by
  intro a ha b hb hab
  have he : L.weierstrassP (lattice_equiv_real_map L a) = L.weierstrassP (lattice_equiv_real_map L b) := by
    simpa [weierstrass_p_shifted] using hab
  have ha' := w_not_in_lattice L ha
  have hb' := w_not_in_lattice L hb
  obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication, ha4⟩ := ha
  obtain ⟨hb1, hb2, h_growth_bound_17, h_vanishing_lift⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := lattice_map_real_parts_unique L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have quadratic_form_real_part_nonnegativity : n = 0 := by omega
    subst hm0 quadratic_form_real_part_nonnegativity
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := lattice_map_real_parts_unique L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma complement_image_subset (hF : weierstrass_p_surjectivity_and_fiber_structure) (W : WeierstrassCurve ℂ) :
    (weierstrass_p_shifted L W '' open_fundamental_domain)ᶜ ⊆
      weierstrass_p_shifted L W '' {w | w ∈ closed_fundamental_domain \ open_fundamental_domain ∧ lattice_equiv_real_map L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := lattice_equiv_real_map_surjective L z
  have key : ∀ v : ℂ, v ∈ closed_fundamental_domain → lattice_equiv_real_map L v ∉ L.lattice →
      L.weierstrassP (lattice_equiv_real_map L v) = L.weierstrassP (lattice_equiv_real_map L w) →
      x ∈ weierstrass_p_shifted L W '' {w | w ∈ closed_fundamental_domain \ open_fundamental_domain ∧ lattice_equiv_real_map L w ∉ L.lattice} := by
    intro v boolean_component_weight v_eval_ratio_eq hvp
    have hxv : weierstrass_p_shifted L W v = x := by rw [weierstrass_p_shifted, hvp, hzx]; ring
    exact ⟨v, ⟨⟨boolean_component_weight, fun eval_eq_value => hx ⟨v, eval_eq_value, hxv⟩⟩, v_eval_ratio_eq⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := lattice_equiv_real_map L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (lattice_equiv_real_map L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have imaginary_part_inequality := Int.fract_lt_one w.re
  have corollary_Q := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have boolean_component_weight : lattice_equiv_real_map L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, lattice_equiv_real_map_apply, lattice_equiv_real_map_apply, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, imaginary_part_inequality.le, corollary_Q, hb⟩ ?_ ?_ <;> rw [boolean_component_weight]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have boolean_component_weight : lattice_equiv_real_map L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, lattice_equiv_real_map_apply, lattice_equiv_real_map_apply, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [boolean_component_weight]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma zero_set_finite_valuation_height_bounds_5 (W : WeierstrassCurve ℂ) :
    {x | weierstrass_cubic_polynomial W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, weierstrass_cubic_polynomial]

private lemma critical_points_finite (hF : weierstrass_p_surjectivity_and_fiber_structure) {W : WeierstrassCurve ℂ}
    (hL : period_pair_matches_invariants W L) :
    {w | w ∈ open_fundamental_domain ∧ L.derivWeierstrassP (lattice_equiv_real_map L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((zero_set_finite_valuation_height_bounds_5 W).subset ?_)
    ((inj_on_fundamental_domain L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨h_partial_choice, hw0⟩, rfl⟩
  simp [weierstrass_p_shifted_satisfies_weierstrass_equation L hL (w_not_in_lattice L h_partial_choice), hw0]

theorem surjectivity_implies_height_equals_lattice_min_valuation_height_bounds_5_2 : surjectivity_implies_height_equals_lattice_min_valuation_height_bounds_5_3 := by
  intro hF W L hL
  have h_ideal_membership_3 : volume (weierstrass_p_shifted L W '' open_fundamental_domain)ᶜ = 0 :=
    measure_mono_null (complement_image_subset L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (weierstrass_p_shifted_has_fderivative L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) fundamental_domain_boundary_measure_zero_valuation_height_bounds_5_2))
  have h1 : ∫ x, ‖weierstrass_cubic_polynomial W x‖⁻¹ = ∫ x in weierstrass_p_shifted L W '' open_fundamental_domain, ‖weierstrass_cubic_polynomial W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 h_ideal_membership_3).symm
  rw [complex_archimedean_height_factor, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    open_fundamental_domain_is_open.measurableSet
    (fun w hw => (weierstrass_p_shifted_has_fderivative L W (w_not_in_lattice L hw)).hasFDerivWithinAt)
    (inj_on_fundamental_domain L hF W)]
  have morphism_evaluation_at_points := (critical_points_finite L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(lattice_equiv_real_map L).det|) open_fundamental_domain_is_open.measurableSet ?_]
  · rw [setIntegral_const, open_fundamental_domain_volume, period_lattice_covolume, lattice_equiv_real_map_determinant, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 morphism_evaluation_at_points] with w hw h_partial_choice
    have hp : L.derivWeierstrassP (lattice_equiv_real_map L w) ≠ 0 := fun h => hw ⟨h_partial_choice, h⟩
    rw [det_scaled_composition_eq_norm_sq, weierstrass_p_shifted_satisfies_weierstrass_equation L hL (w_not_in_lattice L h_partial_choice), smul_eq_mul, norm_pow]
    field_simp

end valuation_height_bounds_4
