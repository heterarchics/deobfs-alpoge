import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation)

private theorem norm_bounded_by_seminorm {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] (q : E → ℝ)
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ v (c : ℂ), q (c • v) = ‖c‖ * q v) (bound_add_diophantine_approximation_bounds_7 : ∀ v w, q (v + w) ≤ q v + q w)
    (h_ih_result_5 : ∀ v, q v = 0 → v = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v i, ‖(Module.finBasis ℂ E).equivFun v i‖ ≤ K * q v := by
  have coeff_zero_ne_zero_2 : q 0 = 0 := by simpa using aeval_scaling_homogeneous_norm_and_integral_dependence 0 0
  have zero_character_bounded_denominator : ∀ v, 0 ≤ q v := by
    intro v
    have h2 := aeval_scaling_homogeneous_norm_and_integral_dependence v (-1)
    have h3 := bound_add_diophantine_approximation_bounds_7 v ((-1 : ℂ) • v)
    simp only [neg_smul, one_smul, add_neg_cancel, norm_neg, norm_one, one_mul] at h2 h3
    linarith
  let _ : Norm E := ⟨q⟩
  have core : NormedSpace.Core ℂ E :=
    { norm_nonneg := zero_character_bounded_denominator
      norm_smul := fun c v => aeval_scaling_homogeneous_norm_and_integral_dependence v c
      norm_triangle := bound_add_diophantine_approximation_bounds_7
      norm_eq_zero_iff := fun v => ⟨h_ih_result_5 v, fun h => by
        subst h
        exact coeff_zero_ne_zero_2⟩ }
  let _ : NormedAddCommGroup E := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℂ E := NormedSpace.ofCore core
  let L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ⟨(Module.finBasis ℂ E).equivFun.toLinearMap, LinearMap.continuous_of_finiteDimensional _⟩
  exact ⟨‖L‖, norm_nonneg _, fun v i => (norm_le_pi_norm (L v) i).trans (L.le_opNorm v)⟩

private theorem pointwise_bound_by_seminorm {X : Type} (V : Submodule ℂ (X → ℂ)) [Module.Finite ℂ V]
    (q : (X → ℂ) → ℝ) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ f ∈ V, ∀ c : ℂ, q (c • f) = ‖c‖ * q f)
    (bound_add_diophantine_approximation_bounds_7 : ∀ f ∈ V, ∀ g ∈ V, q (f + g) ≤ q f + q g) (h_ih_result_5 : ∀ f ∈ V, q f = 0 → f = 0) :
    ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ V) ∧ ∀ f ∈ V, ∀ x, ‖f x‖ ^ 2 ≤ q f ^ 2 * le_sq_bound W x := by
  let b := Module.finBasis ℂ V
  obtain ⟨K, hK, hc0⟩ := norm_bounded_by_seminorm (fun v : V => q v) (fun v c => aeval_scaling_homogeneous_norm_and_integral_dependence v v.2 c)
    (fun v w => bound_add_diophantine_approximation_bounds_7 v v.2 w w.2) (fun v fatou_component => Subtype.ext (h_ih_result_5 v v.2 fatou_component))
  refine ⟨Module.finrank ℂ V, fun i => ((Real.sqrt (Module.finrank ℂ V) * K : ℝ) : ℂ) • (b i : X → ℂ),
    fun i => V.smul_mem _ (b i).2, ?_⟩
  intro f hf x
  set v : V := ⟨f, hf⟩
  have hc : ∀ i, ‖b.equivFun v i‖ ≤ K * q f := fun i => hc0 v i
  have hfx : f x = ∑ i, b.equivFun v i * (b i : X → ℂ) x := by
    have := congrArg (fun w : V => (w : X → ℂ) x) (b.sum_equivFun v)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h1 : ‖f x‖ ≤ K * q f * ∑ i, ‖(b i : X → ℂ) x‖ := by
    rw [hfx, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  have h2 : (∑ i, ‖(b i : X → ℂ) x‖) ^ 2 ≤ Module.finrank ℂ V * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖(b i : X → ℂ) x‖)
  have h3 : bounded_height_framework.height_bound_conjectures_2.le_sq_bound (fun i => ((Real.sqrt (Module.finrank ℂ V) * K : ℝ) : ℂ) • (b i : X → ℂ)) x =
      Module.finrank ℂ V * K ^ 2 * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2 := by
    unfold bounded_height_framework.height_bound_conjectures_2.le_sq_bound squared_norm_sum_main_multivariable_approximation
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum]
  rw [h3]
  calc ‖f x‖ ^ 2 ≤ (K * q f * ∑ i, ‖(b i : X → ℂ) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (K * q f) ^ 2 * (∑ i, ‖(b i : X → ℂ) x‖) ^ 2 := by ring
    _ ≤ (K * q f) ^ 2 * (Module.finrank ℂ V * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = q f ^ 2 * (Module.finrank ℂ V * K ^ 2 * ∑ i, ‖(b i : X → ℂ) x‖ ^ 2) := by ring

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def weighted_l2_seminorm (U : structure_with_polynomial_data X n) (φ : X → ℝ) (f : X → ℂ) : ℝ :=
  Real.sqrt (U.top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal

omit [TopologicalSpace X] in
private theorem integral_mul_const_2 (U : structure_with_polynomial_data X n) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : X → ℝ≥0∞) :
    U.top_val (fun x => a * g x) = a * U.top_val g := by
  unfold structure_with_polynomial_data.top_val
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

omit [TopologicalSpace X] in
private theorem e_norm_sq_exp_weight_eq_ofReal (f : X → ℂ) (φ : X → ℝ) (z : X) :
    ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z)) = ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-φ z)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem ofReal_mul_exp_half_pow_two (a t : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (a * Real.exp (-t / 2)) ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2 * Real.exp (-t)) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

private theorem weighted_seminorm_is_seminorm (hL : entropy_admissibility) (U : structure_with_polynomial_data X n) (φ : X → ℝ) (hU : U.valid_branch_chart) (hφ : U.HasGoodLimit φ) :
    (∀ f ∈ U.adjoin_element_reduction_mod_p φ, ∀ c : ℂ, weighted_l2_seminorm U φ (c • f) = ‖c‖ * weighted_l2_seminorm U φ f) ∧
    (∀ f ∈ U.adjoin_element_reduction_mod_p φ, ∀ g ∈ U.adjoin_element_reduction_mod_p φ, weighted_l2_seminorm U φ (f + g) ≤ weighted_l2_seminorm U φ f + weighted_l2_seminorm U φ g) ∧
    ∀ f ∈ U.adjoin_element_reduction_mod_p φ, weighted_l2_seminorm U φ f = 0 → f = 0 := by
  have hφc : ContinuousOn φ U.Ω := ((hL.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.2.2 φ hφ).1
  have hcont : ∀ f, U.holomorphic_on_chart f → ContinuousOn f U.Ω := (hL.lintegral_tsum_ite_eq_change_of_vars n X U hU).2.2.2.2.2.1
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, hpos, hμ⟩ := (hL.mass n X U hU).1.2.2.2
  have key : ∀ h : X → ℂ, ContinuousOn h U.Ω →
      Continuous (fun x : U.Ω => ‖h x‖ ^ 2 * Real.exp (-φ x)) ∧
      U.top_val (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) =
        ∫⁻ x : U.Ω, ENNReal.ofReal (‖h x‖ ^ 2 * Real.exp (-φ x)) ∂μ := by
    intro h hh
    have hc : Continuous (fun x : U.Ω => ‖h x‖ ^ 2 * Real.exp (-φ x)) :=
      ((continuous_norm.comp hh.domRestrict).pow 2).mul (Real.continuous_exp.comp hφc.domRestrict.neg)
    refine ⟨hc, ?_⟩
    simp_rw [e_norm_sq_exp_weight_eq_ofReal]
    exact (hμ (fun z => ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-φ z)))
      (ENNReal.continuous_ofReal.comp hc).measurable).2
  refine ⟨fun f _ c => ?_, fun f hf g hg => ?_, fun f hf h0 => ?_⟩
  · unfold weighted_l2_seminorm
    have : (fun z => ‖(c • f) z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) =
        fun z => ‖c‖ₑ ^ 2 * (‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) := by
      funext z
      rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [this, integral_mul_const_2 U _ (by simp), ENNReal.toReal_mul, Real.sqrt_mul (by positivity),
      ENNReal.toReal_pow, toReal_enorm, Real.sqrt_sq (norm_nonneg _)]
  · obtain ⟨hfH, -, hfm⟩ := hf
    obtain ⟨g_le_poly_bound, -, hgm⟩ := hg
    have cf := hcont f hfH
    have cg := hcont g g_le_poly_bound
    let F : (X → ℂ) → U.Ω → ℝ≥0∞ := fun h x => ENNReal.ofReal (‖h x‖ * Real.exp (-φ x / 2))
    have hF : ∀ h : X → ℂ, ContinuousOn h U.Ω → Measurable (F h) := fun h hh =>
      (ENNReal.continuous_ofReal.comp ((continuous_norm.comp hh.domRestrict).mul
        (Real.continuous_exp.comp (hφc.domRestrict.neg.div_const 2)))).measurable
    have hnorm : ∀ h : X → ℂ, ContinuousOn h U.Ω →
        weighted_l2_seminorm U φ h = ((∫⁻ x, F h x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)).toReal ∧
        U.top_val (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) = ∫⁻ x, F h x ^ (2 : ℝ) ∂μ := by
      intro h hh
      have e : U.top_val (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) =
          ∫⁻ x, F h x ^ (2 : ℝ) ∂μ := by
        rw [(key h hh).2]
        simp_rw [F, ofReal_mul_exp_half_pow_two _ _ (norm_nonneg _)]
      refine ⟨?_, e⟩
      unfold weighted_l2_seminorm
      rw [e, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
    rw [(hnorm _ (cf.add cg)).1, (hnorm f cf).1, (hnorm g cg).1]
    have hfin : ∀ h : X → ℂ, ContinuousOn h U.Ω →
        U.top_val (fun z => ‖h z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) < ⊤ →
        (∫⁻ x, F h x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≠ ⊤ := fun h hh hm =>
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((hnorm h hh).2 ▸ hm.ne)
    have hA := hfin f cf hfm
    have hB := hfin g cg hgm
    have hle : (∫⁻ x, F (f + g) x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
        (∫⁻ x, F f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x, F g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num))
        (ENNReal.lintegral_Lp_add_le (hF f cf).aemeasurable (hF g cg).aemeasurable one_le_two)
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simp only [F, Pi.add_apply]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    rw [← ENNReal.toReal_add hA hB]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hB⟩) hle
  · obtain ⟨hfH, rational_in_zmultiples_implies_zero, hfm⟩ := hf
    have cf := hcont f hfH
    have hm : U.top_val (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))) = 0 := by
      unfold weighted_l2_seminorm at h0
      rw [Real.sqrt_eq_zero'] at h0
      rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg) with h | h
      · exact h
      · exact absurd h hfm.ne
    have hc : Continuous (fun x : U.Ω => ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))) :=
      ENNReal.continuous_ofReal.comp (key f cf).1
    rw [(key f cf).2, lintegral_eq_zero_iff hc.measurable] at hm
    have hz := (Continuous.ae_eq_iff_eq μ hc continuous_zero).1 hm
    funext x
    by_cases hx : x ∈ U.Ω
    · have h1 := congrFun hz ⟨x, hx⟩
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
      have hpos := Real.exp_pos (-φ x)
      have h2 : ‖f x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖f x‖]
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _)))
    · exact rational_in_zmultiples_implies_zero x hx

private def matrix_max_abs_entry (U : structure_with_polynomial_data X n) (φ : X → ℝ) (f : X → ℂ) : ℝ :=
  (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))).toReal

private theorem weighted_sup_norm_properties (U : structure_with_polynomial_data X n) (φ : X → ℝ) :
    (∀ f ∈ U.cauchy_bounded_distance φ, ∀ c : ℂ, matrix_max_abs_entry U φ (c • f) = ‖c‖ * matrix_max_abs_entry U φ f) ∧
    (∀ f ∈ U.cauchy_bounded_distance φ, ∀ g ∈ U.cauchy_bounded_distance φ, matrix_max_abs_entry U φ (f + g) ≤ matrix_max_abs_entry U φ f + matrix_max_abs_entry U φ g) ∧
    (∀ f ∈ U.cauchy_bounded_distance φ, matrix_max_abs_entry U φ f = 0 → f = 0) ∧
    ∀ (f : X → ℂ) (C : ℝ), 0 ≤ C → (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → matrix_max_abs_entry U φ f ^ 2 ≤ C := by
  have hbound : ∀ (f : X → ℂ) (C : ℝ), 0 ≤ C → (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) →
      (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) ≤ ENNReal.ofReal (Real.sqrt C) := by
    intro f C hC hf
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have he : Real.exp (-φ x / 2) ^ 2 = Real.exp (-φ x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hm : C * Real.exp (φ x) * Real.exp (-φ x) = C := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [mul_pow, he, ← hm]
    exact mul_le_mul_of_nonneg_right (hf x hx) (Real.exp_pos _).le
  have hfin : ∀ f ∈ U.cauchy_bounded_distance φ, (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) ≠ ⊤ := by
    rintro f ⟨-, -, C, hC⟩
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound f (max C 0) (le_max_right _ _) fun x hx => ?_)
    exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨fun f _ c => ?_, fun f hf g hg => ?_, fun f hf h0 => ?_, fun f C hC hf => ?_⟩
  · unfold matrix_max_abs_entry
    simp_rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_assoc, ← ENNReal.mul_iSup]
    rw [ENNReal.toReal_mul, toReal_enorm]
  · unfold matrix_max_abs_entry
    rw [← ENNReal.toReal_add (hfin f hf) (hfin g hg)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin f hf, hfin g hg⟩) (iSup₂_le fun x hx => ?_)
    refine (mul_le_mul_of_nonneg_right (enorm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul]
    exact add_le_add (le_iSup₂ (f := fun x (_ : x ∈ U.Ω) => ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) x hx)
      (le_iSup₂ (f := fun x (_ : x ∈ U.Ω) => ‖g x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) x hx)
  · have h1 : (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
      · exact h
      · exact absurd h (hfin f hf)
    funext x
    by_cases hx : x ∈ U.Ω
    · have h2 := le_of_le_of_eq
        (le_iSup₂ (f := fun x (_ : x ∈ U.Ω) => ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))) x hx) h1
      rcases mul_eq_zero.1 (le_zero_iff.1 h2) with h | h
      · simpa using h
      · exact absurd h (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    · exact hf.2.1 x hx
  · unfold matrix_max_abs_entry
    have hs : (⨆ x ∈ U.Ω, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-φ x / 2))).toReal ≤ Real.sqrt C :=
      ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (hbound f C hC hf)
    calc _ ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hs 2
      _ = C := Real.sq_sqrt hC

theorem wronskian_linear_map_proof : prop_f_wronskian_linear_map_implication := by
  intro hL n X _ U φ hU hφ
  have hw : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn ((hL.weakly_differentiable_of_norm_bounded n X U hU).2.2.2.2.2.2.2.2 φ hφ).1.neg)
  have hadj : ((Submodule.span ℂ (U.adjoin_element_reduction_mod_p φ) : Submodule ℂ (X → ℂ)) : Set (X → ℂ)) = U.adjoin_element_reduction_mod_p φ :=
    (hL.mass n X U hU).2.1 _ hw
  have hbdd : ((Submodule.span ℂ (U.cauchy_bounded_distance φ) : Submodule ℂ (X → ℂ)) : Set (X → ℂ)) = U.cauchy_bounded_distance φ :=
    (hL.mass n X U hU).2.2.1 φ
  have hfin := (hL.chart_growth_finiteness n X U hU).2 φ hφ
  have := hfin.1
  have := hfin.2.1
  have intermediate_field_element_is_algebraic : ∀ f, f ∈ Submodule.span ℂ (U.adjoin_element_reduction_mod_p φ) ↔ f ∈ U.adjoin_element_reduction_mod_p φ := fun f => by
    rw [← SetLike.mem_coe, hadj]
  have h_teichmuller_lift : ∀ f, f ∈ Submodule.span ℂ (U.cauchy_bounded_distance φ) ↔ f ∈ U.cauchy_bounded_distance φ := fun f => by
    rw [← SetLike.mem_coe, hbdd]
  obtain ⟨hm1, exponential_inverse_for_level_two, m_ge_three⟩ := weighted_seminorm_is_seminorm hL U φ hU hφ
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2, h_matroid_closure⟩ := weighted_sup_norm_properties U φ
  refine ⟨?_, ?_⟩
  · obtain ⟨r, W, hW, hle⟩ := pointwise_bound_by_seminorm (Submodule.span ℂ (U.adjoin_element_reduction_mod_p φ)) (weighted_l2_seminorm U φ)
      (fun f hf c => hm1 f ((intermediate_field_element_is_algebraic f).1 hf) c)
      (fun f hf g hg => exponential_inverse_for_level_two f ((intermediate_field_element_is_algebraic f).1 hf) g ((intermediate_field_element_is_algebraic g).1 hg))
      (fun f hf => m_ge_three f ((intermediate_field_element_is_algebraic f).1 hf))
    refine ⟨r, W, fun i => (intermediate_field_element_is_algebraic _).1 (hW i), fun f hf x _ => ?_⟩
    have h := hle f ((intermediate_field_element_is_algebraic f).2 hf) x
    rwa [weighted_l2_seminorm, Real.sq_sqrt ENNReal.toReal_nonneg] at h
  · obtain ⟨r, W, hW, hle⟩ := pointwise_bound_by_seminorm (Submodule.span ℂ (U.cauchy_bounded_distance φ)) (matrix_max_abs_entry U φ)
      (fun f hf c => hs1 f ((h_teichmuller_lift f).1 hf) c)
      (fun f hf g hg => pfaffian_as_determinant_of_submatrix f ((h_teichmuller_lift f).1 hf) g ((h_teichmuller_lift g).1 hg))
      (fun f hf => h_unit_valuation_2 f ((h_teichmuller_lift f).1 hf))
    refine ⟨r, W, fun i => (h_teichmuller_lift _).1 (hW i), fun f C hf hC x hx => ?_⟩
    set f' : X → ℂ := U.Ω.indicator f
    have hf' : f' ∈ U.cauchy_bounded_distance φ := by
      refine ⟨fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => ?_, fun x hx => Set.indicator_of_notMem hx f, C,
        fun x hx => ?_⟩
      · simp only [Function.comp_apply, f', Set.indicator_of_mem (hσ.2.2 ξ hξ).1]
      · simpa only [f', Set.indicator_of_mem hx] using hC x hx
    have valuation_compat_4 : 0 ≤ C := by
      have h := hC x hx
      have he := Real.exp_pos (φ x)
      nlinarith [sq_nonneg ‖f x‖]
    have hsq : 0 ≤ bounded_height_framework.height_bound_conjectures_2.le_sq_bound W x := by
      unfold bounded_height_framework.height_bound_conjectures_2.le_sq_bound squared_norm_sum_main_multivariable_approximation
      positivity
    have h := hle f' ((h_teichmuller_lift f').2 hf') x
    have h2 := h_matroid_closure f' C valuation_compat_4 fun y hy => by simpa only [f', Set.indicator_of_mem hy] using hC y hy
    simp only [f', Set.indicator_of_mem hx] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 hsq)

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
