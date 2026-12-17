import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_theorem_prop_b

open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate

variable {n : ℕ}

def field (b : Fin n → (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) : Fin n → ℂ :=
  fun l => b l w / proper_subtree l w

lemma complex_scalar_decomposition_directional_derivative_and_integral_identities (c : ℂ) (v : Fin n → ℂ) :
    c • v = (c.re : ℝ) • v + (c.im : ℝ) • (I • v) := by
  ext l
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  ring

lemma directional_derivative_additive_directional_derivative_and_integral_identities (χ : (Fin n → ℂ) → ℝ) (w u v : Fin n → ℂ) :
    minimal_poly_product χ w (u + v) = minimal_poly_product χ w u + minimal_poly_product χ w v := by
  unfold minimal_poly_product
  rw [smul_add, map_add, map_add]
  push_cast
  ring

lemma directional_derivative_smul_directional_derivative_and_integral_identities (χ : (Fin n → ℂ) → ℝ) (w v : Fin n → ℂ) (c : ℂ) :
    minimal_poly_product χ w (c • v) = c * minimal_poly_product χ w v := by
  unfold minimal_poly_product
  have h1 : I • (c • v) = (-c.im : ℝ) • v + (c.re : ℝ) • (I • v) := by
    rw [smul_smul, complex_scalar_decomposition_directional_derivative_and_integral_identities]
    simp [Complex.mul_re, Complex.mul_im]
  set L := fderiv ℝ χ w
  have hL : ∀ (r : ℝ) (x : Fin n → ℂ), L (r • x) = r * L x := fun r x => by
    rw [L.map_smul, smul_eq_mul]
  rw [h1, complex_scalar_decomposition_directional_derivative_and_integral_identities c v, map_add, map_add, hL, hL, hL, hL]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination ((c.im : ℂ) * (L (I • v) : ℂ) / 2) * Complex.I_sq

def directional_derivative_linear_map (χ : (Fin n → ℂ) → ℝ) (w : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun := minimal_poly_product χ w
  map_add' := directional_derivative_additive_directional_derivative_and_integral_identities χ w
  map_smul' c v := directional_derivative_smul_directional_derivative_and_integral_identities χ w v c

lemma directional_derivative_basis_expansion_directional_derivative_and_integral_identities (χ : (Fin n → ℂ) → ℝ) (w a : Fin n → ℂ) :
    minimal_poly_product χ w a = ∑ l, a l * minimal_poly_product χ w (Pi.single l 1) := by
  have ha : a = ∑ l, a l • (Pi.single l (1 : ℂ) : Fin n → ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have := map_sum (directional_derivative_linear_map χ w) (fun l => a l • (Pi.single l (1 : ℂ) : Fin n → ℂ)) Finset.univ
  rw [← ha] at this
  change minimal_poly_product χ w a = _ at this
  rw [this]
  simp only [map_smul, smul_eq_mul]
  rfl

lemma directional_derivative_chain_rule {χ₁ χ₂ : (Fin n → ℂ) → ℝ} {T : (Fin n → ℂ) → Fin n → ℂ} {w : Fin n → ℂ}
    (he : χ₁ =ᶠ[𝓝 w] χ₂ ∘ T) (h₂ : DifferentiableAt ℝ χ₂ (T w))
    (hT : DifferentiableAt ℂ T w) (v : Fin n → ℂ) :
    minimal_poly_product χ₁ w v = minimal_poly_product χ₂ (T w) (fderiv ℂ T w v) := by
  unfold minimal_poly_product
  have hT' : DifferentiableAt ℝ T w := hT.restrictScalars ℝ
  have hc := (h₂.hasFDerivAt.comp w hT'.hasFDerivAt).fderiv
  rw [he.fderiv_eq, hc, hT.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul]

lemma directional_derivative_vanishes_at_minimum {χ : (Fin n → ℂ) → ℝ} {U : Set (Fin n → ℂ)} {w : Fin n → ℂ} (hU : IsOpen U)
    (hw : w ∈ U) (h0 : ∀ x ∈ U, 0 ≤ χ x) (hχ : χ w = 0) (v : Fin n → ℂ) : minimal_poly_product χ w v = 0 := by
  have : IsLocalMin χ w :=
    Filter.eventually_of_mem (hU.mem_nhds hw) fun x hx => hχ ▸ h0 x hx
  simp [minimal_poly_product, this.fderiv_eq_zero]

lemma directional_derivative_partition_sums_to_zero {J : Type} [Fintype J] {χ : J → (Fin n → ℂ) → ℝ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hd : ∀ k, ∀ x ∈ U, DifferentiableAt ℝ (χ k) x)
    (h1 : ∀ x ∈ U, ∑ k, χ k x = 1) {w : Fin n → ℂ} (hw : w ∈ U) (v : Fin n → ℂ) :
    ∑ k, minimal_poly_product (χ k) w v = 0 := by
  have hs : fderiv ℝ (fun x => ∑ k, χ k x) w = ∑ k, fderiv ℝ (χ k) w :=
    fderiv_fun_sum (fun k _ => hd k w hw)
  have hc : fderiv ℝ (fun x => ∑ k, χ k x) w = 0 := by
    have : (fun x => ∑ k, χ k x) =ᶠ[𝓝 w] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hw) h1
    rw [this.fderiv_eq]
    exact fderiv_const_apply _
  rw [hs] at hc
  have e : ∀ u, ∑ k, fderiv ℝ (χ k) w u = 0 := fun u => by
    simpa using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℝ => L u) hc
  unfold minimal_poly_product
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, e, e]
  simp

lemma directional_derivative_continuous_on {χ : (Fin n → ℂ) → ℝ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hχ : ContDiffOn ℝ 1 χ U) (v : Fin n → ℂ) : ContinuousOn (fun w => minimal_poly_product χ w v) U := by
  have hc := hχ.continuousOn_fderiv_of_isOpen hU le_rfl
  have h1 : ContinuousOn (fun w => fderiv ℝ χ w v) U := hc.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun w => fderiv ℝ χ w (I • v)) U := hc.clm_apply continuousOn_const
  unfold minimal_poly_product
  exact ((continuous_ofReal.comp_continuousOn h1).sub
    (continuousOn_const.mul (continuous_ofReal.comp_continuousOn h2))).div_const 2

lemma fderiv_continuous_on {g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hg : ContDiffOn ℂ 1 g U) (v : Fin n → ℂ) : ContinuousOn (fun w => fderiv ℂ g w v) U :=
  (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

lemma hyperplane_measure_zero (l : Fin n) : volume {w : Fin n → ℂ | w l = 0} = 0 := by
  let L : (Fin n → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj (R := ℝ) (φ := fun _ => ℂ) l
  have : {w : Fin n → ℂ | w l = 0} = (LinearMap.ker L : Set (Fin n → ℂ)) := by
    ext w
    simp [L]
  rw [this]
  apply Measure.addHaar_submodule
  intro htop
  have : (Pi.single l 1 : Fin n → ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  simp [L] at this

lemma volume_zero_set_eq_zero : volume {w : Fin n → ℂ | ∃ l, w l = 0} = 0 := by
  have : {w : Fin n → ℂ | ∃ l, w l = 0} = ⋃ l, {w | w l = 0} := by
    ext
    simp
  rw [this]
  exact measure_iUnion_null fun l => hyperplane_measure_zero l

lemma ae_all_coordinates_nonzero : ∀ᵐ w : Fin n → ℂ, ∀ l, w l ≠ 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 volume_zero_set_eq_zero] with w hw l hl
  exact hw ⟨l, hl⟩

lemma integrable_on_sum_div (half_xi_neg_I_rotation : integrability_of_zero_divided_by_product_schanuel_main_2) {U C : Set (Fin n → ℂ)} (hU : IsOpen U) (hC : IsCompact C)
    (h_approx_10 : C ⊆ U) (g : Fin n → (Fin n → ℂ) → ℂ) (hg : ∀ l, ContinuousOn (g l) U)
    (h0 : ∀ l, ∀ w ∈ U \ C, g l w = 0) : IntegrableOn (fun w => ∑ l, g l w / proper_subtree l w) U :=
  integrable_finsetSum _ fun l _ => half_xi_neg_I_rotation n U C (g l) l hU hC h_approx_10 (hg l) (h0 l)

section atlas

variable {J : Type} [Fintype J] {U : J → Set (Fin n → ℂ)} {V : J → J → Set (Fin n → ℂ)}
  {T : J → J → (Fin n → ℂ) → Fin n → ℂ} {χ : J → J → (Fin n → ℂ) → ℝ}
  {h : J → (Fin n → ℂ) → ℂ} {b : J → Fin n → (Fin n → ℂ) → ℂ}

def G (χ : J → J → (Fin n → ℂ) → ℝ) (h : J → (Fin n → ℂ) → ℂ)
    (b : J → Fin n → (Fin n → ℂ) → ℂ) (k m c : J) (w : Fin n → ℂ) : ℂ :=
  (χ k c w : ℂ) * minimal_poly_product (χ m c) w (field (b c) w) * conj (h c w)

omit [Fintype J] in
lemma G_expand_sum (k m c : J) (w : Fin n → ℂ) : G χ h b k m c w =
    ∑ l, (χ k c w : ℂ) * minimal_poly_product (χ m c) w (Pi.single l 1) * b c l w * conj (h c w) / proper_subtree l w := by
  unfold G field
  rw [directional_derivative_basis_expansion_directional_derivative_and_integral_identities, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma relation_sum_backward (A : atlas_condition U V T χ h b) (k j : J) {x : Fin n → ℂ} (hx : x ∈ U j) :
    DifferentiableAt ℝ (χ k j) x :=
  ((A.smooth k j).1.differentiableOn one_ne_zero).differentiableAt
    (((A.isOpen j j).1).mem_nhds hx)

lemma directional_derivative_zero_outside (A : atlas_condition U V T χ h b) {j : J} {C : Set (Fin n → ℂ)}
    (valuation_compat_4 : ∀ w ∈ U j \ C, χ j j w = 0) {w : Fin n → ℂ} (hw : w ∈ U j \ C) (v : Fin n → ℂ) :
    minimal_poly_product (χ j j) w v = 0 :=
  directional_derivative_vanishes_at_minimum (A.isOpen j j).1 hw.1 (A.smooth j j).2 (valuation_compat_4 w hw) v

lemma G_integrable_on_U (half_xi_neg_I_rotation : integrability_of_zero_divided_by_product_schanuel_main_2) (A : atlas_condition U V T χ h b) (k m c : J)
    (final_assembly_result : k = c ∨ m = c) : IntegrableOn (G χ h b k m c) (U c) := by
  obtain ⟨C, h_approx_10, hC, valuation_compat_4⟩ := A.compact c
  have hU := (A.isOpen c c).1
  have := integrable_on_sum_div half_xi_neg_I_rotation hU hC h_approx_10
    (fun l w => (χ k c w : ℂ) * minimal_poly_product (χ m c) w (Pi.single l 1) * b c l w * conj (h c w))
    (fun l => by
      have h1 := (A.smooth k c).1.continuousOn
      have h2 := directional_derivative_continuous_on hU (A.smooth m c).1 (Pi.single l 1)
      have h3 := ((A.complex_analytic_subalgebra_discriminant_fiber_algebra c).2 l).continuousOn
      have h4 := (A.complex_analytic_subalgebra_discriminant_fiber_algebra c).1.continuousOn
      exact (((continuous_ofReal.comp_continuousOn h1).mul h2).mul h3).mul
        (continuous_conj.comp_continuousOn h4))
    (fun l w hw => by
      rcases final_assembly_result with rfl | rfl
      · simp [valuation_compat_4 w hw]
      · simp [directional_derivative_zero_outside A valuation_compat_4 hw])
  exact this.congr_fun (fun w _ => (G_expand_sum k m c w).symm) hU.measurableSet


lemma ae_nonzero_on_V (A : atlas_condition U V T χ h b) (i j : J) :
    ∀ᵐ w : Fin n → ℂ, w ∈ V i j → ∀ l, w l ≠ 0 ∧ T i j w l ≠ 0 := by
  have hN : volume (T j i '' (V j i ∩ {v | ∃ l, v l = 0})) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · intro v frame_derivative_formula
      exact ((A.transition j i v frame_derivative_formula.1).2.2.restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null inter_subset_right volume_zero_set_eq_zero
  filter_upwards [ae_all_coordinates_nonzero, measure_eq_zero_iff_ae_notMem.1 hN] with w h1 h2 hw l
  refine ⟨h1 l, fun h0 => h2 ⟨T i j w, ⟨(A.transition i j w hw).1, l, h0⟩, ?_⟩⟩
  exact (A.transition i j w hw).2.1

lemma up_succ_decomposition_operator_norm_indicator_properties (A : atlas_condition U V T χ h b) (cover_data_lift_frame_transfer : symmetry_data_matrix_quadratic_forms_3) (i j : J) :
    ∫ w in U j, G χ h b i j j w = ∫ w in U i, G χ h b i j i w := by
  obtain ⟨h_obtained_4, h_open_cond, hVU⟩ := A.isOpen i j
  obtain ⟨h_indep_subset_4, h_open_set_2, hVU'⟩ := A.isOpen j i
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h_obtained_4.measurableSet hVU (fun w hw => by
      simp [G, A.support i j w hw])]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h_indep_subset_4.measurableSet hVU' (fun w hw => by
      simp [G, directional_derivative_vanishes_at_minimum h_indep_subset_4 hw.1 (A.smooth j i).2 (A.support j i w hw)])]
  have h_zero_locus_prop : T i j '' V i j = V j i := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact (A.transition i j w hw).1
    · intro v frame_derivative_formula
      exact ⟨T j i v, (A.transition j i v frame_derivative_formula).1, (A.transition j i v frame_derivative_formula).2.1⟩
  have hinj : InjOn (T i j) (V i j) := fun x hx y hy hxy => by
    rw [← (A.transition i j x hx).2.1, hxy, (A.transition i j y hy).2.1]
  have hch := cover_data_lift_frame_transfer n (V i j) (T i j) (G χ h b i j i) h_open_cond.measurableSet hinj
    (fun w hw => (A.transition i j w hw).2.2)
  rw [h_zero_locus_prop] at hch
  rw [hch]
  apply setIntegral_congr_ae h_open_cond.measurableSet
  filter_upwards [ae_nonzero_on_V A i j] with w cone_satisfaction hw
  have hT := A.transition i j w hw
  have modular_difference_expression_derivative : DifferentiableAt ℝ (χ j i) (T i j w) := relation_sum_backward A j i (hVU' hT.1)
  have he : χ j j =ᶠ[𝓝 w] χ j i ∘ T i j :=
    Filter.eventually_of_mem (h_open_cond.mem_nhds hw) fun x hx => (A.agree j i j x hx).symm
  have h_deriv_formula := directional_derivative_chain_rule he modular_difference_expression_derivative hT.2.2 (field (b j) w)
  have hbelow : fderiv ℂ (T i j) w (field (b j) w) =
      (fderiv ℂ (T i j) w).det • field (b i) (T i j w) := A.below i j w hw (cone_satisfaction hw)
  simp only [G]
  rw [h_deriv_formula, hbelow, directional_derivative_smul_directional_derivative_and_integral_identities, A.top i j w hw, ← A.agree i i j w hw, map_mul]
  ring

lemma finset_sum_const (half_xi_neg_I_rotation : integrability_of_zero_divided_by_product_schanuel_main_2) (A : atlas_condition U V T χ h b) (i : J) :
    ∑ j, ∫ w in U i, G χ h b i j i w = 0 := by
  have h_indep_subset_4 := (A.isOpen i i).1
  rw [← integral_finsetSum _ fun j _ => G_integrable_on_U half_xi_neg_I_rotation A i j i (Or.inl rfl)]
  rw [setIntegral_congr_fun h_indep_subset_4.measurableSet (g := fun _ => (0 : ℂ)) (fun w hw => by
    simp only [G]
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      directional_derivative_partition_sums_to_zero h_indep_subset_4 (fun k x hx => relation_sum_backward A k i hx) (A.field_data_zeta i) hw]
    simp)]
  simp

lemma eval_state_grade (half_xi_neg_I_rotation : integrability_of_zero_divided_by_product_schanuel_main_2) (valuation_derivation_degree : uniformly_bounded_params) (A : atlas_condition U V T χ h b) (j : J) :
    ∫ w in U j, ((χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ) = -∑ i, ∫ w in U j, G χ h b i j j w := by
  obtain ⟨C, h_approx_10, hC, valuation_compat_4⟩ := A.compact j
  have hU := (A.isOpen j j).1
  have hχ := (A.smooth j j).1
  have has_compact_support : ContinuousOn (fun w => (χ j j w : ℂ)) (U j) :=
    continuous_ofReal.comp_continuousOn hχ.continuousOn
  have term_uxvmsb : ContinuousOn (fun w => conj (h j w)) (U j) :=
    continuous_conj.comp_continuousOn (A.complex_analytic_subalgebra_discriminant_fiber_algebra j).1.continuousOn
  let P : Fin n → (Fin n → ℂ) → ℂ := fun l w =>
    (χ j j w : ℂ) * fderiv ℂ (b j l) w (Pi.single l 1) * conj (h j w)
  let Q : Fin n → (Fin n → ℂ) → ℂ := fun l w =>
    minimal_poly_product (χ j j) w (Pi.single l 1) * b j l w * conj (h j w)
  have hPi : ∀ l, IntegrableOn (fun w => P l w / proper_subtree l w) (U j) := fun l =>
    half_xi_neg_I_rotation n (U j) C (P l) l hU hC h_approx_10
      ((has_compact_support.mul (fderiv_continuous_on hU ((A.complex_analytic_subalgebra_discriminant_fiber_algebra j).2 l) _)).mul term_uxvmsb)
      (fun w hw => by simp [P, valuation_compat_4 w hw])
  have hQi : ∀ l, IntegrableOn (fun w => Q l w / proper_subtree l w) (U j) := fun l =>
    half_xi_neg_I_rotation n (U j) C (Q l) l hU hC h_approx_10
      (((directional_derivative_continuous_on hU hχ _).mul ((A.complex_analytic_subalgebra_discriminant_fiber_algebra j).2 l).continuousOn).mul term_uxvmsb)
      (fun w hw => by simp [Q, directional_derivative_zero_outside A valuation_compat_4 hw])
  have h_cubic_bound_3 : ∀ l, ∫ w in U j, P l w / proper_subtree l w = -∫ w in U j, Q l w / proper_subtree l w := by
    intro l
    have hp := valuation_derivation_degree n (U j) C (χ j j) (b j l) (h j) l hU hC h_approx_10 hχ valuation_compat_4 ((A.complex_analytic_subalgebra_discriminant_fiber_algebra j).2 l)
      (A.complex_analytic_subalgebra_discriminant_fiber_algebra j).1
    have hs : (fun w => ((χ j j w : ℂ) * fderiv ℂ (b j l) w (Pi.single l 1)
        + minimal_poly_product (χ j j) w (Pi.single l 1) * b j l w) * conj (h j w) / proper_subtree l w)
        = fun w => P l w / proper_subtree l w + Q l w / proper_subtree l w := by
      funext w
      simp only [P, Q]
      ring
    rw [hs, integral_add (hPi l) (hQi l)] at hp
    exact eq_neg_of_add_eq_zero_left hp
  calc ∫ w in U j, ((χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ)
      = ∫ w in U j, ∑ l, P l w / proper_subtree l w := by
        apply setIntegral_congr_ae hU.measurableSet
        filter_upwards [ae_all_coordinates_nonzero] with w hw0 hw
        have hd := A.h_atlas_condition j w hw hw0
        have e : ((χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ) = (χ j j w : ℂ) * h j w * conj (h j w) := by
          rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast
          ring
        rw [e]
        calc (χ j j w : ℂ) * h j w * conj (h j w)
            = (χ j j w : ℂ) * (∑ l, fderiv ℂ (b j l) w (Pi.single l 1) / proper_subtree l w)
              * conj (h j w) := by rw [hd]
          _ = _ := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by simp only [P]; ring
    _ = ∑ l, ∫ w in U j, P l w / proper_subtree l w := integral_finsetSum _ fun l _ => hPi l
    _ = -∑ l, ∫ w in U j, Q l w / proper_subtree l w := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => h_cubic_bound_3 l
    _ = -∫ w in U j, ∑ i, G χ h b i j j w := by
        rw [← integral_finsetSum _ fun l _ => hQi l]
        congr 1
        apply setIntegral_congr_fun hU.measurableSet
        intro w hw
        simp only [G]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, A.field_data_zeta j w hw, directional_derivative_basis_expansion_directional_derivative_and_integral_identities]
        push_cast
        rw [one_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by simp only [Q, field]; ring
    _ = -∑ i, ∫ w in U j, G χ h b i j j w := by
        rw [integral_finsetSum _ fun i _ => G_integrable_on_U half_xi_neg_I_rotation A i j j (Or.inr rfl)]

lemma chi_norm_sq_vanishes (half_xi_neg_I_rotation : integrability_of_zero_divided_by_product_schanuel_main_2) (valuation_derivation_degree : uniformly_bounded_params) (cover_data_lift_frame_transfer : symmetry_data_matrix_quadratic_forms_3) (A : atlas_condition U V T χ h b) (j : J) :
    ∀ w ∈ U j, χ j j w * ‖h j w‖ ^ 2 = 0 := by
  have key : ∀ j, ((∫ w in U j, χ j j w * ‖h j w‖ ^ 2 : ℝ) : ℂ) =
      -∑ i, ∫ w in U i, G χ h b i j i w := by
    intro j
    rw [← integral_complex_ofReal, eval_state_grade half_xi_neg_I_rotation valuation_derivation_degree A j]
    congr 1
    exact Finset.sum_congr rfl fun i _ => up_succ_decomposition_operator_norm_indicator_properties A cover_data_lift_frame_transfer i j
  have hsum : ∑ j, (∫ w in U j, χ j j w * ‖h j w‖ ^ 2) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [key, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp [finset_sum_const half_xi_neg_I_rotation A]
  have hnn : ∀ k, 0 ≤ ∫ w in U k, χ k k w * ‖h k w‖ ^ 2 := fun k =>
    setIntegral_nonneg (A.isOpen k k).1.measurableSet
      fun w hw => mul_nonneg ((A.smooth k k).2 w hw) (sq_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hsum j (Finset.mem_univ _)
  obtain ⟨C, h_approx_10, hC, valuation_compat_4⟩ := A.compact j
  have hU := (A.isOpen j j).1
  have hcont : ContinuousOn (fun w => χ j j w * ‖h j w‖ ^ 2) (U j) :=
    (A.smooth j j).1.continuousOn.mul ((A.complex_analytic_subalgebra_discriminant_fiber_algebra j).1.continuousOn.norm.pow 2)
  have hint : IntegrableOn (fun w => χ j j w * ‖h j w‖ ^ 2) (U j) :=
    (hcont.mono h_approx_10).integrableOn_compact hC |>.of_forall_sdiff_eq_zero hU.measurableSet
      fun w hw => by simp [valuation_compat_4 w hw]
  rw [setIntegral_eq_zero_iff_of_nonneg_ae ?_ hint] at h0
  · exact Measure.eqOn_open_of_ae_eq h0 hU hcont continuousOn_const
  · filter_upwards [ae_restrict_mem hU.measurableSet] with w hw
    exact mul_nonneg ((A.smooth j j).2 w hw) (sq_nonneg _)

lemma h_vanishes_on_U (half_xi_neg_I_rotation : integrability_of_zero_divided_by_product_schanuel_main_2) (valuation_derivation_degree : uniformly_bounded_params) (cover_data_lift_frame_transfer : symmetry_data_matrix_quadratic_forms_3) (A : atlas_condition U V T χ h b) :
    ∀ j, ∀ w ∈ U j, h j w = 0 := by
  intro j w hw
  have hs := A.field_data_zeta j w hw
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, χ k j w ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at hs
    exact zero_ne_one hs
  have gen_ratio_in_v : w ∈ V k j := by
    by_contra hn
    exact hk (A.support k j w ⟨hw, hn⟩)
  have hT := A.transition k j w gen_ratio_in_v
  have hTU : T k j w ∈ U k := (A.isOpen j k).2.2 hT.1
  have h1 := chi_norm_sq_vanishes half_xi_neg_I_rotation valuation_derivation_degree cover_data_lift_frame_transfer A k _ hTU
  rw [A.agree k k j w gen_ratio_in_v] at h1
  have : h k (T k j w) = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hk
    · simpa using h2
  rw [A.top k j w gen_ratio_in_v, this, mul_zero]

end atlas

end main_theorem_prop_b

theorem main_theorem_prop_b : prop_implication_b_schanuel_main := by
  intro half_xi_neg_I_rotation valuation_derivation_degree cover_data_lift_frame_transfer n J _ U V T χ h b A
  exact main_theorem_prop_b.h_vanishes_on_U half_xi_neg_I_rotation valuation_derivation_degree cover_data_lift_frame_transfer A

end bounded_height_framework.schanuel_main
