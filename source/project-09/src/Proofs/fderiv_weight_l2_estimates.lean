import Proofs.viscosity_solution_equiv
import Proofs.test_function_integration
import Proofs.orthogonal_projection_bound
import Proofs.compact_support_lp_lemmas

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}


private lemma fderiv_zero_function (y v : complex_vector_main_multivariable_approximation n) : complex_holomorphic_derivative (fun _ : complex_vector_main_multivariable_approximation n => (0 : ℂ)) y v = 0 := by
  simp [complex_holomorphic_derivative]

private lemma fderiv_add_2 {θ θ' : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => θ z + θ' z) y v = complex_holomorphic_derivative θ y v + complex_holomorphic_derivative θ' y v := by
  have := fderiv_add h h'
  simp only [complex_holomorphic_derivative, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma fderiv_smul_x (c : ℂ) {θ : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : DifferentiableAt ℝ θ y)
    (v : complex_vector_main_multivariable_approximation n) : complex_holomorphic_derivative (fun z => c * θ z) y v = c * complex_holomorphic_derivative θ y v := by
  simp only [complex_holomorphic_derivative, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_continuous_of_contdiff {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : complex_vector_main_multivariable_approximation n) :
    Continuous fun y => complex_holomorphic_derivative θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma fderiv_outside_support_zero {θ : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hy : y ∉ tsupport θ) (v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [complex_holomorphic_derivative, this]

private lemma memLp_product_compact_support {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u w : complex_vector_main_multivariable_approximation n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have h_y_in_omega : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y h_y_in_omega).continuousAt (sym_implies.mem_nhds h_y_in_omega)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def weight_exp_function (φ ψ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma weight_exp_positive (φ ψ : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : 0 < weight_exp_function φ ψ y := Real.exp_pos _

private lemma weight_exp_continuous_on {Ω : Set (complex_vector_main_multivariable_approximation n)} {φ ψ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (weight_exp_function φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def carleman_test_function (φ ψ : complex_vector_main_multivariable_approximation n → ℝ) (θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) : ℂ :=
  (weight_exp_function φ ψ y : ℂ) * conj (∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j))

private lemma derivative_sum_outside_support_zero {θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j) = 0 :=
  Finset.sum_eq_zero fun j _ => fderiv_outside_support_zero (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma carleman_test_function_memLp {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {φ ψ : complex_vector_main_multivariable_approximation n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ} (hθ : ∀ j, compact_support_test_function Ω (θ j)) :
    MemLp (carleman_test_function φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have tsupport_subset_x : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => fderiv_continuous_of_contdiff (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [derivative_sum_outside_support_zero h])) hKc
  exact memLp_product_compact_support sym_implies (continuous_ofReal.comp_continuousOn
    (weight_exp_continuous_on hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans tsupport_subset_x)

private lemma zero_function_smooth_on_set {Ω : Set (complex_vector_main_multivariable_approximation n)} : compact_support_test_function Ω (0 : complex_vector_main_multivariable_approximation n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma smooth_on_sum {Ω : Set (complex_vector_main_multivariable_approximation n)} {θ θ' : complex_vector_main_multivariable_approximation n → ℂ} (h : compact_support_test_function Ω θ) (h' : compact_support_test_function Ω θ') :
    compact_support_test_function Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma smooth_on_scalar_mult {Ω : Set (complex_vector_main_multivariable_approximation n)} (c : ℂ) {θ : complex_vector_main_multivariable_approximation n → ℂ} (h : compact_support_test_function Ω θ) :
    compact_support_test_function Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma operator_additive_in_family (φ ψ : complex_vector_main_multivariable_approximation n → ℝ) {θ θ' : Fin n → complex_vector_main_multivariable_approximation n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : complex_vector_main_multivariable_approximation n) :
    carleman_test_function φ ψ (fun j z => θ j z + θ' j z) y = carleman_test_function φ ψ θ y + carleman_test_function φ ψ θ' y := by
  simp only [carleman_test_function, fderiv_add_2 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma operator_conj_scalar_mult (φ ψ : complex_vector_main_multivariable_approximation n → ℝ) (c : ℂ) {θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : complex_vector_main_multivariable_approximation n) :
    carleman_test_function φ ψ (fun j z => conj c * θ j z) y = c * carleman_test_function φ ψ θ y := by
  simp only [carleman_test_function, fderiv_smul_x _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma continuous_on_mul_compact_support {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u w : complex_vector_main_multivariable_approximation n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have h_y_in_omega : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y h_y_in_omega).continuousAt (sym_implies.mem_nhds h_y_in_omega)).mul hw.continuousAt

private lemma lp2_norm_integral_identity {Ω : Set (complex_vector_main_multivariable_approximation n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma tsupport_kernel_subset {θ : complex_vector_main_multivariable_approximation n → ℂ} (v : complex_vector_main_multivariable_approximation n) :
    tsupport (fun y => complex_holomorphic_derivative θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (fderiv_outside_support_zero h v)) (isClosed_tsupport _)

private lemma integrable_kernel_product {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u θ : complex_vector_main_multivariable_approximation n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : compact_support_test_function Ω θ) (v : complex_vector_main_multivariable_approximation n) : Integrable fun y => u y * complex_holomorphic_derivative θ y v :=
  (continuous_on_mul_compact_support sym_implies hu (fderiv_continuous_of_contdiff hθ.1 v) ((tsupport_kernel_subset v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => complex_holomorphic_derivative θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_kernel_subset v)).mul_left

theorem main_theorem_implication_chain_b : prop_implication_chain_b_main_multivariable_approximation := by
  intro _ hW h_nat_bound n Ω g F φ₀ φ ψ sym_implies hD hφ hψ h_main_hypothesis hη hg hf
  obtain ⟨η, b, h_eta_bound_4, eta_bound_3, h_eta_eq⟩ := hη
  by_cases hM : top_val Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : top_val Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have h_measurable_set : MeasurableSet Ω := sym_implies.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have h_compact_support_2 : ContinuousOn ψ Ω := hψ.continuousOn
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (weight_exp_function φ ψ) Ω := weight_exp_continuous_on hφc h_compact_support_2
  have h_inv_weight_sq : ∀ y, ((weight_exp_function φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [weight_exp_function, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h_inv_weight_continuous : ContinuousOn (fun y => (weight_exp_function φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (weight_exp_positive φ ψ y).ne'
  have h_inv_weight_norm : ∀ y, ‖(weight_exp_function φ ψ y : ℂ)⁻¹‖ = (weight_exp_function φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_exp_positive φ ψ y)]
  have measurable_g : MemLp (fun y => g y * (weight_exp_function φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (weight_exp_function φ ψ y : ℂ)⁻¹) Ω := alg_elem_in_bot_over_alg_closed.mul h_inv_weight_continuous
    have hmeas : AEStronglyMeasurable (fun y => g y * (weight_exp_function φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable h_measurable_set
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (weight_exp_function φ ψ y : ℂ)⁻¹‖ ^ 2) =
        top_val Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold top_val
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, h_inv_weight_norm, h_inv_weight_sq]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := measurable_g.toLp _ with hG
  have h_forall_k_j : ∀ θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ, (∀ j, compact_support_test_function Ω (θ j)) → MemLp (carleman_test_function φ ψ θ) 2 μ :=
    fun θ hθ => carleman_test_function_memLp sym_implies hφc h_compact_support_2 hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → complex_vector_main_multivariable_approximation n → ℂ, ∃ hθ : ∀ j, compact_support_test_function Ω (θ j), x = (h_forall_k_j θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', h_theta_2, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => smooth_on_sum (hθ j) (h_theta_2 j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (operator_additive_in_family φ ψ (fun j => (hθ j).1) (fun j => (h_theta_2 j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => zero_function_smooth_on_set, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [carleman_test_function, show (0 : complex_vector_main_multivariable_approximation n → ℂ) = fun _ => 0 from rfl, fderiv_zero_function])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => smooth_on_scalar_mult _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (operator_conj_scalar_mult φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have v_le_bound_expr : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (top_val Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(h_forall_k_j θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((h_forall_k_j θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (h_forall_k_j θ hθ), MemLp.coeFn_toLp measurable_g] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', carleman_test_function, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (weight_exp_function φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_exp_positive φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j) :=
            integral_finsetSum _ fun j _ => (integrable_kernel_product sym_implies alg_elem_in_bot_over_alg_closed (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [fderiv_outside_support_zero (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              test_function_integration_by_parts.integration_by_parts_directional_deriv sym_implies hgd (hθ j) _
    have hnorm : ‖((h_forall_k_j θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, complex_holomorphic_derivative (θ j) y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← lp2_norm_integral_identity]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (h_forall_k_j θ hθ)] with y h1
      rw [h1, carleman_test_function, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_exp_positive φ ψ y),
        Complex.norm_conj, mul_pow, weight_exp_function, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact lp_compact_support_bilinear.main_integral_inequality_lp_compact_support_bilinear hW sym_implies hD hφ hψ h_main_hypothesis η b h_eta_bound_4 eta_bound_3 h_eta_eq hf hM' θ hθ
  set hL := Vᗮ.starProjection G with h_star_proj
  have hl_in_orthocomp : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (top_val Ω F (φ - 2 • ψ)).toReal :=
    orthogonal_complement_projection_bound.orthogonal_complement_projection_norm_bound V G _ (by positivity) v_le_bound_expr
  have h_weighted_integral_zero : ∀ θ, compact_support_test_function Ω θ → ∀ j, ∫ y in Ω, (weight_exp_function φ ψ y : ℂ) * hL y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, compact_support_test_function Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact zero_function_smooth_on_set
    have hsum : ∀ y, ∑ i, complex_holomorphic_derivative (if i = j then θ else 0) y (standard_basis_vector_main_multivariable_approximation i) = complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : complex_vector_main_multivariable_approximation n → ℂ) = fun _ => 0 from rfl, fderiv_zero_function]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 hl_in_orthocomp _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (h_forall_k_j _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', carleman_test_function, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (weight_exp_function φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) sym_implies.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := h_nat_bound n Ω _ sym_implies hloc h_weighted_integral_zero
  refine ⟨h, hdiff, ?_⟩
  have hfin : top_val Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← lp2_norm_integral_identity, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold top_val
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp measurable_g] with y h1 h2 h3
    have hc : (weight_exp_function φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_exp_positive φ ψ y).ne'
    have hl_eq_weight_inv : hL y = h y * (weight_exp_function φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have h_g3_fixed : G y = g y * (weight_exp_function φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [h_g3_fixed, hl_eq_weight_inv, ← sub_mul, norm_mul, mul_pow, h_inv_weight_norm, h_inv_weight_sq]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (top_val Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * top_val Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end bounded_height_framework.main_multivariable_approximation
