import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private lemma upper_semicontinuous_implies_aemeasurable {s : Set (complex_vector_main_multivariable_approximation n)} {f : complex_vector_main_multivariable_approximation n → ℝ} (hs : IsOpen s)
    (hf : UpperSemicontinuousOn f s) : AEMeasurable f (volume.restrict s) := by
  classical
  have hopen : ∀ a : ℝ, IsOpen {x | x ∈ s ∧ f x < a} := by
    intro a
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxa⟩
    have h1 : ∀ᶠ x' in 𝓝[s] x, f x' < a := hf x hx a hxa
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at h1
    filter_upwards [h1, hs.mem_nhds hx] with x' h1 h2 using ⟨h2, h1⟩
  have hm : Measurable (s.piecewise f 0) := by
    refine measurable_of_Iio fun a => ?_
    have : s.piecewise f 0 ⁻¹' Iio a = {x | x ∈ s ∧ f x < a} ∪ (sᶜ ∩ {_x | (0 : ℝ) < a}) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact (hopen a).measurableSet.union (hs.measurableSet.compl.inter (MeasurableSet.const _))
  refine hm.aemeasurable.congr ?_
  exact (ae_restrict_iff' hs.measurableSet).mpr (Eventually.of_forall fun x hx => by simp [Set.piecewise, hx])

private lemma log_one_plus_smooth : ContDiff ℝ ∞ (fun ξ : complex_vector_main_multivariable_approximation n => Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) := by
  have h : ContDiff ℝ ∞ (fun ξ : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation ξ) := by
    unfold squared_norm_sum_main_multivariable_approximation
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  refine (contDiff_const.add h).log fun ξ => ?_
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.sum_nonneg fun i _ => by positivity
  linarith

private lemma hessian_scalar_mul {f : complex_vector_main_multivariable_approximation n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun x => c * f x) y v = c * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have iterated_deriv_eq : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun x => c * f x) = fun x => c • fderiv ℝ f x :=
    funext fun x => fderiv_const_smul (hd x) c
  have h2 : fderiv ℝ (fun x => c • fderiv ℝ f x) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (iterated_deriv_eq y) c
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h1, h2]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma scaling_preserves_property_main_multivariable_approximation {Z : implicit_function_data_main_multivariable_approximation n} {w : complex_vector_main_multivariable_approximation n × ℂ → ℝ} (hL : hessian_eigenvalue_bounds)
    (hw : Z.admissible_weight_local_bound w) {m : ℝ} (hm : 0 < m) : Z.admissible_weight_bounded_integrable (fun p => m * w p) := by
  intro U t hU
  obtain ⟨hW, det_bound_divisibility⟩ := hw U t hU
  refine ⟨⟨fun x hx y hy => ?_, fun y hy => ?_⟩, fun y hy ψ hψ hmax v => ?_⟩
  · have hlt : w (x, t x) < y / m := by rw [lt_div_iff₀ hm]; linarith
    filter_upwards [hW.1 x hx (y / m) hlt] with x' hx'
    have := (lt_div_iff₀ hm).mp hx'
    linarith
  · obtain ⟨b, hb⟩ := hW.2 y hy
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm.le⟩
  · obtain ⟨r, hr, c, hc, hT⟩ := det_bound_divisibility y hy
    have hψ' : ContDiff ℝ ∞ (fun x => m⁻¹ * ψ x) := contDiff_const.mul hψ
    have h_log_product_bound : IsLocalMax ((fun ξ => w (ξ, t ξ)) - fun x => m⁻¹ * ψ x) y := by
      filter_upwards [hmax] with z hz
      simp only [Pi.sub_apply] at hz ⊢
      have e : ∀ x, w (x, t x) - m⁻¹ * ψ x = m⁻¹ * (m * w (x, t x) - ψ x) := fun x => by
        field_simp
      rw [e, e]
      exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hm.le)
    have hD := hT y (mem_ball_self hr) _ hψ' h_log_product_bound
    have h2 : ContDiffAt ℝ 2 (fun x => m⁻¹ * ψ x) y := (hψ'.of_le (by simp)).contDiffAt
    have h0 := ((hL n _ y c hc h2 hD).1 v).1
    rw [hessian_scalar_mul hψ] at h0
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hm)).mp h0

private lemma local_weight_bound_and_finiteness {Z : implicit_function_data_main_multivariable_approximation n} {w : complex_vector_main_multivariable_approximation n × ℂ → ℝ} (hw : Z.admissible_weight_local_bound w)
    {U : Set (complex_vector_main_multivariable_approximation n)} {t : complex_vector_main_multivariable_approximation n → ℂ} (hU : Z.valid_local_branch U t) {y : complex_vector_main_multivariable_approximation n} (hy : y ∈ U) :
    ∃ r > 0, ∃ b c : ℝ, 0 < c ∧ closedBall y r ⊆ U ∧ usc_locally_bounded_below (ball y r) (fun ξ => w (ξ, t ξ)) ∧
      (∀ ξ ∈ ball y r, |w (ξ, t ξ)| ≤ b) ∧ fully_nonlinear_subsolution (ball y r) c (fun ξ => w (ξ, t ξ)) := by
  obtain ⟨hW, det_bound_divisibility⟩ := hw U t hU
  obtain ⟨r₁, hr₁, c, hc, hT⟩ := det_bound_divisibility y hy
  obtain ⟨b, hb⟩ := hW.2 y hy
  have bound_monotone_exponent : ∀ᶠ z in 𝓝 y, w (z, t z) < w (y, t y) + 1 := by
    have := hW.1 y hy (w (y, t y) + 1) (by linarith)
    rwa [nhdsWithin_eq_nhds.mpr (hU.1.mem_nhds hy)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hb.and (bound_monotone_exponent.and (hU.1.mem_nhds hy)))
  set r := min ε r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₁; linarith
  have r_le_r1 : r ≤ r₁ := by have := min_le_right ε r₁; linarith
  have hsub : closedBall y r ⊆ ball y ε := closedBall_subset_ball hrε
  have h_exists_3 : ball y r ⊆ U := fun z hz => (hball (hsub (ball_subset_closedBall hz))).2.2
  refine ⟨r, hr0, max |b| (|w (y, t y)| + 1), c, hc, fun z hz => (hball (hsub hz)).2.2,
    ⟨hW.1.mono h_exists_3, fun z hz => hW.2 z (h_exists_3 hz)⟩, fun ξ hξ => ?_,
    fun z hz ψ hψ hmax => hT z (ball_subset_ball r_le_r1 hz) ψ hψ hmax⟩
  obtain ⟨h1, h2, -⟩ := hball (hsub (ball_subset_closedBall hξ))
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_abs_le b
    have := le_max_left |b| (|w (y, t y)| + 1)
    linarith
  · have := le_abs_self (w (y, t y))
    have := le_max_right |b| (|w (y, t y)| + 1)
    linarith

private lemma nonempty_lift_construction (hS : root_continuation_monodromy) (Z : implicit_function_data_main_multivariable_approximation n) :
    ∃ (U : Set (complex_vector_main_multivariable_approximation n)) (t : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n), Z.valid_local_branch U t ∧ y ∈ U := by
  obtain ⟨⟨p, hp⟩, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hS n 0 0 Z (fun i => i.elim0)
  obtain ⟨a, ha⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  obtain ⟨-, -, t, ht, -⟩ := ha p hp
  refine ⟨_, t, p.1, ht, mem_ball_self ?_⟩
  have h1 : 0 < ‖MvPolynomial.eval p.1 Z.abbrev_polynomial_in_X‖ := norm_pos_iff.mpr hp.2
  have h2 : 0 < 2 + squared_norm_sum_main_multivariable_approximation p.1 := by
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  unfold implicit_function_data_main_multivariable_approximation.distance_p1X_2L
  positivity

private lemma linear_independent_extension_main_multivariable_approximation_2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (k : ℕ)
    (h : ∀ d < k, ∀ b : Fin d → V, (∀ j, b j ∈ S) → ∃ s ∈ S, s ∉ Submodule.span ℂ (range b)) :
    ∃ v : Fin k → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℂ v := by
  obtain ⟨b, h_lin_indep_2, h_deformation, hli⟩ := exists_linearIndependent ℂ S
  suffices he : Nonempty (Fin k ↪ b) by
    obtain ⟨e⟩ := he
    exact ⟨fun i => (e i : V), fun i => h_lin_indep_2 (e i).2, hli.comp e e.injective⟩
  by_contra kernel_nonzero
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := Set.infinite_coe_iff.mpr hinf
    exact kernel_nonzero ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
  have := hfin.fintype
  have hlt : Fintype.card b < k := by
    by_contra hle
    exact kernel_nonzero ⟨(Fin.castLEEmb (not_lt.mp hle)).trans (Fintype.equivFin b).symm.toEmbedding⟩
  obtain ⟨s, hs, hns⟩ := h _ hlt (fun j => ((Fintype.equivFin b).symm j : V)) (fun j => h_lin_indep_2 (Subtype.prop _))
  apply hns
  have hr : range (fun j => ((Fintype.equivFin b).symm j : V)) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact Subtype.prop _
    · intro hx
      exact ⟨Fintype.equivFin b ⟨x, hx⟩, by simp⟩
  rw [hr, h_deformation]
  exact Submodule.subset_span hs

private lemma overdetermined_system_nontrivial_kernel {d k : ℕ} (hdk : d < k) (A : Fin k → Fin d → ℂ) :
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ j, ∑ i, c i * A i j = 0 := by
  let f : (Fin k → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := fun c c' => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have existence_of_differentiable_determinant_function : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdk)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot existence_of_differentiable_determinant_function
  exact ⟨c, hc0, fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

private lemma orthogonality_implies_l2_inequality {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g r : X → ℂ} {K : ℝ} (hg : AEStronglyMeasurable g μ)
    (hr : AEStronglyMeasurable r μ) (h_le_add : ∀ᵐ x ∂μ, ‖g x‖ ≤ K) (h_all_in_k1 : ∀ᵐ x ∂μ, ‖r x‖ ≤ K)
    (h0 : ∫ x, g x * starRingEnd ℂ (r x) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x - r x‖ ^ 2) ∂μ := by
  have hK : ∀ᵐ x ∂μ, ‖g x‖ ≤ K ∧ ‖r x‖ ≤ K := h_le_add.and h_all_in_k1
  have image_preserves_family : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg.norm.pow 2) (K ^ 2) (h_le_add.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have ir : Integrable (fun x => ‖r x‖ ^ 2) μ :=
    Integrable.of_bound (hr.norm.pow 2) (K ^ 2) (h_all_in_k1.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have integrable_product : Integrable (fun x => g x * starRingEnd ℂ (r x)) μ :=
    Integrable.of_bound (hg.mul hr.star) (K * K) (hK.mono fun x hx => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul hx.1 hx.2 (norm_nonneg _) ((norm_nonneg _).trans hx.1))
  have existence_special_eigenvector : ∀ x, ‖g x - r x‖ ^ 2 = ‖g x‖ ^ 2 + ‖r x‖ ^ 2 - 2 * (g x * starRingEnd ℂ (r x)).re := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  have h_integrable_re : Integrable (fun x => (g x * starRingEnd ℂ (r x)).re) μ := integrable_product.re
  have hasFDeriv_re_of_hasDerivAt : ∫ x, (g x * starRingEnd ℂ (r x)).re ∂μ = 0 := by
    exact (integral_re integrable_product).trans (by rw [h0]; simp)
  have h_integrable_5 : Integrable (fun x => ‖g x - r x‖ ^ 2) μ := by
    simp_rw [existence_special_eigenvector]
    exact (image_preserves_family.add ir).sub (h_integrable_re.const_mul 2)
  have hint : ∫ x, ‖g x - r x‖ ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ + ∫ x, ‖r x‖ ^ 2 ∂μ := by
    have integrable_sum : Integrable (fun x => ‖g x‖ ^ 2 + ‖r x‖ ^ 2) μ := image_preserves_family.add ir
    simp_rw [existence_special_eigenvector]
    rw [integral_sub integrable_sum (h_integrable_re.const_mul 2), integral_add image_preserves_family ir, integral_const_mul, hasFDeriv_re_of_hasDerivAt]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal image_preserves_family (Eventually.of_forall fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal h_integrable_5 (Eventually.of_forall fun x => by positivity), hint]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun x => by positivity))

private lemma weighted_integral_expansion {B : Set (complex_vector_main_multivariable_approximation n)} {φ f : complex_vector_main_multivariable_approximation n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hf : AEMeasurable f (volume.restrict B)) (rational_in_zmultiples_implies_zero : ∀ ξ, 0 ≤ f ξ) :
    top_val B f φ = ∫⁻ ξ, ENNReal.ofReal (f ξ)
      ∂((volume.restrict B).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  have hd : AEMeasurable (fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) (volume.restrict B) :=
    (Real.measurable_exp.comp_aemeasurable hφ.neg).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd hf.ennreal_ofReal, top_val]
  refine lintegral_congr fun ξ => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (rational_in_zmultiples_implies_zero ξ), mul_comm]

private lemma finite_measure_exp_density {y : complex_vector_main_multivariable_approximation n} {r : ℝ} {φ : complex_vector_main_multivariable_approximation n → ℝ} {b : ℝ}
    (hφ : ∀ ξ ∈ ball y r, b ≤ φ ξ) :
    IsFiniteMeasure ((volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (-φ ξ)) ∂volume.restrict (ball y r)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-b)) ∂volume.restrict (ball y r) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ξ hξ => ?_))
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hφ ξ hξ)))
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma pairwise_disjoint_norm_identity {k : ℕ} (a : Fin k → ℂ) (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  by_cases hj : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := hj
    have hz : ∀ i, i ≠ j → a i = 0 := fun i hij => (h i j hij).resolve_right hj
    rw [Finset.sum_eq_single j (fun i _ hij => hz i hij) (by simp),
      Finset.sum_eq_single j (fun i _ hij => by simp [hz i hij]) (by simp)]
  · simp only [not_exists, not_not] at hj
    simp [hj]

private lemma weighted_integral_linear_combination {B : Set (complex_vector_main_multivariable_approximation n)} {k : ℕ} (f : Fin k → complex_vector_main_multivariable_approximation n → ℝ) (a : Fin k → ℝ) {φ : complex_vector_main_multivariable_approximation n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (ha : ∀ i, 0 ≤ a i) (rational_in_zmultiples_implies_zero : ∀ i ξ, 0 ≤ f i ξ)
    (hf : ∀ i, Continuous (f i)) :
    top_val B (fun ξ => ∑ i, a i * f i ξ) φ = ∑ i, ENNReal.ofReal (a i) * top_val B (f i) φ := by
  have he : AEMeasurable (fun ξ => Real.exp (-φ ξ)) (volume.restrict B) :=
    Real.measurable_exp.comp_aemeasurable hφ.neg
  unfold top_val
  have existence_special_eigenvector : ∀ ξ, ENNReal.ofReal ((∑ i, a i * f i ξ) * Real.exp (-φ ξ)) =
      ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (f i ξ * Real.exp (-φ ξ)) := by
    intro ξ
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (ha i) (rational_in_zmultiples_implies_zero i ξ)) (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (ha i)]
  simp_rw [existence_special_eigenvector]
  refine (lintegral_finsetSum' (f := fun i y => ENNReal.ofReal (a i) * ENNReal.ofReal (f i y * Real.exp (-φ y)))
    _ fun i _ => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact (((hf i).aemeasurable.mul he).ennreal_ofReal).const_mul _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma weighted_integral_disjoint_decomposition {B : Set (complex_vector_main_multivariable_approximation n)} {k : ℕ} {g : Fin k → complex_vector_main_multivariable_approximation n → ℂ} {φ : complex_vector_main_multivariable_approximation n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hg : ∀ i, compact_support_test_function B (g i))
    (hd : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) (c : Fin k → ℂ) :
    compact_support_test_function B (fun ξ => ∑ i, c i * g i ξ) ∧
    top_val B (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) φ = ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * top_val B (fun ξ => ‖g i ξ‖ ^ 2) φ ∧
    top_val B (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (fun z => ∑ i, c i * g i z) ξ (standard_basis_vector_main_multivariable_approximation j)) φ =
      ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * top_val B (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (g i) ξ (standard_basis_vector_main_multivariable_approximation j)) φ := by
  have hout : ∀ ξ i j, i ≠ j → ξ ∉ tsupport (g i) ∨ ξ ∉ tsupport (g j) := by
    intro ξ i j hij
    by_contra hc
    simp only [not_or, not_not] at hc
    exact Set.disjoint_left.mp (hd hij) hc.1 hc.2
  have hdiff : ∀ i ξ, DifferentiableAt ℝ (g i) ξ := fun i ξ =>
    ((hg i).1.differentiable (by simp)) ξ
  have h_deriv_sum : ∀ ξ v, complex_holomorphic_derivative (fun z => ∑ i, c i * g i z) ξ v = ∑ i, c i * complex_holomorphic_derivative (g i) ξ v := by
    intro ξ v
    have hf : fderiv ℝ (fun z => ∑ i, c i * g i z) ξ = ∑ i, c i • fderiv ℝ (g i) ξ := by
      rw [fderiv_fun_sum fun i _ => (hdiff i ξ).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hdiff i ξ) (c i)
    simp only [complex_holomorphic_derivative, hf, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h_deriv_zero_outside : ∀ i ξ v, ξ ∉ tsupport (g i) → complex_holomorphic_derivative (g i) ξ v = 0 := by
    intro i ξ v hξ
    simp [complex_holomorphic_derivative, fderiv_of_notMem_tsupport ℝ hξ]
  have hcont : ∀ i, Continuous (g i) := fun i => (hg i).1.continuous
  have h_continuous_at_2 : ∀ i v, Continuous fun ξ => complex_holomorphic_derivative (g i) ξ v := by
    intro i v
    have h1 : Continuous (fderiv ℝ (g i)) := (hg i).1.continuous_fderiv (by simp)
    unfold complex_holomorphic_derivative
    fun_prop
  have hsub : tsupport (fun ξ => ∑ i, c i * g i ξ) ⊆ ⋃ i, tsupport (g i) := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hg i).1
  · exact IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (hg i).2.1) (isClosed_tsupport _) hsub
  · exact hsub.trans (Set.iUnion_subset fun i => (hg i).2.2)
  · have h_sum_elim_eq : (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) = fun ξ => ∑ i, ‖c i‖ ^ 2 * ‖g i ξ‖ ^ 2 := by
      funext ξ
      rw [pairwise_disjoint_norm_identity]
      · simp [mul_pow]
      · intro i j hij
        rcases hout ξ i j hij with h | h
        · exact Or.inl (by simp [image_eq_zero_of_notMem_tsupport h])
        · exact Or.inr (by simp [image_eq_zero_of_notMem_tsupport h])
    rw [h_sum_elim_eq, weighted_integral_linear_combination _ _ hφ (fun i => sq_nonneg _) (fun i ξ => sq_nonneg _)
      (fun i => ((hcont i).norm.pow 2))]
  · have h_sum_elim_eq : (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (fun z => ∑ i, c i * g i z) ξ (standard_basis_vector_main_multivariable_approximation j)) =
        fun ξ => ∑ i, ‖c i‖ ^ 2 * squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (g i) ξ (standard_basis_vector_main_multivariable_approximation j) := by
      funext ξ
      simp only [squared_norm_sum_main_multivariable_approximation, h_deriv_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pairwise_disjoint_norm_identity]
      · simp [mul_pow]
      · intro i i' hii
        rcases hout ξ i i' hii with h | h
        · exact Or.inl (by simp [h_deriv_zero_outside i ξ _ h])
        · exact Or.inr (by simp [h_deriv_zero_outside i' ξ _ h])
    have derivation_valuation_transfer_from_hypotheses : ∀ i, Continuous fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (g i) ξ (standard_basis_vector_main_multivariable_approximation j) := fun i => by
      unfold squared_norm_sum_main_multivariable_approximation
      exact continuous_finsetSum _ fun j _ => (h_continuous_at_2 i _).norm.pow 2
    have quadratic_form_real_part_nonnegativity : ∀ i ξ, 0 ≤ squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (g i) ξ (standard_basis_vector_main_multivariable_approximation j) := fun i ξ => by
      unfold squared_norm_sum_main_multivariable_approximation
      positivity
    rw [h_sum_elim_eq, weighted_integral_linear_combination (fun i ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative (g i) ξ (standard_basis_vector_main_multivariable_approximation j)) (fun i => ‖c i‖ ^ 2) hφ
      (fun i => sq_nonneg _) quadratic_form_real_part_nonnegativity derivation_valuation_transfer_from_hypotheses]

theorem placeholder_prop_implication_chain_l : prop_implication_chain_l_main_multivariable_approximation := by
  intro hL hm_applied h_intro_var_8 hS h_charpoly_eval n Z w hn hw
  obtain ⟨a, ha⟩ := h_charpoly_eval n Z
  refine ⟨a, fun C => ?_⟩
  obtain ⟨U, t, y, hU, hy⟩ := nonempty_lift_construction hS Z
  obtain ⟨r, hr, b, c, hc, u_r_nonneg, hwr, commutator_in_r, hdr⟩ := local_weight_bound_and_finiteness hw hU hy
  obtain ⟨symmetric_block_matrix_construction, symmetric_block_result⟩ := ha U t y r hU u_r_nonneg
  obtain ⟨τ, hτ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_intro_var_8 n y r (fun ξ => w (ξ, t ξ)) (fun ξ => Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))
    log_one_plus_smooth (hm_applied n y r b c _ hn hr hc hwr commutator_in_r hdr) (C + 2 * symmetric_block_matrix_construction)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_ge_atTop 1] with m h_decomp_8 hm1
  obtain ⟨k, g, hk, hgt, hgd, hgm⟩ := h_decomp_8
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have result_component : 0 < τ * m := mul_pos hτ.1 hm
  set φ : complex_vector_main_multivariable_approximation n → ℝ := fun ξ => m * w (ξ, t ξ) + τ * m * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ) with hφ
  have approx_implies_eq : (m : ℝ) • ((fun ξ => w (ξ, t ξ)) + τ • fun ξ => Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) = φ := by
    funext ξ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hφ]; ring
  simp only [approx_implies_eq] at hgm
  have h_max_ideal_prop : AEMeasurable φ (volume.restrict (ball y r)) :=
    ((upper_semicontinuous_implies_aemeasurable isOpen_ball hwr.1).const_mul _).add
      (log_one_plus_smooth.continuous.aemeasurable.const_mul _)
  have h_orthogonality : ∀ ξ ∈ ball y r, -(m * b) ≤ φ ξ := by
    intro ξ hξ
    have h1 := (abs_le.mp (commutator_in_r ξ hξ)).1
    have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ τ * m * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ) := mul_nonneg result_component.le (Real.log_nonneg (by linarith))
    simp only [hφ]; nlinarith
  set μ := (volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ)) with hμ
  have : IsFiniteMeasure μ := finite_measure_exp_density h_orthogonality
  have hac : μ ≪ volume.restrict (ball y r) := withDensity_absolutelyContinuous _ _
  have hint : ∀ f : complex_vector_main_multivariable_approximation n → ℂ, ContinuousOn f (ball y r) → (∃ K, ∀ ξ ∈ ball y r, ‖f ξ‖ ≤ K) →
      Integrable f μ := by
    rintro f hf ⟨K, hK⟩
    exact Integrable.of_bound ((hf.aestronglyMeasurable measurableSet_ball).mono_ac hac) K
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball hK))
  have hball : ball y r ⊆ U := ball_subset_closedBall.trans u_r_nonneg
  have continuous_on_ball : ∀ h, Z.compatible_with_branches h → ContinuousOn (fun ξ => h (ξ, t ξ)) (ball y r) ∧
      ∃ K, ∀ ξ ∈ ball y r, ‖h (ξ, t ξ)‖ ≤ K := by
    intro h hh
    obtain ⟨K, hK⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn ((hh U t hU).continuousOn.mono u_r_nonneg)
    exact ⟨(hh U t hU).continuousOn.mono hball, K, fun ξ hξ => hK ξ (ball_subset_closedBall hξ)⟩
  have alg_elem_in_bot_over_alg_closed : ∀ i, Continuous (g i) := fun i => (hgt i).1.1.continuous
  have hgb : ∀ i, ∃ K, ∀ ξ, ‖g i ξ‖ ≤ K := fun i => (alg_elem_in_bot_over_alg_closed i).bounded_above_of_compact_support (hgt i).1.2.1
  set P : (complex_vector_main_multivariable_approximation n × ℂ → ℂ) → Prop := fun h => Z.compatible_with_branches h ∧
    Z.uniform_bounded_integral_estimate a (fun p => m * w p + τ * m * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) h with hP
  let res : (complex_vector_main_multivariable_approximation n × ℂ → ℂ) → (Z.cone_set → ℂ) := fun h p => h p
  have key : ∀ d < k, ∀ v : Fin d → (Z.cone_set → ℂ), (∀ j, v j ∈ res '' {h | P h}) →
      ∃ s ∈ res '' {h | P h}, s ∉ Submodule.span ℂ (range v) := by
    intro d hdk v boolean_component_weight
    choose h' hh' hv' using boolean_component_weight
    have H_product_rule : ∀ i j, Integrable (fun ξ => g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) μ := by
      intro i j
      obtain ⟨K1, hK1⟩ := hgb i
      obtain ⟨hcj, K2, hK2⟩ := continuous_on_ball (h' j) (hh' j).1
      refine hint _ ((alg_elem_in_bot_over_alg_closed i).continuousOn.mul (Complex.continuous_conj.comp_continuousOn hcj)) ⟨K1 * K2, ?_⟩
      intro ξ hξ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hK1 ξ) (hK2 ξ hξ) (norm_nonneg _) ((norm_nonneg _).trans (hK1 ξ))
    obtain ⟨cf, h_prod_min_pos, hcf⟩ := overdetermined_system_nontrivial_kernel hdk
      (fun i j => ∫ ξ, g i ξ * starRingEnd ℂ (h' j (ξ, t ξ)) ∂μ)
    obtain ⟨h_aeval_ne_zero, measurable_g, h_log_height_bound_6⟩ := weighted_integral_disjoint_decomposition h_max_ideal_prop (fun i => (hgt i).1) hgd cf
    set G : complex_vector_main_multivariable_approximation n → ℂ := fun ξ => ∑ i, cf i * g i ξ with hG
    obtain ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions, h_sqrt_pos, hest⟩ := symmetric_block_result (fun p => (m : ℝ) * w p) (τ * m) G
      (scaling_preserves_property_main_multivariable_approximation hL hw hm) result_component h_aeval_ne_zero
    refine ⟨res h0, ⟨h0, ⟨height_bound_with_discriminant_height_and_lattice_definitions, h_sqrt_pos⟩, rfl⟩, fun hmem => ?_⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    simp only [← hv'] at he
    have derivation_comb_zero : ∀ ξ ∈ ball y r, h0 (ξ, t ξ) = ∑ j, e j * h' j (ξ, t ξ) := by
      intro ξ hξ
      have hp : (ξ, t ξ) ∈ Z.cone_set := hU.2.2 ξ (hball hξ)
      have := congrFun he ⟨_, hp⟩
      simpa [res] using this.symm
    have h_trace_zero : ∫ ξ, G ξ * starRingEnd ℂ (h0 (ξ, t ξ)) ∂μ = 0 := by
      have hae : (fun ξ => G ξ * starRingEnd ℂ (h0 (ξ, t ξ))) =ᵐ[μ]
          fun ξ => ∑ j, starRingEnd ℂ (e j) * ∑ i, cf i * (g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) := by
        refine hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ => ?_)
        simp only [hG, derivation_comb_zero ξ hξ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ =>
        (integrable_finsetSum _ fun i _ => (H_product_rule i j).const_mul _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (H_product_rule i j).const_mul _]
      simp only [integral_const_mul]
      rw [hcf j, mul_zero]
    obtain ⟨h_taylor_error, K0, hK0⟩ := continuous_on_ball h0 height_bound_with_discriminant_height_and_lattice_definitions
    obtain ⟨axiom_prime_ideal_properties, hKG⟩ := h_aeval_ne_zero.1.continuous.bounded_above_of_compact_support h_aeval_ne_zero.2.1
    have orthogonality_l2 := orthogonality_implies_l2_inequality (μ := μ) (K := max axiom_prime_ideal_properties K0)
      h_aeval_ne_zero.1.continuous.aestronglyMeasurable ((h_taylor_error.aestronglyMeasurable measurableSet_ball).mono_ac hac)
      (Eventually.of_forall fun ξ => (hKG ξ).trans (le_max_left _ _))
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ =>
        (hK0 ξ hξ).trans (le_max_right _ _))) h_trace_zero
    have ae_measurable_g : AEMeasurable (fun ξ => ‖G ξ‖ ^ 2) (volume.restrict (ball y r)) :=
      (h_aeval_ne_zero.1.continuous.norm.pow 2).aemeasurable
    have h_top_val_bound : top_val (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≤
        top_val (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ := by
      rw [weighted_integral_expansion h_max_ideal_prop ae_measurable_g (fun _ => by positivity),
        weighted_integral_expansion h_max_ideal_prop (f := fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2)
          (((h_aeval_ne_zero.1.continuous.continuousOn.sub h_taylor_error).norm.pow 2).aestronglyMeasurable
            measurableSet_ball).aemeasurable (fun _ => by positivity)]
      exact orthogonality_l2
    have h_ennreal_top_val_bound : ENNReal.ofReal (τ * m) * top_val (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ ≤
        symmetric_block_matrix_construction * top_val (ball y r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative G ξ (standard_basis_vector_main_multivariable_approximation j)) φ := hest
    have hpk : ((C + 2 * symmetric_block_matrix_construction : NNReal) : ENNReal) * top_val (ball y r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative G ξ (standard_basis_vector_main_multivariable_approximation j)) φ ≤
        ENNReal.ofReal (τ * m) * top_val (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ := by
      rw [h_log_height_bound_6, measurable_g, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (τ * m))]
      exact mul_le_mul_of_nonneg_left (hgm i).le (by positivity)
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.mp h_prod_min_pos
    have h_sum_nonneg_2 : top_val (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ 0 := by
      rw [measurable_g]
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i0)))
      refine ENNReal.mul_pos (by simpa using kernel_preservation_bounded_height_polynomials_and_eigenform_exi) fun h => ?_
      have := (hgm i0)
      rw [h, mul_zero] at this
      exact (ENNReal.not_lt_zero this)
    have top_val_ne_top : top_val (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ ⊤ := by
      rw [weighted_integral_expansion h_max_ideal_prop ae_measurable_g (fun _ => by positivity)]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hKG ξ) 2)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    set x := ENNReal.ofReal (τ * m) * top_val (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ with hx
    have hx0 : x ≠ 0 := mul_ne_zero (by simpa using result_component) h_sum_nonneg_2
    have h_in_closure : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top top_val_ne_top
    have hchain : 2 * x ≤ x := by
      calc 2 * x ≤ 2 * (ENNReal.ofReal (τ * m) * top_val (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ) := by
            gcongr; exact mul_le_mul_of_nonneg_left h_top_val_bound (by positivity)
        _ ≤ 2 * (symmetric_block_matrix_construction * top_val (ball y r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative G ξ (standard_basis_vector_main_multivariable_approximation j)) φ) := by gcongr
        _ ≤ ((C + 2 * symmetric_block_matrix_construction : NNReal) : ENNReal) * top_val (ball y r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative G ξ (standard_basis_vector_main_multivariable_approximation j)) φ := by
            rw [← mul_assoc]; gcongr; push_cast; exact le_add_self
        _ ≤ x := hpk
    rw [two_mul] at hchain
    exact (not_le.mpr (ENNReal.lt_add_right h_in_closure hx0)) hchain
  obtain ⟨v, h_mem_set_4, h_val_le_one_4⟩ := linear_independent_extension_main_multivariable_approximation_2 (res '' {h | P h}) k key
  choose h hh hres using h_mem_set_4
  refine ⟨k, h, le_trans ?_ hk, fun i => hh i, fun cc hcc => ?_⟩
  · have : (0 : ℝ) ≤ τ * m ^ n := by have := hτ.1; positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add) this
  · have := Fintype.linearIndependent_iff.mp h_val_le_one_4 cc (by
      funext p
      simp only [← hres, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hcc p p.2)
    exact funext this

end bounded_height_framework.main_multivariable_approximation
