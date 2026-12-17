import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma linear_map_matrix_entry_expansion_symmetric_matrix_foundation_3 (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (p q : n) : L M p q = ∑ i, ∑ j, M i j * L (single i j 1) p q := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma linear_map_preserves_analyticity (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {F : ℂ → Matrix n n ℂ} {t₀ : ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) t₀) (p q : n) :
    AnalyticAt ℂ (fun t => L (F t) p q) t₀ := by
  rw [show (fun t => L (F t) p q) = fun t => ∑ i, ∑ j, F t i j * L (single i j 1) p q from
    funext fun t => linear_map_matrix_entry_expansion_symmetric_matrix_foundation_3 L (F t) p q]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hF i j).mul analyticAt_const

private lemma linear_map_deriv_formula (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {F : ℂ → Matrix n n ℂ}
    {t : ℂ} (hF : ∀ i j, DifferentiableAt ℂ (fun s => F s i j) t) (p q : n) :
    deriv (fun s => L (F s) p q) t = L (matrix_fderiv ℂ F t 1) p q := by
  rw [show (fun s => L (F s) p q) = fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q from
    funext fun s => linear_map_matrix_entry_expansion_symmetric_matrix_foundation_3 L (F s) p q,
    linear_map_matrix_entry_expansion_symmetric_matrix_foundation_3 L (matrix_fderiv ℂ F t 1) p q]
  have h : HasDerivAt (fun s => ∑ i, ∑ j, F s i j * L (single i j 1) p q)
      (∑ i, ∑ j, deriv (fun s => F s i j) t * L (single i j 1) p q) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).hasDerivAt.mul_const _
  rw [h.deriv]
  rfl

private lemma conjugation_preserves_submodule_symmetric_matrix_foundation (extension_defect : beta_representation_prop) (threshold_bound_indexing_construction : derivation_integrality) (hB0 : e_base_sequence)
    {𝔥 V : Submodule ℂ (Matrix n n ℂ)} {b : Matrix n n ℂ}
    (hV : ∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) (hb : ∀ a ∈ 𝔥, a * b - b * a ∈ V)
    {C Ω : ℂ → Matrix n n ℂ} {T : Set ℂ} (h_is_open_t : IsOpen T) (h_continuous_4 : IsPreconnected T)
    (h0 : (0 : ℂ) ∈ T) (valuation_compat_2 : C 0 = 1) (hC : matrix_analytic_on ℂ C T) (differentiability_of_matrix_determinant : ∀ t ∈ T, (C t).det ≠ 0)
    (sym_implies : ∀ t ∈ T, Ω t ∈ 𝔥) (h_analytic_at_zero_3 : ∀ i j, AnalyticAt ℂ (fun t => Ω t i j) 0)
    (hd : ∀ t ∈ T, matrix_fderiv ℂ C t 1 = Ω t * C t) :
    ∀ t ∈ T, C t * b * (C t)⁻¹ - b ∈ V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  obtain ⟨π, hπ⟩ : ∃ π : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, π = W.projection V hW.symm := ⟨_, rfl⟩
  have pi_ne_zero_2 : ∀ x, π x = 0 ↔ x ∈ V := fun x => by
    rw [hπ]; exact Submodule.projection_apply_eq_zero_iff _
  have h_norm_le_add : ∀ x, x - π x ∈ V := fun x => by
    rw [hπ]; exact Submodule.sub_projection_mem _ x
  have H_product_rule := (extension_defect ℂ ℂ T).1
  have h_coeff_bound_12 : matrix_analytic_on ℂ (fun t => (C t)⁻¹) T := ((extension_defect ℂ ℂ T).2.2 n C hC).2.2 differentiability_of_matrix_determinant
  have hbc : matrix_analytic_on ℂ (fun _ : ℂ => b) T := fun _ _ _ _ => analyticAt_const
  have range_bdd_above : matrix_analytic_on ℂ (fun t => C t * b) T := (H_product_rule n n n C (fun _ => b) hC hbc).1
  have hP : matrix_analytic_on ℂ (fun t => C t * b * (C t)⁻¹) T :=
    (H_product_rule n n n (fun t => C t * b) (fun t => (C t)⁻¹) range_bdd_above h_coeff_bound_12).1
  have hz : ∀ i j, AnalyticOnNhd ℂ (fun t => (C t * b * (C t)⁻¹ - b) i j) T :=
    fun i j => (hP i j).sub analyticOnNhd_const
  have det_nonzero : ∀ t ∈ T, matrix_fderiv ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 =
      Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t := by
    intro t ht
    have h_c_le_t : matrix_analytic_on ℂ C {t} := fun i j => (hC i j).mono (Set.singleton_subset_iff.2 ht)
    have hinv := (threshold_bound_indexing_construction ℂ ℂ n C t 1 h_c_le_t (differentiability_of_matrix_determinant t ht)).1
    have intro_hypothesis_8 : C t * (C t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (differentiability_of_matrix_determinant t ht))
    have e1 : matrix_fderiv ℂ (fun s => C s * b * (C s)⁻¹ - b) t 1 = matrix_fderiv ℂ (fun s => C s * b * (C s)⁻¹) t 1 := by
      ext i j; simp [matrix_fderiv]
    have hconst : matrix_fderiv ℂ (fun _ : ℂ => b) t 1 = 0 := by ext i j; simp [matrix_fderiv]
    rw [e1, (H_product_rule n n n _ _ range_bdd_above h_coeff_bound_12).2 t ht 1, (H_product_rule n n n C (fun _ => b) hC hbc).2 t ht 1,
      hconst, hinv, hd t ht]
    calc _ = Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t * (C t * (C t)⁻¹) := by
          noncomm_ring
      _ = _ := by rw [intro_hypothesis_8, mul_one]
  have h_basis_4 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k : n × n,
      deriv (fun s => π (C s * b * (C s)⁻¹ - b) k.1 k.2) t =
        ∑ l : n × n, π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2 *
          π (C t * b * (C t)⁻¹ - b) l.1 l.2 := by
    filter_upwards [h_is_open_t.mem_nhds h0] with t ht k
    rw [linear_map_deriv_formula π (fun i j => (hz i j t ht).differentiableAt) k.1 k.2, det_nonzero t ht]
    obtain ⟨Y, hY⟩ : ∃ Y, π (C t * b * (C t)⁻¹ - b) = Y := ⟨_, rfl⟩
    rw [hY]
    have hdiff : π (Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t) =
        π (Ω t * Y - Y * Ω t) := by
      rw [← sub_eq_zero, ← map_sub, pi_ne_zero_2]
      have e : Ω t * (C t * b * (C t)⁻¹) - C t * b * (C t)⁻¹ * Ω t - (Ω t * Y - Y * Ω t) =
          (Ω t * b - b * Ω t) + (Ω t * (C t * b * (C t)⁻¹ - b - Y) -
            (C t * b * (C t)⁻¹ - b - Y) * Ω t) := by
        noncomm_ring
      rw [e]
      exact V.add_mem (hb _ (sym_implies t ht)) (hV _ (sym_implies t ht) _ (hY ▸ h_norm_le_add _))
    rw [hdiff]
    have hL := linear_map_matrix_entry_expansion_symmetric_matrix_foundation_3
      (π ∘ₗ (LinearMap.mulLeft ℂ (Ω t) - LinearMap.mulRight ℂ (Ω t))) Y k.1 k.2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hL
    rw [hL, Fintype.sum_prod_type' (fun i j => π (Ω t * single i j 1 - single i j 1 * Ω t) k.1 k.2 * Y i j)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have analytic_at_all : ∀ k l : n × n, AnalyticAt ℂ
      (fun t => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0 := by
    intro k l
    have h := linear_map_preserves_analyticity
      (π ∘ₗ (LinearMap.mulRight ℂ (single l.1 l.2 (1 : ℂ)) - LinearMap.mulLeft ℂ (single l.1 l.2 1)))
      h_analytic_at_zero_3 k.1 k.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
  have h_analytic : (fun k : n × n => π (C 0 * b * (C 0)⁻¹ - b) k.1 k.2) = 0 := by
    funext k; simp [valuation_compat_2]
  have homogeneous_form_eval_diophantine_approximation_main_2 := hB0 (n × n) (fun t k => π (C t * b * (C t)⁻¹ - b) k.1 k.2)
    (fun t k l => π (Ω t * single l.1 l.2 1 - single l.1 l.2 1 * Ω t) k.1 k.2) 0
    (fun k => linear_map_preserves_analyticity π (fun i j => hz i j 0 h0) k.1 k.2) analytic_at_all h_basis_4 h_analytic
  intro t ht
  rw [← pi_ne_zero_2]
  ext p q
  have hk := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun s => π (C s * b * (C s)⁻¹ - b) p q)
    (fun s hs => linear_map_preserves_analyticity π (fun i j => hz i j s hs) p q) h_continuous_4 h0
    (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => congrFun hs (p, q)) ht
  exact hk

end

theorem matrix_lie_algebra_extended_result : matrix_lie_algebra_extended_prop := by
  intro extension_defect threshold_bound_indexing_construction hB0 norm_is_seminorm_3 d n _ _ _ _ c D 𝔥 d_def_2 hdc_2 hc differentiability_of_matrix_determinant hom hw1 w hw
  obtain ⟨w_of_EE_identity, period_col_prop, hc1⟩ := hw1
  refine ⟨differentiability_of_matrix_determinant w hw, fun V b hV hb => ?_⟩
  show c w * b * (c w)⁻¹ - b ∈ V
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → d → ℂ, ℓ = fun t => w_of_EE_identity + t • (w - w_of_EE_identity) := ⟨_, rfl⟩
  have h_scaled_bound : ∀ t i, ℓ t i = w_of_EE_identity i + t * (w i - w_of_EE_identity i) := fun t i => by simp [hℓ]
  have h_analytic_at_11 : ∀ t, AnalyticAt ℂ ℓ t := by
    intro t; rw [hℓ]; fun_prop
  have h_continuous : Continuous ℓ := by rw [hℓ]; fun_prop
  have nonneg_l : ℓ 0 = w_of_EE_identity := by simp [hℓ]
  have h_one_le_l : ℓ 1 = w := by simp [hℓ]
  have homogeneous_poly_deriv_at_zero : ∀ t i, deriv (fun s => ℓ s i) t = w i - w_of_EE_identity i := by
    intro t i
    have h := ((hasDerivAt_id t).mul_const (w i - w_of_EE_identity i)).const_add (w_of_EE_identity i)
    simp only [id, one_mul] at h
    rw [show (fun s => ℓ s i) = fun s => w_of_EE_identity i + s * (w i - w_of_EE_identity i) from funext fun s => h_scaled_bound s i]
    exact h.deriv
  have valuation_subring_integral : (0 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, nonneg_l]; exact period_col_prop
  have analytic_approx_3 : (1 : ℂ) ∈ ℓ ⁻¹' D := by rw [Set.mem_preimage, h_one_le_l]; exact hw
  have h_continuous_4 : Convex ℝ (ℓ ⁻¹' D) := by
    intro x hx y hy a e ha he hae
    have hmem := hdc_2 hx hy ha he hae
    have ae_prod_measure : (a : ℂ) + e = 1 := by exact_mod_cast hae
    show ℓ (a • x + e • y) ∈ D
    convert hmem using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, h_scaled_bound, Complex.real_smul]
    linear_combination (-(w_of_EE_identity i)) * ae_prod_measure
  have hC : matrix_analytic_on ℂ (fun t => c (ℓ t)) (ℓ ⁻¹' D) := fun i j t ht => (hc i j (ℓ t) ht).comp (h_analytic_at_11 t)
  obtain ⟨obtain_determinant, -, hchain⟩ := norm_is_seminorm_3 d n c D d_def_2 hc differentiability_of_matrix_determinant
  have sym_implies : ∀ t ∈ ℓ ⁻¹' D, ∑ i, (w i - w_of_EE_identity i) • alternating_bilinear_form_siegel_parabolic_covering c i (ℓ t) ∈ 𝔥 := fun t ht =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hom _ ht i)
  have h_analytic_at_zero_3 : ∀ p q, AnalyticAt ℂ (fun t => (∑ i, (w i - w_of_EE_identity i) • alternating_bilinear_form_siegel_parabolic_covering c i (ℓ t)) p q) 0 := by
    intro p q
    rw [show (fun t => (∑ i, (w i - w_of_EE_identity i) • alternating_bilinear_form_siegel_parabolic_covering c i (ℓ t)) p q) =
        fun t => ∑ i, (w i - w_of_EE_identity i) * alternating_bilinear_form_siegel_parabolic_covering c i (ℓ t) p q from
      funext fun t => by simp [Matrix.sum_apply]]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((obtain_determinant i p q (ℓ 0) valuation_subring_integral).comp (h_analytic_at_11 0))
  have hd : ∀ t ∈ ℓ ⁻¹' D, matrix_fderiv ℂ (fun t => c (ℓ t)) t 1 =
      (∑ i, (w i - w_of_EE_identity i) • alternating_bilinear_form_siegel_parabolic_covering c i (ℓ t)) * c (ℓ t) := by
    intro t ht
    rw [hchain ℓ t (h_analytic_at_11 t) ht]
    simp only [homogeneous_poly_deriv_at_zero]
  have key := conjugation_preserves_submodule_symmetric_matrix_foundation extension_defect threshold_bound_indexing_construction hB0 hV hb (d_def_2.preimage h_continuous)
    h_continuous_4.isPreconnected valuation_subring_integral (by rw [nonneg_l]; exact hc1) hC (fun t ht => differentiability_of_matrix_determinant _ ht) sym_implies h_analytic_at_zero_3 hd 1 analytic_approx_3
  rwa [h_one_le_l] at key

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
