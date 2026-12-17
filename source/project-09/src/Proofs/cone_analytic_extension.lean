import Proofs.cone_analytic_jacobian
import Proofs.homogeneous_poly_analysis
import Proofs.independent_gradient_equations

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.cone_analytic_extension_2

variable {N n : ℕ}

theorem cone_analytic_extension (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} (V : Fin n → complex_vector_main_multivariable_approximation N)
    (hV : C.matrix_submodule_retraction y (Fin.cons y V)) : ∃ χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N, AnalyticAt ℂ χ 0 ∧
      analytic_jacobian_extension χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) := by
  classical
  obtain ⟨hy, h_good_limit_2, v_continuous_on⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := gradient_system_rank.local_independent_eqns_at_point C hy
  let g : Fin C.cone_dim → complex_vector_main_multivariable_approximation N := fun a => braid_vector (C.eqn (μ a)) y
  let F : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation C.cone_dim := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL h_indicator_sum using fun a => homogeneous_poly_analysis.mv_poly_eval_fderiv_is_dot_product (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (gradient_system_rank.surjective_of_independent_mul_vec_lin g hμ))
  let U : complex_vector_main_multivariable_approximation C.cone_dim →L[ℂ] complex_vector_main_multivariable_approximation N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [h_indicator_sum, Matrix.mulVec, U, g] using h
  let A : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have h_witness_37 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, braid_vector (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using h_good_limit_2 j.succ (μ a)
    simp [hA, map_sum, map_smul, h_indicator_sum, hT]
  let Φ' : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim →L[ℂ] complex_vector_main_multivariable_approximation N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim → complex_vector_main_multivariable_approximation N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have phi_zero : Φ 0 = y := by simp [Φ]
  let Λ : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim → complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [phi_zero]; exact hF
  have h_lambda1 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)
  have fiber_product_construction : (ContinuousLinearMap.fst ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) →L[ℂ] (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', h_witness_37, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) →L[ℂ] (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)) 0 := fiber_product_construction ▸ h_lambda1
  have pair_weight_measure_pos : F y = 0 := funext fun a => hy.2 (μ a)
  have h_norm_nonzero : Λ 0 = 0 := by simp [Λ, phi_zero, pair_weight_measure_pos]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) ∈ P.target := by
    simpa [h_norm_nonzero] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, h_norm_nonzero] using this
  have h_analytic_at_4 : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => homogeneous_poly_analysis.mv_poly_analytic _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using h_analytic_at_4
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N := fun t => Φ (P.symm (t, 0))
  have h_val_bound_3 : ((0 : complex_vector_main_multivariable_approximation n), (0 : complex_vector_main_multivariable_approximation C.cone_dim)) = 0 := rfl
  have opaque_X_property_from_group_data : Tendsto (fun t : complex_vector_main_multivariable_approximation n => (t, (0 : complex_vector_main_multivariable_approximation C.cone_dim))) (𝓝 0) (𝓝 0) := by
    rw [← h_val_bound_3]
    exact (continuous_id.prodMk (continuous_const (y := (0 : complex_vector_main_multivariable_approximation C.cone_dim)))).tendsto (0 : complex_vector_main_multivariable_approximation n)
  have h_analytic_at_7 : AnalyticAt ℂ (fun t : complex_vector_main_multivariable_approximation n => (t, (0 : complex_vector_main_multivariable_approximation C.cone_dim))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : complex_vector_main_multivariable_approximation n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : complex_vector_main_multivariable_approximation n => (t, (0 : complex_vector_main_multivariable_approximation C.cone_dim))) (x := 0) hsymm h_analytic_at_7
  have h_chi_2 : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have h_embed_exists : χ 0 = y := by
    show Φ (P.symm ((0 : complex_vector_main_multivariable_approximation n), (0 : complex_vector_main_multivariable_approximation C.cone_dim))) = y
    rw [Prod.mk_zero_zero, hP0, phi_zero]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) →L[ℂ] (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)) 0 := by
    have := hΛ.to_localInverse
    rw [h_norm_nonzero] at this
    exact this
  have h_finsupp_weight : HasFDerivAt (fun t : complex_vector_main_multivariable_approximation n => P.symm (t, 0))
      ((e.symm : (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) →L[ℂ] (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)).comp
        (ContinuousLinearMap.inl ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) →L[ℂ] (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim))
        ((ContinuousLinearMap.inl ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim)) 0) := hinv.hasFDerivAt
    h1.comp (0 : complex_vector_main_multivariable_approximation n) (ContinuousLinearMap.inl ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim) →L[ℂ] (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)).comp
      (ContinuousLinearMap.inl ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : complex_vector_main_multivariable_approximation n) h_finsupp_weight
  have h_sum_eq_5 : analytic_jacobian_extension χ 0 = Fin.cons y V := by
    unfold analytic_jacobian_extension
    rw [h_embed_exists, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, standard_basis_vector_main_multivariable_approximation, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), ((t, (0 : complex_vector_main_multivariable_approximation C.cone_dim)) ∈ P.target) :=
    opaque_X_property_from_group_data.eventually (P.open_target.mem_nhds ht)
  have h_normalized_ratio : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), F (χ t) = 0 := hT.mono fun t h_norm_sq_nonneg => by
    have := P.right_inv h_norm_sq_nonneg
    exact congrArg Prod.snd this
  have h_chi_ne_zero : Tendsto χ (𝓝 0) (𝓝 y) := h_embed_exists ▸ h_chi_2.continuousAt.tendsto
  have h_cone_admissibility : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), χ t ∈ C.cone_set :=
    ((h_chi_ne_zero.eventually hloc).and h_normalized_ratio).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => analytic_jacobian_extension χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [analytic_jacobian_extension] using h_chi_2.continuousAt
    · simpa [analytic_jacobian_extension] using h_chi_2.fderiv.continuousAt.clm_apply continuousAt_const
  have h_l_exists : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), LinearIndependent ℂ (analytic_jacobian_extension χ t) := by
    have h1 := hcont.tendsto
    rw [h_sum_eq_5] at h1
    exact h1.eventually v_continuous_on.eventually
  refine ⟨χ, h_chi_2, h_sum_eq_5, ?_⟩
  filter_upwards [h_cone_admissibility.eventually_nhds, h_chi_2.eventually_analyticAt, h_l_exists] with t ht hypotheses_imply_all_satisfying hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [analytic_jacobian_extension, Fin.cons_zero]
    rw [homogeneous_poly_analysis.euler_homogeneous_polynomial hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨h_proximity, h_null_space_bound, h_fderiv_3⟩ := homogeneous_poly_analysis.mv_poly_eval_fderiv_is_dot_product (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (h_proximity.comp (fderiv ℂ χ t)) t :=
      h_null_space_bound.hasFDerivAt.comp t hypotheses_imply_all_satisfying.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ => D (standard_basis_vector_main_multivariable_approximation i)) (h1.unique h2)
    simp only [analytic_jacobian_extension, Fin.cons_succ]
    rw [← h_fderiv_3]
    simpa using h3

end bounded_height_framework.main_multivariable_approximation.cone_analytic_extension_2
