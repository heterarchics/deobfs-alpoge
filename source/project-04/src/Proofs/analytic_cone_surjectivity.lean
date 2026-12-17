import Proofs.cone_analytic_jacobian
import Proofs.homogeneous_poly_analysis

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.analytic_cone_surjectivity

variable {N n : ℕ}

private lemma surjective_mul_vec_lin_of_linear_independent {k : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma mv_poly_eval_has_strict_fderiv_surjective_mul_vec_lin_of_linear_independent_group {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    HasStrictFDerivAt (fun z : complex_vector_main_multivariable_approximation N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => braid_vector (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, h_fderiv_dot⟩ := homogeneous_poly_analysis.mv_poly_eval_fderiv_is_dot_product (P a) y
  convert hL using 1
  ext v
  simp [h_fderiv_dot, Matrix.mulVec]

private lemma cone_fderiv_bound (C : Cone N n) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t₀ : complex_vector_main_multivariable_approximation n)
    (hfr : C.matrix_submodule_retraction (χ t₀) (analytic_jacobian_extension χ t₀)) (dt : complex_vector_main_multivariable_approximation n) : C.busemann_retraction_structure (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • pigeonhole_large_coordinate i := by
    ext l
    simp [pigeonhole_large_coordinate, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [analytic_jacobian_extension, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem analytic_cone_local_surjectivity (C : Cone N n) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (t₀ : complex_vector_main_multivariable_approximation n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.cone_set] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.matrix_submodule_retraction (χ t₀) (analytic_jacobian_extension χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.cone_set := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.cone_dim) (Fin N) ℂ := Matrix.of fun a => braid_vector (C.eqn (μ a)) (χ t₀)
  let F : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation C.cone_dim := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have h_exists_f : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    mv_poly_eval_has_strict_fderiv_surjective_mul_vec_lin_of_linear_independent_group _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjective_mul_vec_lin_of_linear_independent _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have retraction_mul_vec_zero : ∀ v, C.busemann_retraction_structure (χ t₀) v → G.mulVec v = 0 := fun v fatou_component => funext fun a => fatou_component (μ a)
  have specialization_transfer_preservation_polynomial_evaluation_and_n : C.busemann_retraction_structure (χ t₀) (χ t₀) := by simpa [analytic_jacobian_extension] using hfr.2.1 0
  have hdt : ∀ dt : complex_vector_main_multivariable_approximation n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (pigeonhole_large_coordinate i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • pigeonhole_large_coordinate i by ext l; simp [pigeonhole_large_coordinate, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim
  let proj_fst : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation C.cone_dim)
  let lifting_map_2 : E →L[ℂ] complex_vector_main_multivariable_approximation n :=
    (ContinuousLinearMap.fst ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let lifting_map : E →L[ℂ] complex_vector_main_multivariable_approximation C.cone_dim :=
    (ContinuousLinearMap.snd ℂ (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation C.cone_dim)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : complex_vector_main_multivariable_approximation C.cone_dim →L[ℂ] complex_vector_main_multivariable_approximation N := LinearMap.toContinuousLinearMap U
  let Θ : E → complex_vector_main_multivariable_approximation N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let tiling_type : E →L[ℂ] complex_vector_main_multivariable_approximation N := (fderiv ℂ χ t₀).comp lifting_map_2 + proj_fst.smulRight (χ t₀) + U'.comp lifting_map
  have hΘ : HasStrictFDerivAt Θ tiling_type p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp lifting_map_2) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ lifting_map_2.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (proj_fst p₀ • (fderiv ℂ χ t₀).comp lifting_map_2 + proj_fst.smulRight (χ p₀.2.1) + U'.comp lifting_map) p₀ :=
      (proj_fst.hasStrictFDerivAt.fun_smul h2).add (U'.comp lifting_map).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show proj_fst p₀ = 1 from rfl, one_smul]
  have all_places_positive : ∀ derivation_lift_to_poly dt derivation_integer_multiple, tiling_type (derivation_lift_to_poly, dt, derivation_integer_multiple) = fderiv ℂ χ t₀ dt + derivation_lift_to_poly • χ t₀ + U derivation_integer_multiple := by
    intro derivation_lift_to_poly dt derivation_integer_multiple
    simp only [tiling_type, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have mul_vec_downward : ∀ derivation_lift_to_poly dt derivation_integer_multiple, G.mulVec (tiling_type (derivation_lift_to_poly, dt, derivation_integer_multiple)) = derivation_integer_multiple := by
    intro derivation_lift_to_poly dt derivation_integer_multiple
    rw [all_places_positive, Matrix.mulVec_add, Matrix.mulVec_add, retraction_mul_vec_zero _ (cone_fderiv_bound C χ t₀ hfr dt),
      Matrix.mulVec_smul, retraction_mul_vec_zero _ specialization_transfer_preservation_polynomial_evaluation_and_n, hGU]
    simp
  have hinj : Function.Injective tiling_type := by
    refine (injective_iff_map_eq_zero tiling_type).2 ?_
    rintro ⟨derivation_lift_to_poly, dt, derivation_integer_multiple⟩ h
    have hw : derivation_integer_multiple = 0 := by rw [← mul_vec_downward derivation_lift_to_poly dt derivation_integer_multiple, h, Matrix.mulVec_zero]
    subst hw
    rw [all_places_positive, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons derivation_lift_to_poly dt : Fin (n + 1) → ℂ) i • analytic_jacobian_extension χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [analytic_jacobian_extension, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : derivation_lift_to_poly = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (complex_vector_main_multivariable_approximation N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] complex_vector_main_multivariable_approximation N :=
    (LinearMap.linearEquivOfInjective (tiling_type : E →ₗ[ℂ] complex_vector_main_multivariable_approximation N) hinj hdim).toContinuousLinearEquiv
  have mul_le_mul_scaled : HasStrictFDerivAt Θ (e : E →L[ℂ] complex_vector_main_multivariable_approximation N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have theta_eq_chi : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have height_invariance_under_field_embedding : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := theta_eq_chi ▸ mul_le_mul_scaled.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have h_strict_fderiv : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [theta_eq_chi]; exact h_exists_f
    have h := proj_fst.hasStrictFDerivAt.prodMk (lifting_map_2.hasStrictFDerivAt.prodMk (h_strict_fderiv.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨derivation_lift_to_poly, dt, derivation_integer_multiple⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, mul_vec_downward]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := lifting_map_2.continuous.tendsto p₀
  have cone_satisfaction : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.cone_set :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 cone_satisfaction
  have h_zero_locus_prop : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := height_invariance_under_field_embedding ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h_zero_locus_prop] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, h_local_bound_6, h_trdeg_bound⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have lambda_w_eq_zero : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [homogeneous_poly_analysis.eval_smul_homogeneous_height_chain_conjectures hd, h_trdeg_bound.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' lambda_w_eq_zero
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, h_local_bound_6, c, by simp [Θ]⟩

end bounded_height_framework.main_multivariable_approximation.analytic_cone_surjectivity
