import Proofs.scaling_decomposition_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index matrix_inverse_data shift_le_out submodule_extension_structure nonvanishing_existence valuation_uniqueness_implies_alpha_existence)
open Filter Topology Complex almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {M p j : ℕ} {c y : vec_2 D.n ℝ} {V : ValuationSubring ℂ} {ξ : vec_2 D.n ℂ}

theorem pm_involution_and_idempotent (h : y ∈ D.X) : D.pm y * D.embed_right_real y = -I • D.pm y ∧ D.pm y * D.pm y = D.pm y := by
  have a : D.pm y * D.embed_right_real y = -I • D.pm y := by
    rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, ← sq, show D.embed_right_real y ^ (2 + 1) = -D.embed_right_real y from ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ h)]
    match_scalars <;> ring_nf
    simp; norm_num
  refine ⟨a, ?_⟩
  nth_rw 2 [data_bundle_almost_complex_lattice_automorphic.pm]
  rw [mul_smul_comm, mul_sub, mul_smul_comm, sq, ← mul_assoc, a, smul_mul_assoc, a]
  match_scalars; ring_nf; simp
theorem vanishing_on_secant {f : T.R} (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : D.smooth_decay_condition fun y => T.ev (o.sec y) f :=
  let ⟨_, a, b⟩ := T.cocycle_ray_open f
  let ⟨M, M0, h⟩ := (o.op _).1 a
  ((o.theta_specialization M j _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ k e => b a (h a γ k e)⟩, by simp⟩).1.1
theorem deriv_vanishes_on_generated (u0 : upper_sub) (G : hypothesis_structure_nonzero_weights m V p) {a I} (k : a ∈ m.χ) {γ : ℂ → T.X} (u : T.ev (γ 0) (h_lift_zmod m a I) ≠ 0)
    (h : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (z : ∀ b, deriv (fun s => T.ev (γ s) (m.z (I b))) 0 = 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = 0 := by
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev (γ 0) : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g)]) (fun f g => by
      show deriv _ _ = T.ev (γ 0) f * deriv _ _ + T.ev (γ 0) g * deriv _ _
      simp only [map_mul, deriv_fun_mul (d f) (d g)]; ring)
    (fun a => show deriv _ _ = 0 by simp only [AlgHom.commutes, deriv_const]) z f
  exact (mul_eq_zero.1 z).resolve_left fun t => u (pow_eq_zero_iff'.1 ((map_pow (T.ev (γ 0)) _ N).symm.trans t)).1
theorem deriv_coefficient_vanishing (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (is : Is o 1 C M m) {w} (a : D.is_good_embedding_p_adic_galois_framework w) {γ : ℂ → T.X} (e : ∀ᶠ t in 𝓝 0, o.pr (γ t) = w t)
    (h : ∀ i, HasDerivAt (fun s => T.ev (γ s) (m.z i)) 0 0) (i) : deriv (fun t => D.co D.y₀ (w t) i) 0 = 0 := by
  obtain ⟨n, ε, v, -⟩ := is.deriv_coefficient_vanishing
  have B := (C.base M M0 block_matrix_type).1
  obtain ⟨i₀, i0⟩ := zeta_one_nonzero m (γ 0)
  have d := fun k => (differentiable_composition_ball (B.jet_implies k).1 a.2.1 (perturbed_co_factorization a)).hasDerivAt
  simp only [show ∀ y, transpose_2 (D' := D) 1 y = y from fun y => (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y), Fin.prod_univ_succ] at v
  have z : C.θ M (w 0) (ε i₀ 0) ≠ 0 := let ⟨_, v⟩ := v (γ 0); e.self_of_nhds ▸ left_ne_zero_of_mul (right_ne_zero_of_mul (v i₀ ▸ i0))
  refine B.derivative_injectivity w a (deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 / C.θ M (w 0) (ε i₀ 0)) (fun k => ?_) i
  have q : (fun s => T.ev (γ s) (m.z i₀) * C.θ M (w s) k) =ᶠ[𝓝 0]
      fun s => T.ev (γ s) (m.z (ε.symm (Fin.cons k (Fin.tail (ε i₀))))) * C.θ M (w s) (ε i₀ 0) := e.mono fun s e => by
    obtain ⟨u, v⟩ := v (γ s)
    simp only [v, e, ε.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
  have q0 := q.self_of_nhds
  have := ((h i₀).fun_mul (d k)).unique (((h _).fun_mul (d _)).congr_of_eventuallyEq q)
  rw [div_mul_eq_mul_div, eq_div_iff z]
  refine mul_left_cancel₀ i0 ?_
  linear_combination C.θ M (w 0) (ε i₀ 0) * this - deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 * q0
variable (ch : N.arc_relation_property) (property_N : N.structural_axioms)
include ch property_N
theorem complex_field_extension_element_property (h : y ∈ D.X) (k : c ∈ D.X) : N.is_good_transform D (D.e2 (D.co y c)) := (property_N D).1 _ (((property_N D).2.2 _ h).2.1 _ (((ch D).1 _ h).2 c k).1)
theorem p_adic_lift_bound (galois_span : N.spectral_data_statement) {y₁ y₂} (h₁ : y₁ ∈ D.X) (h₂ : y₂ ∈ D.X) (h : c ∈ D.X) : ∃ Ψ : vec_2 D.n ℂ → vec_2 D.n ℂ, ∀ᶠ ξ in 𝓝 (D.co y₁ c),
    DifferentiableAt ℂ Ψ ξ ∧ ∀ x ∈ D.X, D.co y₁ x = ξ → D.co y₂ x = Ψ ξ := by
  have k := ((ch D).1 _ h₁).2
  have u := fun x => complex_field_extension_element_property ch property_N (c := x) h₁
  obtain ⟨Φ, analytic, -, ev⟩ := galois_span D _ h₂ _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := parabolic_automorphism_structure.action_preserves_membership (u _ h).2 i
  generalize (D.e2 (D.co y₁ c))⁻¹ = B at i i'
  have d : Differentiable ℂ fun ξ i j => (D.e2 ξ * B) i j := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine ⟨Φ ∘ fun ξ i j => (D.e2 ξ * B) i j, ((d.continuous.tendsto _).eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i)
    (analytic.eventually_analyticAt.and (ev _ self_mem_nhdsWithin)))).mono fun ξ e => ⟨e.1.differentiableAt.comp ξ (d ξ), ?_⟩⟩
  rintro x b rfl
  have g : N.is_good_transform D (D.e2 (D.co y₁ x) * B) := ⟨det_mul _ B ▸ (u _ b).1.mul (isUnit_det_of_left_inverse i), parabolic_automorphism_structure.mul (u _ b).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e.2 g
  exact (congrArg _ ((((property_N D).2.2 _ h).2.2.2 _ y g e1).1 x (((((property_N D).2.2 _ h₁).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ b).2.1)))).trans e2
theorem row_update_single (galois_span : N.spectral_data_statement) (h : c ∈ D.X) : ∃ Λ : vec_2 D.n ℂ →L[ℂ] vec_2 D.n ℂ, ∀ ξ, D.pm c *ᵥ ξ = ξ → ξ ≠ 0 → Λ ξ ≠ 0 ∧ ∃ (r : ℂ) (w : _), r ≠ 0 ∧ D.is_good_embedding_p_adic_galois_framework w ∧
    w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, D.co c (w t) = (t * r) • ξ) ∧ HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have c0 : D.co c c = 0 := by simp [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_self_zero]
  obtain ⟨Ψ, a⟩ := p_adic_lift_bound ch property_N galois_span h m0 h
  obtain ⟨ker_cod_restrict, a'⟩ := p_adic_lift_bound ch property_N galois_span m0 h h
  have k := ((ch D).1 _ h).2
  have n := (k c h).2.2.2 _ self_mem_nhdsWithin
  rw [c0] at a n
  refine ⟨fderiv ℂ Ψ 0, fun ξ e z => ?_⟩
  have l : Tendsto (fun t : ℂ => t • ξ) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ ξ)
  obtain ⟨r, height_zero_real, b⟩ := Metric.eventually_nhds_iff_ball.1 ((l.eventually a).and ((tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun t =>
    show D.pm c *ᵥ t • ξ = t • ξ by rw [mulVec_smul, e]⟩).eventually n))
  replace b := fun t (u : t ∈ Metric.ball (0 : ℂ) 1) => b (t * r) (by simpa [abs_of_pos height_zero_real, height_zero_real] using u)
  choose! w w_of_EE_identity w_of_WEx_identity using fun t u => (b t u).2
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have r1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 height_zero_real.ne'
  have w_is_grade_zero : w 0 = c := (((property_N D).2.2 _ h).2.2.2 _ c (complex_field_extension_element_property ch property_N h h) (k c h).2.1).1 _ (by
    rw [c0.trans ((w_of_WEx_identity 0 o).trans (by simp)).symm]; exact (k _ (w_of_EE_identity 0 o)).2.1)
  have s : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (t * r) • ξ) ((r : ℂ) • ξ) t := fun t => (hasDerivAt_mul_const (r : ℂ)).smul_const ξ
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (w t) = Ψ ((t * r) • ξ) := fun t u => (b t u).1.2 _ (w_of_EE_identity t u) (w_of_WEx_identity t u)
  have d : HasDerivAt (fun t => D.co D.y₀ (w t)) ((r : ℂ) • fderiv ℂ Ψ 0 ξ) 0 := by
    simpa using ((b 0 o).1.1.hasFDerivAt.comp_hasDerivAt 0 (s 0)).congr_of_eventuallyEq (mem_of_superset B q)
  refine ⟨fun t => smul_ne_zero r1 z ?_, r, w, r1, ⟨differentiableOn_pi.1 fun t u =>
    (((b t u).1.1.comp t (s t).differentiableAt).differentiableWithinAt).congr q (q t u), w_of_EE_identity, 1 / 2, by norm_num, fun t =>
    smul_ne_zero (mul_ne_zero (by norm_num) r1) z ((w_of_WEx_identity (1 / 2) (by norm_num)).symm.trans (by rw [t, w_is_grade_zero, c0]))⟩, w_is_grade_zero, w_of_WEx_identity, d⟩
  rw [← w_is_grade_zero] at a'
  refine ((s 0).unique ((a'.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq ?_)).trans (by simp [t])
  filter_upwards [d.continuousAt.tendsto.eventually a', B] with t u v
  exact (w_of_WEx_identity t v).symm.trans (w_is_grade_zero ▸ u.2 _ (w_of_EE_identity t v) rfl)

theorem lie_algebra_span_covering_property (galois_span : N.spectral_data_statement) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (implies_prop_c_from : measurable_bounded_measurable_bounded_integrability.prime_valuation_condition_subgroup_valuation_equivalence) (u0 : upper_sub) : span_covers_top_property := by
  intro D C M T o m M0 block_matrix_type is c 𝔱 f_preserves_bound a k J u
  have h := f_preserves_bound.1.1
  obtain ⟨p, V, G, -⟩ := finite_index_inter_nonempty (implies_prop_c_from T m o.can.1) (implies_prop_c_from T m o.can.1)
  obtain ⟨Λ, hΛ⟩ := row_update_single ch property_N galois_span h
  choose φ eval_alg_hom alg_hom_def using fun i => vanishing_on_secant (o := o) (m.integer_matrix_one i)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  obtain ⟨d, hd⟩ : ∃ d : vec_2 D.n ℂ →ₗ[ℂ] Fin (T.n + 1) → ℂ, ∀ w (r : ℂ) ξ, D.is_good_embedding_p_adic_galois_framework w → w 0 = c → HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 →
      ∀ b, HasDerivAt (fun t => T.ev (o.sec (w t)) (m.z (J b))) (r * d ξ b) 0 :=
    ⟨LinearMap.pi fun b => (fderivWithin ℂ (φ (J b)) (D.co D.y₀ '' D.X) (D.co D.y₀ c)).toLinearMap ∘ₗ Λ.toLinearMap, by
      rintro w r ξ a rfl e b
      simpa using (((eval_alg_hom (J b) _ ⟨_, h, rfl⟩).hasFDerivWithinAt.comp_hasDerivWithinAt 0 (e.hasDerivWithinAt (s := Metric.ball 0 1)) fun t u =>
        Set.mem_image_of_mem _ (a.2.1 t u)).hasDerivAt B).congr_of_eventuallyEq (mem_of_superset B fun t u => alg_hom_def _ _ (a.2.1 t u))⟩
  have pp : ∀ η, D.pm c *ᵥ D.pm c *ᵥ η = D.pm c *ᵥ η := fun η => by rw [mulVec_mulVec, (pm_involution_and_idempotent h).2]
  generalize hW : Submodule.span ℂ (⋃ U, ⋃ _ : good_submodule_condition c 𝔱 U, boolean_formula c o m J U) = W
  have ax_schining_main : ∀ U, good_submodule_condition c 𝔱 U → ∀ ξ ∈ boolean_formula c o m J U, ξ ∈ W := fun U k ξ e => hW ▸ Submodule.subset_span (Set.mem_iUnion₂.2 ⟨U, k, e⟩)
  have matrix_determinant_diophantine_approximation : ∀ x, d (D.pm c *ᵥ unit_conjugate (ad D.L ℝ c *ᵥ x)) ∈ W := fun x => f_preserves_bound.2.2.trans (iSup₂_le (a := (W.restrictScalars ℝ).comap
      ((d ∘ₗ (D.pm c).mulVecLin).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _)) fun U k x b => show d (D.pm c *ᵥ unit_conjugate x) ∈ W by
    by_cases z : D.pm c *ᵥ unit_conjugate x = 0
    · rw [z, map_zero]; exact zero_mem _
    obtain ⟨-, r, w, height_zero_real, a, w_is_grade_zero, e, e'⟩ := hΛ _ (pp _) z
    have s : ∀ x ∈ real_span_lie U, unit_conjugate x ∈ cons_bit U := fun x m => lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
    have n := ad_real_span_closure k.1.1.2.2
    refine (W.smul_mem_iff height_zero_real).1 (ax_schining_main U k _ (.inr ⟨w, a, w_is_grade_zero, fun t v => ((le_H_plus_one_times_pi D U c k.1.1).2.2.2.2.2.1 _ (a.2.1 t v)).2
      (e t v ▸ Submodule.smul_mem _ _ ⟨?_, _, rfl⟩), funext fun b => (hd w r _ a w_is_grade_zero e' b).deriv.symm⟩))
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (s _ (n _ b))) (s _ (n _ (n _ b))))) ⟨x, rfl⟩
  have twisted_coeval_term : ∀ y ∈ D.X, D.compatible_tau_lie ⊤ y := fun y h => ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  let E := (LinearMap.toSpanSingleton ℂ _ fun b => T.ev (o.sec c) (m.z (J b))).coprod (d ∘ₗ (D.slice ⊤ c).subtype)
  have : Function.Surjective E := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, (le_H_plus_one_times_pi D ⊤ c (twisted_coeval_term c h)).2.2.2.2.2.2.1, ((galois_gl_finite_fiber_3 D ⊤ _ (twisted_coeval_term _ (mem_connectedComponentIn D.mem))).1 c ⟨h, mem_real_span_top⟩).2, data_bundle_almost_complex_lattice_automorphic.product_height,
      show real_span_lie ⊤ = ⊤ from eq_top_iff.2 fun _ _ => mem_real_span_top, top_inf_eq, Module.finrank_self, Module.finrank_fin_fun, add_comm, o.can.2]; rfl)).1
    ((injective_iff_map_eq_zero E).2 (by
      rintro ⟨s, _, q, η, rfl⟩ e
      replace e : ∀ b, s * T.ev (o.sec c) (m.z (J b)) + d (D.pm c *ᵥ η) b = 0 := congrFun e
      have z : D.pm c *ᵥ η = 0 := by_contra fun z => by
        obtain ⟨n, r, w, height_zero_real, a, rfl, -, e'⟩ := hΛ _ (pp _) z
        have x := (hasDerivAt_mul_const (x := 0) (r * s)).cexp
        have dg : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → DifferentiableAt ℂ (fun t => T.ev (Units.mk0 _ (exp_ne_zero (t * (r * s))) • o.sec (w t)) f) 0 := fun j f g => by
          simp only [show ∀ s y, T.ev (s • y) f = _ from g]
          exact (x.differentiableAt.fun_pow j).fun_mul (differentiable_composition_ball (vanishing_on_secant g) a.2.1 (perturbed_co_factorization a))
        have := deriv_vanishes_on_generated u0 G k (I := J) (by simpa using u) dg fun b => by
          simp only [ev_smul_eq_mul_valuation_integral_closure_galois]
          exact (x.fun_mul (hd w r _ a rfl e' b)).deriv.trans (by simp; linear_combination r * e b)
        exact smul_ne_zero height_zero_real n (funext fun i => (hasDerivAt_pi.1 e' i).deriv.symm.trans (deriv_coefficient_vanishing M0 block_matrix_type is a
          (mem_of_superset B fun t v => (pr_scalar_invariance _ _).trans (o.sc _ (a.2.1 t v)).1) (fun i => this _ ▸ (dg 1 _ (m.integer_matrix_one i)).hasDerivAt) i))
      refine Prod.ext ((mul_eq_zero.1 (by simpa [z] using e 0)).resolve_right fun t => u (by simp [h_lift_zmod, t])) (Subtype.ext z)))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨⟨s, _, q, η, rfl⟩, rfl⟩ := this v
  refine add_mem (W.smul_mem s (ax_schining_main ⊥ ⟨⟨⟨h, fun _ _ _ b => ?_, fun _ b => ?_⟩, fun _ _ _ => bot_le⟩, fun _ _ _ b => ?_, by simp, fun _ b _ => b⟩ _
    (.inl rfl))) (show d (D.pm c *ᵥ η) ∈ W from ?_)
  · rw [b, mulVec_zero]; exact zero_mem _
  · rw [b, show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
  · rw [b, mulVec_zero]; exact zero_mem _
  simp only [mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, mulVec_mulVec, show D.pm c * ad D.L ℂ (unit_conjugate c) = _ from (pm_involution_and_idempotent h).1, smul_mulVec, map_smul,
    W.smul_mem_iff (neg_ne_zero.2 I_ne_zero)] at matrix_determinant_diophantine_approximation
  rw [show η = unit_conjugate (re ∘ η) + I • unit_conjugate (im ∘ η) from funext fun i => (re_add_im (η i)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add,
    mulVec_smul, map_add, map_smul]
  exact add_mem (matrix_determinant_diophantine_approximation _) (W.smul_mem _ (matrix_determinant_diophantine_approximation _))

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
