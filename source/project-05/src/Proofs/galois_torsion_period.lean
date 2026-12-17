import Proofs.abelian_variety_period_map
import Proofs.symplectic_lattice_pairing

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.nullstellensatz_parametrization multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.analytic_divisibility_contour multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e}
  {j' : phase_space_pair (Fin g') →+ abelian_variety_eval B e} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {Y : shimura_data_gaussian_sum_identities M' e ε (Fin g')}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {π' : rational_pair_type (Fin g') →+ height_one_spectrum_adic B}

theorem is_good_matrix_data.analytic_implicit_function (h : is_good_matrix_data A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → pair_of_fin_functions (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      equiv_under_ring_aut j σ a a' →
      shifted_momentum Ω a' = z → ∃ c : ℂ, (fun b => σ (gauss_sum_eval_scaled 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, valuation_bound_submodule, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.hermitian_positive_definite_diagonalization
  obtain ⟨Λ, l1, joint_vanishing_ideal⟩ := lattice_and_ring_hom_property sg
  obtain ⟨ceiling_quotient_formula, m, m0, degree_formula_local_embedding_approximation⟩ := h.ker
  have local_state_type : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit valuation_bound_submodule), one_mulVec]
  have h_smul_inv_smul : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit valuation_bound_submodule), one_mulVec]
  have j_surjective : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, local_state_type]⟩
  let S := additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (σ : ℂ →+* ℂ) (galois_embedding_fixed_on_base hσ)
  let S' := additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A (σ.symm : ℂ →+* ℂ)
    (galois_embedding_fixed_on_base (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫ y.to_left_component := fun _ => rfl
  have hS' : ∀ y, (S' y).to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ.symm : ℂ →+* ℂ) ≫ y.to_left_component :=
    fun _ => rfl
  have triple_interaction_limit : ∀ y, S (S' y) = y := fun y => additive_monoid_hom_to_obj.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have pointwise_eq_of_family_eq : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ gauss_sum_eval_scaled 4 Ω a = c • gauss_sum_full_term 4 Ω (P a) :=
    fun a =>
    ⟨_, complex_exp_never_zero _, hP ▸ sg.gaussian_expansion 4 a⟩
  have diagonal_twist : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : phase_space_pair (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) valuation_bound_submodule).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ shifted_momentum Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, bilinear_form_smul_gaussian_sum_identities, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q vandermonde_and_nonvanishing hQ using fun i k : pair_of_fin_functions (Fin g) 4 =>
    mv_polynomial_annihilation_of_quotient hu (lattice_maps_to_property A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (degree_formula_local_embedding_approximation l hl)))
    (y := fun z => ![gauss_sum_full_term 4 Ω (N⁻¹ *ᵥ z) i,
      gauss_sum_full_term 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 joint_vanishing_ideal.diff _).comp (diagonal_twist _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := theta_function_transformation_differentiable_lattice_structure sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (diagonal_twist _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + shifted_momentum Ω (m • l) from by
        rw [mulVec_add, ← h_smul_inv_smul (shifted_momentum Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact vandermonde_and_nonvanishing i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => section_to_ring_hom_eval (u x).to_left_component U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have orthogonal_pair_l := (hu.gaussians_is_gaussian U 0).1
  have pt_second_component := differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour orthogonal_pair_l (differentiableOn_pi.2 fun i =>
    (hu.gaussians_is_gaussian U (t i)).2)
  have diff_on : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).to_left_component ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (pt_second_component x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).to_left_component ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (diff_on C).continuousOn.isOpen_inter_preimage orthogonal_pair_l isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (pt_second_component 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (orthogonal_pair_l.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (exponential_size_bound : _ = _) => by simp [a1, exponential_size_bound]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    local_differentiable_proportionality (galois_preserves_rank_two
    (two_four sg) σ) G (lattice_subgroup_generated_by_integer_cast g)
    (fun z => (j_surjective (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (triple_interaction_limit _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := pointwise_eq_of_family_eq a
      obtain ⟨c', h_obtained_3, hc'⟩ := pointwise_eq_of_family_eq b
      rw [← l1, ← hP, map_sub, ← joint_vanishing_ideal.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => ceiling_quotient_formula (base_change_map_injective _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v boolean_component_weight => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := joint_vanishing_ideal.vanishing_polynomials_imply_scalar_multiple (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := pointwise_eq_of_family_eq a
            refine (eval_homogeneous_scaling_nullstellensatz_parametrization (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, eval_homogeneous_scaling_nullstellensatz_parametrization r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) boolean_component_weight
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := pointwise_eq_of_family_eq a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (diagonal_twist N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((local_state_type x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (RingHom.pi ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (diff_on _).comp (diagonal_twist N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := pointwise_eq_of_family_eq a
      have m1 : (u (N *ᵥ z)).to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ shifted_momentum Ω a)).to_left_component := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        spec_automorphism_section_pullback (σ : ℂ →+* ℂ) (u (N *ᵥ shifted_momentum Ω a)).to_left_component U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_smul_inv_smul]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_smul_inv_smul, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact additive_monoid_hom_to_obj.ext e1

theorem is_good_matrix_data.ring_aut_action_preserves_structure (h : is_good_matrix_data A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    galois_equivariance_lattice.local_differentiability_condition_galois_equivariance_lattice Ω j σ (galois_twist_eval A hσ) :=
      fun x => (h.analytic_implicit_function hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((equiv_under_fixed_sigma hσ).2 c)⟩

theorem is_good_matrix_data.surjective (h : is_good_matrix_data A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, valuation_bound_submodule, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit valuation_bound_submodule), one_mulVec]⟩

theorem existence_of_abelian_variety_period_torsor (A : proper_integral_group_object_etale_derivations_galois_spectrum K) (e : alg_closure_Q →+* ℂ)
    (h : topological_krull_dim_nat_etale_derivations_galois_spectrum A = g) :
    ∃ (Ω : _) (j : phase_space_pair (Fin g) →+ abelian_variety_eval A e), is_good_matrix_data A Ω j := by
  subst h
  obtain ⟨c⟩ := uniformization_conjecture_etale_derivations_galois_spectrum_3 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K alg_closure_Q))
  have k := uniformization_kernel_dense_etale_derivations_galois_spectrum_3 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := positive_definite_hermitian_from_kernel hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, ceiling_quotient_formula, degree_formula_local_embedding_approximation, -⟩ := galois_equivariance_lattice.hermitian_lattice_normal_form_galois_equivariance_lattice k h1 h2
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  rw [← hP] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨ceiling_quotient_formula, m, m0, degree_formula_local_embedding_approximation⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K F M M' : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {B : proper_integral_group_object_etale_derivations_galois_spectrum F} {e : alg_closure_Q →+* ℂ} {ε : ℚ →
    alg_closure_Q} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : phase_space_pair (Fin g) →+ abelian_variety_eval A e}
  {j' : phase_space_pair (Fin g') →+ abelian_variety_eval B e} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {Y : shimura_data_gaussian_sum_identities M' e ε (Fin g')}
  {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {π' : rational_pair_type (Fin g') →+ height_one_spectrum_adic B}

private theorem finite_order_fixed_by_ring_aut {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : abelian_variety_eval A e} (h : IsOfFinAddOrder Q) :
    galois_twist_eval A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    torsion_element_lifts_etale_derivations_galois_spectrum
    (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl m₀.ne' q
  exact base_change_compatibility_abelian_variety_period_torsor (RingHom.ext k) _ _ rfl P

theorem is_good_matrix_data.torsion_from_lattice_element (h : is_good_matrix_data A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ lattice_subgroup_generated_by_integer_cast g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem is_good_matrix_data.ring_aut_compatibility_with_period (h : is_good_matrix_data A Ω j) {c : ℂ}
    {θ : rational_pair_type (Fin g) → alg_closure_Q} (m : embedding_compatibility_gaussian_sum_identities e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : galois_twist_eval A (fun z _ => k z) (j a) = j a') :
    padic_norm_bounds.proportional_sequences (σ ∘ gauss_sum_full_term 4 Ω (shifted_momentum Ω a))
      (gauss_sum_full_term 4 Ω (shifted_momentum Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, joint_vanishing_ideal⟩ := lattice_and_ring_hom_property s
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  obtain ⟨q, hq⟩ := h.ring_aut_action_preserves_structure (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (gauss_sum_eval_scaled 4 Ω b i)) ≠ 0 :=
    (galois_preserves_rank_two (two_four s) σ).ne
  have key : ∀ i l, q (P a') i * gauss_sum_full_term 4 Ω (P a') l = q
    (P a') l * gauss_sum_full_term 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (joint_vanishing_ideal.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_nonvanishing_set a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := surjectivity_onto_positive_definite r
    obtain ⟨n, n1, shift_two⟩ := lattice_scaling_exists b
    obtain ⟨d, hd⟩ :=
      w _ _ (finite_order_fixed_by_ring_aut k (h.torsion_from_lattice_element n1
      (scalar_mult_lattice_equiv.2 shift_two))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, gauss_sum_eval_scaled 4 Ω (cast_rat_to_real_pair b) i = c * e (weil_summand 4 ε θ b i) :=
      fun i => by
      rw [← eval_simplify_m, weil_summand, weil_summand, map_mul, m.ex, m.sc_nnreal,
        mul_left_comm]
    have v' := s.gaussian_expansion 4 (cast_rat_to_real_pair b)
    generalize hx : complex_exponential_factor _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ complex_exp_never_zero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (joint_vanishing_ideal.ne (P a'))
  replace hl : gauss_sum_full_term 4 Ω (P a') l ≠ 0 := hl
  have v' := s.gaussian_expansion 4 a
  generalize hx : complex_exponential_factor _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ complex_exp_never_zero _)
  have E : σ ∘ gauss_sum_full_term 4 Ω (shifted_momentum Ω a) =
      (d * q (P a') l / (σ x * gauss_sum_full_term 4 Ω (P a') l)) • gauss_sum_full_term 4 Ω
        (shifted_momentum Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination gauss_sum_full_term 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => joint_vanishing_ideal.ne (shifted_momentum Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem is_good_matrix_data.ring_aut_action_commutes_with_morphism (h : is_good_matrix_data A Ω j)
    (h' : is_good_matrix_data B Ω' j') {c : ℂ} {θ : rational_pair_type (Fin g') →
    alg_closure_Q} (m : embedding_compatibility_gaussian_sum_identities e Ω' c ε θ)
    {f : abelian_variety_eval A e →+ abelian_variety_eval B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', shifted_momentum Ω' a' = N *ᵥ shifted_momentum Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (galois_twist_eval A (fun z _ => k z) Q) = galois_twist_eval B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_zero_smul, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.hermitian_positive_definite_diagonalization
  obtain ⟨P', hP'⟩ := h'.sg.hermitian_positive_definite_diagonalization
  obtain ⟨Λ, l1, joint_vanishing_ideal⟩ := lattice_and_ring_hom_property h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : padic_norm_bounds.good_quotient_map p (gauss_sum_full_term 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, joint_vanishing_ideal.diff, joint_vanishing_ideal.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, nonzero_scalar_in_span_of_lattice_image joint_vanishing_ideal e, e⟩⟩
      (joint_vanishing_ideal.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, joint_vanishing_ideal.derivative_injectivity,
    joint_vanishing_ideal.q_bounded_closed_is_compact.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have smul_zero_is_zero : ∀ a, p (P' a) = 0 ↔ a ∈ lattice_subgroup_generated_by_integer_cast g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : abelian_variety_eval B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (smul_zero_is_zero a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have val_D_L : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((smul_zero_is_zero a).1 ((hκ a).symm.trans z))]
  have eigenvalue_bracket_orthogonality : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.surjective_cover y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (galois_twist_eval B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv eigenvalue_bracket_orthogonality)
      ⟨κ.comp (galois_twist_eval B fun z _ => k z), fun R z =>
        (congrArg κ (finite_order_fixed_by_ring_aut k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, val_D_L R z⟩))).trans z⟩⟩
  have sp := (uniformization_kernel_dense_etale_derivations_galois_spectrum_3 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_zero_smul.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    ring_aut_compatible_matrix_existence hu sp em em kf (galois_embedding_fixed_on_base fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (galois_twist_eval B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.ring_aut_compatibility_with_period m k q.symm
    obtain ⟨y, residual_vector, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 residual_vector, by rw [e1, e2, smul_smul]⟩
  have z := linear_map_vanishes_on_dense_kernel sp em.analytic_implies_rank_condition (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (finite_order_fixed_by_ring_aut k w),
      ← kf, AddMonoidHom.comp_apply, hμ, finite_order_fixed_by_ring_aut k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (galois_twist_eval A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := val_D_L _ this
  simp only [smul_sub, ← map_nsmul, galois_equivariance_lattice.scalar_mul_cancel_real n0] at this
  exact (sub_eq_zero.1 this).symm

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end
