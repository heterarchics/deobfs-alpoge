import Proofs.lattice_analytic_vanishing
import Proofs.scheme_field_aut
import Proofs.bilinear_form_uniqueness
import Proofs.theta_functional_lattice_equation
import Proofs.proportional_section_existence
import Proofs.teichmuller_polarization
import Proofs.holomorphic_lattice_divisibility
import Proofs.valuation_local_nonvanishing
import Proofs.galois_lattice_decomp
import Proofs.alternating_form_decomposition
import Proofs.tangent_space_surjectivity
import Proofs.galois_torsion_lifts
import Proofs.embedding_periodicity_structure

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K F M M' : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
  {j' : V (Fin g') →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {π' : pair_of_rational_vectors (Fin g') →+ kz_exponential_property.main_structure_unitary_approximation_setup B}

theorem periodicity_data_structure.gaussians_is_gaussian (h : periodicity_data_structure A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → connected_decomposition_group_action (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', decision_tree_structure j σ a a' →
      affine_transform Ω a' = z → ∃ c : ℂ, (fun b => σ (one_point_coords 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, valuation_bound_submodule, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.lift_equiv_from_images
  obtain ⟨Λ, l1, joint_vanishing_ideal⟩ := exists_perfect_closure_with_property sg
  obtain ⟨ceiling_quotient_formula, m, m0, degree_formula_local_embedding_approximation⟩ := h.ker
  have local_state_type : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit valuation_bound_submodule), one_mulVec]
  have h_smul_inv_smul : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit valuation_bound_submodule), one_mulVec]
  have j_surjective : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, local_state_type]⟩
  let S := kz_exponential_property.tree_truncation_data.map A (σ : ℂ →+* ℂ) (ring_aut_fixes_composite_map hσ)
  let S' := kz_exponential_property.tree_truncation_data.map A (σ.symm : ℂ →+* ℂ)
    (ring_aut_fixes_composite_map (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).additive_spec_hom_left_component = kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ y.additive_spec_hom_left_component := fun _ => rfl
  have hS' : ∀ y, (S' y).additive_spec_hom_left_component = kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.symm : ℂ →+* ℂ) ≫ y.additive_spec_hom_left_component := fun _ => rfl
  have triple_interaction_limit : ∀ y, S (S' y) = y := fun y => kz_exponential_property.tree_truncation_data.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have pointwise_eq_of_family_eq : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ one_point_coords 4 Ω a = c • discrete_gaussian_lattice 4 Ω (P a) := fun a =>
    ⟨_, complex_exp_ne_zero_complex_exponential_fundamentals _, hP ▸ sg.gaussian_power_formula 4 a⟩
  have diagonal_twist : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) valuation_bound_submodule).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ affine_transform Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, omega_form_smul, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q vandermonde_and_nonvanishing hQ using fun i k : connected_decomposition_group_action (Fin g) 4 => schmidt_series_algebraic_dependence hu (lattice_map_is_lattice A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (degree_formula_local_embedding_approximation l hl)))
    (y := fun z => ![discrete_gaussian_lattice 4 Ω (N⁻¹ *ᵥ z) i, discrete_gaussian_lattice 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 joint_vanishing_ideal.diff _).comp (diagonal_twist _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := theta_functional_equation_theta_function_analytic_lattice sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (diagonal_twist _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + affine_transform Ω (m • l) from by
        rw [mulVec_add, ← h_smul_inv_smul (affine_transform Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact vandermonde_and_nonvanishing i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => kz_exponential_property.ev (u x).additive_spec_hom_left_component U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have orthogonal_pair_l := (hu.gaussians_is_gaussian U 0).1
  have pt_second_component := analytic_on_nhd_of_differentiable orthogonal_pair_l (differentiableOn_pi.2 fun i => (hu.gaussians_is_gaussian U (t i)).2)
  have diff_on : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (pt_second_component x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (exponential_size_bound : _ = _) => by simp [a1, exponential_size_bound]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := local_proportional_section_existence (ring_aut_preserves_property (teichmuller_lift_degree_bound sg) σ) G (polarization_lattice g)
    (fun z => (j_surjective (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (triple_interaction_limit _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := pointwise_eq_of_family_eq a
      obtain ⟨c', h_obtained_2, hc'⟩ := pointwise_eq_of_family_eq b
      rw [← l1, ← hP, map_sub, ← joint_vanishing_ideal.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => ceiling_quotient_formula (kz_exponential_property.map_injective_for_fields _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v boolean_component_weight => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := joint_vanishing_ideal.shift_flow_instance (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := pointwise_eq_of_family_eq a
            refine (symmetric_positive_definite_imaginary.eval_homogeneous_scaling_cone_polynomial_analyticity (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, symmetric_positive_definite_imaginary.eval_homogeneous_scaling_cone_polynomial_analyticity r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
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
    (fun i k => (p i k).map (Pi.ringHom ev))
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
      have m1 : (u (N *ᵥ z)).additive_spec_hom_left_component = kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ affine_transform Ω a)).additive_spec_hom_left_component := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := scheme_automorphism_evaluation.scheme_field_aut_ev (σ : ℂ →+* ℂ) (u (N *ᵥ affine_transform Ω a)).additive_spec_hom_left_component U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_smul_inv_smul]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_smul_inv_smul, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact kz_exponential_property.tree_truncation_data.ext e1

theorem periodicity_data_structure.automorphism_preserves_structure (h : periodicity_data_structure A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.local_differentiability_condition_galois_lattice_decomposition Ω j σ (tau_power_action A hσ) := fun x => (h.gaussians_is_gaussian hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((polarization_lattice_span.equivariance_iff_linear_map_condition hσ).2 c)⟩

theorem periodicity_data_structure.surjective_cover (h : periodicity_data_structure A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, valuation_bound_submodule, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit valuation_bound_submodule), one_mulVec]⟩

theorem existence_of_frame_galois_lattice_torsion (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (h : kz_exponential_property.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e), periodicity_data_structure A Ω j := by
  subst h
  obtain ⟨c⟩ := kz_exponential_property_holds K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  have k := tangent_space_surjectivity_main_result _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := degree_plus_one_le_val_plus_bound hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, ceiling_quotient_formula, degree_formula_local_embedding_approximation, -⟩ := J.hermitian_lattice_normal_form_galois_lattice_decomposition k h1 h2
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  rw [← hP] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨ceiling_quotient_formula, m, m0, degree_formula_local_embedding_approximation⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
