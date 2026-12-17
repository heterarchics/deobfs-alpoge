import Proofs.abelian_variety_heights_2
import Proofs.rational_real_linear_extension
set_option autoImplicit false

open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix theta_abelian_variety_heights theta_abelian_variety_heights.P.period_lift_condition in
theorem theta_abelian_variety_heights.P.is_unit_of_is_unit_submodule (property_holds : theta_abelian_variety_heights.hermitian_form_existence) (alg : theta_abelian_variety_heights.master_axioms) (independence_transfer : theta_abelian_variety_heights.direct_sum_submodule_correspondence) (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability) : theta_abelian_variety_heights.class_induction_statement := by
  intro K _ A m c s T _ x τ ρ matrix_factorization_consequence
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have h_witness_55 := s.ex_mem_degree_sum.sg
  have hπ : ∀ a, (affine_transform s.X.Ω (replace_form a), s.π a) ∈ s.u := fun a => (s.emb.subring_of_pairs.2 _ _).2 (s.and_of_pred a).symm
  have hΛ : ∀ a, affine_transform s.X.Ω a ∈ s.Λ → a ∈ fiber_structure A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.subring_of_pairs.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩ := s.emb.coefficient_true_branch
  obtain ⟨P', hP'⟩ := prime_subgroup h_witness_55
  have posdef_matrix_surjectivity : ∀ z, ∃ b, affine_transform s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : growth_bound_schwarz A.dim (8 * A.dim), ∃ F : main_structure_unitary_approximation_setup A →+ T, ψ ∈ s.Hom → theta_abelian_variety_heights.period_lift_condition s ρ ψ F ∧ is_regular_at_valuation_homogeneous_polynomials_3 s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := index_type_constructor property_holds alg independence_transfer B sg h_witness_55 matrix_factorization_consequence hπ hΛ t0 t1 t2 bound_on_bind_one_pow_height_bound_parameters symplectic_action_implies_matrix_en hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (T_uniqueness sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => matrix_factorization_consequence.inj ((u _ _ _ (hπ a) (hN a)).trans (matrix_factorization_consequence.tor _).symm), fun k => inj B sg h_witness_55 hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => matrix_factorization_consequence.inj ?_, fun f a coeff_lift_surjective ha hf p => matrix_factorization_consequence.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, affine_transform s.W (replace_form ((ψ - ψ') a)) = (N - N') *ᵥ affine_transform s.X.Ω (replace_form a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((range_x_subset_elim_x_y _).map_sub _ _)
    obtain ⟨z, w⟩ := B.mvpoly_eq_sum_monomials_from_support p
    obtain ⟨b, hb⟩ := posdef_matrix_surjectivity (N *ᵥ z)
    obtain ⟨b', hb'⟩ := posdef_matrix_surjectivity (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (pushforward_lattice_stability_instance K A m c s f coeff_lift_surjective).2.2.2
    have e := computable_binary_composition_computable_function_closure_5 B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.mvpoly_eq_sum_monomials_from_support p
    obtain ⟨b, hb⟩ := posdef_matrix_surjectivity (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
