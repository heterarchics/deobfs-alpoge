import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.matrix_block_identity
import Proofs.polarization_lattice_membership
import Proofs.lattice_symplectic_form
import Proofs.galois_frame_torsion
import Proofs.proportional_poly_matrix_transfer

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K F M M' : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
  {j' : V (Fin g') →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {π' : pair_of_rational_vectors (Fin g') →+ axiom_bundle.main_structure_unitary_approximation_setup B}

theorem ring_aut_trivial_on_gen {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : low_rank_decomposition_circuit_complexity_encoding_3 A e} (h : IsOfFinAddOrder Q) :
    conjugate_clm A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := torsion_element_lifts_kz_exponential_property (conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl m₀.ne' q
  exact lie_algebra_slice_axioms_bundle.module_map_composition_commutes (RingHom.ext k) _ _ rfl P

theorem periodicity_data_structure.tor (h : periodicity_data_structure A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ fiber_structure g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem periodicity_data_structure.ring_aut_compatible_with_period_relation (h : periodicity_data_structure A Ω j) {c : ℂ} {θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic} (m : noetherian_condition e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : conjugate_clm A (fun z _ => k z) (j a) = j a') :
    divisibility_constraints_full.complex_scalar_proportional (σ ∘ discrete_gaussian_lattice 4 Ω (affine_transform Ω a)) (discrete_gaussian_lattice 4 Ω (affine_transform Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, joint_vanishing_ideal⟩ := exists_perfect_closure_with_property s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨q, hq⟩ := h.height_bound_from_valuations (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (to_int_finsupp 4 Ω b i)) ≠ 0 := (ring_aut_preserves_property (teichmuller_lift_degree_bound s) σ).ne
  have key : ∀ i l, q (P a') i * discrete_gaussian_lattice 4 Ω (P a') l = q (P a') l * discrete_gaussian_lattice 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (joint_vanishing_ideal.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (rational_points_dense_complex_exponential_fundamentals a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation r
    obtain ⟨n, n1, real_combined_power_bound⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    obtain ⟨d, hd⟩ := w _ _ (ring_aut_trivial_on_gen k (h.tor n1 (scalar_mul_lattice_membership_equiv.2 real_combined_power_bound))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, to_int_finsupp 4 Ω (replace_form b) i = c * e (theta_term_vanishing_ideal_cone_geometry 4 ε θ b i) := fun i => by
      rw [← polarization_lattice_membership.evaluation_identity_theta_term, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, m.ex, m.coefficient_true_branch, mul_left_comm]
    have v' := s.gaussian_power_formula 4 (replace_form b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ approximation_hypotheses_valuation_definitions.exp_complex_nonzero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (joint_vanishing_ideal.ne (P a'))
  replace hl : discrete_gaussian_lattice 4 Ω (P a') l ≠ 0 := hl
  have v' := s.gaussian_power_formula 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)
  have E : σ ∘ discrete_gaussian_lattice 4 Ω (affine_transform Ω a) =
      (d * q (P a') l / (σ x * discrete_gaussian_lattice 4 Ω (P a') l)) • discrete_gaussian_lattice 4 Ω (affine_transform Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination discrete_gaussian_lattice 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => joint_vanishing_ideal.ne (affine_transform Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem periodicity_data_structure.box_eqv (h : periodicity_data_structure A Ω j) (h' : periodicity_data_structure B Ω' j') {c : ℂ} {θ : pair_of_rational_vectors (Fin g') → algebraic_closure_Q_galois_stabilizer_arithmetic} (m : noetherian_condition e Ω' c ε θ)
    {f : low_rank_decomposition_circuit_complexity_encoding_3 A e →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', affine_transform Ω' a' = N *ᵥ affine_transform Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (conjugate_clm A (fun z _ => k z) Q) = conjugate_clm B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_zero_smul, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := h'.sg.lift_equiv_from_images
  obtain ⟨Λ, l1, joint_vanishing_ideal⟩ := exists_perfect_closure_with_property h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : transcendence_period_bounds.quadratic_form_identities_2.padic_data p (discrete_gaussian_lattice 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, joint_vanishing_ideal.diff, joint_vanishing_ideal.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, scalar_nonzero_theta_function_analytic_lattice joint_vanishing_ideal e, e⟩⟩
      (joint_vanishing_ideal.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, joint_vanishing_ideal.injective_linear_preserves_rank,
    joint_vanishing_ideal.compact_set_of_matrices.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have primrec_list_int_get : ∀ a, p (P' a) = 0 ↔ a ∈ fiber_structure g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : low_rank_decomposition_circuit_complexity_encoding_3 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.mvpoly_eq_sum_monomials_from_support)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (primrec_list_int_get a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have quadratic_form_bound_diagonal_condition : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.mvpoly_eq_sum_monomials_from_support R
    rw [← map_nsmul, hn a ((primrec_list_int_get a).1 ((hκ a).symm.trans z))]
  have eigenvalue_bracket_orthogonality : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.mvpoly_eq_sum_monomials_from_support y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (conjugate_clm B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv eigenvalue_bracket_orthogonality)
      ⟨κ.comp (conjugate_clm B fun z _ => k z), fun R z => (congrArg κ (ring_aut_trivial_on_gen k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, quadratic_form_bound_diagonal_condition R z⟩))).trans z⟩⟩
  have sp := (tangent_space_surjectivity_main_result _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_zero_smul.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := lie_algebra_slice_axioms_bundle.matrix_transfer_under_ring_aut hu sp em em kf (ring_aut_fixes_composite_map fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.mvpoly_eq_sum_monomials_from_support (conjugate_clm B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.ring_aut_compatible_with_period_relation m k q.symm
    obtain ⟨y, residual_vector, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 residual_vector, by rw [e1, e2, smul_smul]⟩
  have z := lie_algebra_slice_axioms_bundle.integral_step_zero_fn sp em.and_subspace_intersection_trivial (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (ring_aut_trivial_on_gen k w),
      ← kf, AddMonoidHom.comp_apply, hμ, ring_aut_trivial_on_gen k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.mvpoly_eq_sum_monomials_from_support Q
  obtain ⟨x, hx⟩ := hu.surj (conjugate_clm A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := quadratic_form_bound_diagonal_condition _ this
  simp only [smul_sub, ← map_nsmul, J.nat_smul_inv_nat_smul_id_galois_lattice_decomposition n0] at this
  exact (sub_eq_zero.1 this).symm

end lattice_reindexing_linear_maps.finite_cover_structure

end
