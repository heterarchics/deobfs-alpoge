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
import Proofs.matrix_theta_equivalence
import Proofs.symplectic_sigma_decomposition
import Proofs.embedding_periodicity_structure
import Proofs.finite_polynomial_stabilizer

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K F M M' : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
  {j' : V (Fin g') →+ low_rank_decomposition_circuit_complexity_encoding_3 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {π' : pair_of_rational_vectors (Fin g') →+ axiom_bundle.main_structure_unitary_approximation_setup B}

theorem abelian_module_periodicity_structure.linear_map_preserves_reduction (h : abelian_module_periodicity_structure A X π) (h' : abelian_module_periodicity_structure B Y π') {φ : axiom_bundle.main_structure_unitary_approximation_setup A →+ axiom_bundle.main_structure_unitary_approximation_setup B} (k : hodge_structure_props φ) :
    ∃ ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g'), matrix_equivalence_via_linear_map X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.and_of_pred
  obtain ⟨j', ⟨rfl, h_witness_55, ⟨k', -⟩, U', t', u', N', hu', theta_nonvanishing_bound, hj'⟩, hπ'⟩ := h'.and_of_pred
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := lie_algebra_slice_axioms_bundle.linear_map_matrix_representation_module_map_proportional_polynomials k ⟨U, t, fun σ => analytic_continuation_property_holds_kz_exponential_property _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => analytic_continuation_property_holds_kz_exponential_property _ _ _ _ _ σ _ hu'⟩
  replace left_kernel_of_one_minus_eps := left_kernel_of_one_minus_eps e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := h_witness_55.lift_equiv_from_images
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ affine_transform X.Ω (replace_form a))) = valuation_ring_structure.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit theta_nonvanishing_bound), Matrix.one_mul, ← mulVec_mulVec, ← left_kernel_of_one_minus_eps, ← hj, ← hπ]
    exact good_pair_condition_algebraic_independence_heights_3.eq_of_map_f_eq k rfl rfl _
  choose f hf using fun a => show ∃ b, replace_form b = P.symm (T *ᵥ affine_transform X.Ω (replace_form a)) by
    obtain ⟨n, n0, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    refine torsion_free_lattice_embedding (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => integral_lattice_valuation.injective_integral_lattice_valuation ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => map_injective_for_fields B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.lift_equiv_from_images
    simp only [additive_sigma_decomposition_and_lattice, hf, ← hP₀, map_add, mulVec_add]
  · change affine_transform _ (replace_form (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = valuation_ring_structure.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem empty_adjoin_is_algebraic {φ : axiom_bundle.main_structure_unitary_approximation_setup A →+ axiom_bundle.main_structure_unitary_approximation_setup B} (k : hodge_structure_props φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := kz_exponential_property_holds K A
  obtain ⟨b⟩ := kz_exponential_property_holds F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨v, ratio_le_sum_cross⟩ := b.exp (e.comp (algebraMap F algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := lie_algebra_slice_axioms_bundle.linear_map_matrix_representation_module_map_proportional_polynomials k a b
  replace left_kernel_of_one_minus_eps := left_kernel_of_one_minus_eps e _ _ rfl rfl u v hu ratio_le_sum_cross
  have d := (tangent_space_surjectivity_main_result _ _ _ _ _ _ ratio_le_sum_cross).1
  have l := lie_algebra_slice_axioms_bundle.integral_step_zero_fn (tangent_space_surjectivity_main_result _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := torsion_element_lifts_kz_exponential_property (conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl m₀.ne' q
      rw [mulVecLin_apply, ← left_kernel_of_one_minus_eps, ← hP, good_pair_condition_algebraic_independence_heights_3.eq_of_map_f_eq, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, map_injective_for_fields A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => map_injective_for_fields B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (valuation_ring_structure.map A e rfl P)
  rw [← good_pair_condition_algebraic_independence_heights_3.eq_of_map_f_eq k rfl rfl, ← hx, left_kernel_of_one_minus_eps, ← mulVecLin_apply, l]
  simp

end lattice_reindexing_linear_maps.finite_cover_structure

end
