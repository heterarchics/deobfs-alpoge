import Proofs.abelian_variety_heights_2
import Proofs.matrix_intertwining_equiv
import Proofs.posdef_matrix_decomp
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Additive

theorem posdef_decomposition.linear_map_preserves_reduction {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} (h : periodicity_data_structure A Ω j)
    {φ : axiom_bundle.main_structure_unitary_approximation_setup A →+ axiom_bundle.main_structure_unitary_approximation_setup A} (hφ : axiom_bundle.hodge_structure_props φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, affine_transform Ω a' = N *ᵥ affine_transform Ω a →
      j a = axiom_bundle.valuation_ring_structure.map A e rfl P → j a' = axiom_bundle.valuation_ring_structure.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := matrix_quadratic_forms_2.equiv_isomorphism_implies_matrix_intertwining hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ affine_transform Ω a' = T *ᵥ (N *ᵥ affine_transform Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact axiom_bundle.good_pair_condition_algebraic_independence_heights_3.eq_of_map_f_eq hφ rfl rfl P

theorem posdef_decomposition.map_commutes_with_endomorphism {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : axiom_bundle.valuation_ring_structure A i) (f : A.X ⟶ A.X) : (axiom_bundle.valuation_ring_structure.map A ψ h P).hom ≫ f = (axiom_bundle.valuation_ring_structure.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (axiom_bundle.spec_over_morphism ψ h) P.hom f

theorem posdef_decomposition.adjoin_algebraic_of_algebraically_independent {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (f : A.X ⟶ A.X) (φ : axiom_bundle.main_structure_unitary_approximation_setup A →+ axiom_bundle.main_structure_unitary_approximation_setup A) (h : ∀ P, (φ P).additive_spec_hom_left_component = P.additive_spec_hom_left_component ≫ f.left) : axiom_bundle.hodge_structure_props φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability := by
  intro K _ A m c s f hf
  have add : ∀ P P' : main_structure_unitary_approximation_setup A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => posdef_decomposition.map_commutes_with_endomorphism (to_algebra_object A) (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (posdef_decomposition.map_commutes_with_endomorphism (to_algebra_object A) (i := RingHom.id K) (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := posdef_decomposition.linear_map_preserves_reduction s.emb.tr (posdef_decomposition.adjoin_algebraic_of_algebraically_independent (A := to_algebra_object A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, affine_transform s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := posdef_decomposition.mvpoly_eq_sum_monomials_from_support s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ affine_transform s.X.Ω a)
  rw [← h']
  exact (s.emb.subring_of_pairs.2 a' _).2 (hN a a' P h' ((s.emb.subring_of_pairs.2 a P).1 h))
end theta_abelian_variety_heights.P
