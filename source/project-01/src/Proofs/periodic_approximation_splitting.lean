import Proofs.dual_form_character
import Proofs.quadratic_form_embedding

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.periodic_approximation_and_congruence
open Matrix matrix_quadratic_forms_2 CategoryTheory AlgebraicGeometry

theorem extend_derivations_to_adjoin {K : galois_stabilizer_spec.field_structure_def} {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} (F : abelian_variety_multiplicative_structure A e (galois_stabilizer_spec.dim A))
    {U : A.X.left.Opens} {t : Fin (galois_stabilizer_spec.dim A) → Γ(A.X.left, U)}
    {u : (Fin (galois_stabilizer_spec.dim A) → ℂ) →+ galois_stabilizer_spec.valuation_ring_structure A (e.comp (algebraMap K _))} (x : galois_stabilizer_spec.schematization_data t u) :
    ∃ P, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : axiom_bundle.schematization_data (X := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : axiom_bundle.schematization_data (X := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) F.parameter F.exp := ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
  obtain ⟨T, h⟩ := coordinate_maps_intertwined_by_matrix (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (e := e) a b
  obtain ⟨T', h'⟩ := coordinate_maps_intertwined_by_matrix (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (e := e) b a
  exact ⟨_, basis_repr_decomposition u F.exp h h' ⟨F.period_complex.2, F.kernel, F.period_complex.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem ad_equiv_t_scalar_action {K : galois_stabilizer_spec.field_structure_def} {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ} (F : abelian_variety_multiplicative_structure A e g)
    (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : frobenius_energy_measure g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).additive_spec_hom_left_component =
      galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).additive_spec_hom_left_component) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : frobenius_energy_measure g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      galois_stabilizer_spec.valuation_ring_structure.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (galois_stabilizer_spec.valuation_ring_structure.map A (i := algebraMap K galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl) :=
    axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e rfl
  refine (F.frobenius_action s n m q).1 (inj (galois_stabilizer_spec.valuation_ring_structure.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic) = τ.comp e := RingHom.ext h
  show galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification e ≫ galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification (s.1 : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component =
    galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification τ ≫ galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification e ≫ P.additive_spec_hom_left_component
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end complex_torus_lattice.P.periodic_approximation_and_congruence

open complex_torus_lattice.P.periodic_approximation_and_congruence Matrix in
theorem complex_torus_lattice.P.kernel_splitting_from_approximation (res : complex_torus_lattice.all_embeddings_extend) : complex_torus_lattice.kernel_splitting_property := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := extend_derivations_to_adjoin F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ complex_torus_lattice.lie_algebra_slice_axioms_bundle (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine exists_root_extending_independent_tuple e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (computable_pair_computable_function_closure_5_2 (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := ad_equiv_t_scalar_action F (complex_torus_lattice.implies_4 (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
