import Proofs.bounded_dependence_transcendence
import Proofs.diophantine_dependence_structure
import Proofs.congruence_conductor

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

theorem finite_dim_intermediate_field {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem zero_dim_cover_existence (v : p_adic_data_structure) (col_dot_symm : submodule_correspondence_property) (scaling_factor_existence : cross_domain_galois_bound) (D : data_bundle_almost_complex_lattice_automorphic) {Γ} {M : ℕ} (ar : galois_scheme_definitions D.L D.y₀ Γ) (M0 : 0 < M) (le : D.tag_of M ≤ Γ) :
    ∃ c : separating_tuple D.L D.y₀ Γ, ∀ S, schneider_transcendence_height D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.filtered_ring_structure_witt_verschiebung_filtration ∅ d J := by
  have h := compatible_structure_canonical_family v ar
  obtain ⟨r, k, u, c, b, a⟩ := scaling_factor_existence D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := col_dot_symm D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.product_height i).1.1 (c.product_height i).2 (b i)
  have q : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → valid_params_probabilistic_independence_bounds (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (relation_trans_bounded_dependence_structure (q x F t)
    (relation_trans_bounded_dependence_structure (relation_from_cross_product (z x F t) (z y G t') m) (frac_ring_poly_relation_is_symmetric (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3 at d
  rw [h.e] at d
  have w := automorphic_forms.complex_factorization.filter_set_subset_of_base ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := finite_dim_intermediate_field (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.field_special_element_in_closure D).2.1 y w).2 (Nat.le_zero.1 ((h.sd_bounded_by_dim v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem opaque_bounded_determinant_and_limit (v : p_adic_data_structure) (col_dot_symm : submodule_correspondence_property) (scaling_factor_existence : cross_domain_galois_bound) : number_field_p_adic_transfer := fun n L J _ M m ar M0 le =>
  zero_dim_cover_existence v col_dot_symm scaling_factor_existence ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end almost_complex_lattice_automorphic.derivation_basis_structure
