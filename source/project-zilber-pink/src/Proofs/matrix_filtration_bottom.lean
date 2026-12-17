import Proofs.orbit_growth_bounds
import Proofs.subfield_degree_bounds_2
import Proofs.cocycle_proportionality_valuation

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.galois_root_adjoin
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.teichmuller_lifting_and_ramification Matrix
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ}

theorem witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (t : local_contractibility) (l1 : dimension_and_lattice_properties) (h : lifting_condition_integrality_embedding_bounded B r M θ)
include a y t l1 h
theorem filter_at_bottom_least_witness : matrix_quadratic_form_bounds.F.least_witness_exists (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (exists_bounded_solution_with_divisibility M ⊥) := by
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  have ad_J_is_idempotent_cubed := h.tag_of.2.1
  have e2_matrix_product : ∀ S, exists_bounded_solution_with_divisibility M ⊥ S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨e2_matrix_product, fun W w => ?_⟩
  have slice_by_bool : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_W_iff⟩, inverse_right_mul_eq_one⟩ := (a.G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1.wf {S | exists_bounded_solution_with_divisibility M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (slice_by_bool h₁).1).1.top_divides_y0 a.l, automorphic_transfer_framework.L.maps_into_E_X (slice_by_bool h₁), fun _ _ _ _ => trivial, fun _ _ => almost_complex_lattice_automorphic.L.mem_real_span_top⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ witt_trunc_lift x₁ (slice_by_bool h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => element_in_closure ⟨(p2 _ (slice_by_bool h₁).1).2.1.ge (slice_by_bool h).1, automorphic_transfer_framework.L.maps_into_E_X (slice_by_bool h), almost_complex_lattice_automorphic.L.mem_real_span_top⟩⟩ fun S h => (e2_matrix_product S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_W_iff⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_mem_set_4⟩
  have : Countable (sq_matrix B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (gl_int B.D.n) := Units.val_injective.countable
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℤ) := inferInstanceAs (Countable (matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → ℤ))
  have : Countable (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) := Subtype.countable
  have span_of_bilinear_pair := (((l1 g r B).2 l x).2 n).2.1
  have span_of_pair := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : theta_series_lie_algebra.star_preserves_lie_bracket g r M × B.D.tag_of M, (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z).Nonempty →
      exists_bounded_solution_with_divisibility M ⊥ (augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, psi_alpha⟩ := exists_lifting_with_bound_preservation a y t ad_J_is_idempotent_cubed p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := automorphic_transfer_framework.L.inf_fiber_intersection a a1 bound_iterated
    exact ⟨_, v, c1, le_inf u (psi_alpha _ u'), by rw [c2, a2, k_leq_R_bound, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := almost_complex_lattice_automorphic.bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms monomial_to_poly w ((Set.to_countable
    {p : theta_series_lie_algebra.star_preserves_lie_bracket g r M × B.D.tag_of M | (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z).Nonempty}).image
      fun p => augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (e2_matrix_product _ (key p hp)).1) fun v boolean_component_weight => by
    obtain ⟨p, hp, o, o'⟩ := hull_pairwise_connection a span_of_bilinear_pair (sigma_mem_W_iff boolean_component_weight)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := hull_idempotent_subset a span_of_pair (orbit_map_monotone (Set.singleton_subset_iff.2 (h_mem_set_4 boolean_component_weight)) o)
    have m : p ∈ shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, orbit_map_monotone (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (inverse_right_mul_eq_one ⟨key p hp, c⟩ (orbit_map_monotone Set.inter_subset_left)) ((orbit_map_monotone ?_).trans (hull_idempotent_subset a span_of_pair))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.complexification_tensor_lift g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.orbit_decomposition_axioms_2 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, good_sequence_properties (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, automorphic_transfer_framework.L.maps_into_E_X u, fun _ _ _ _ => trivial, almost_complex_lattice_automorphic.L.mem_real_span_top⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => element_in_closure (M := M) ((e p).2 (A p u))] at s
omit y in
theorem filter_at_zero_least_witness : matrix_quadratic_form_bounds.F.least_witness_exists (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (is_toric_image_set M ⊥) := by
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have e2_matrix_product : ∀ S, is_toric_image_set M ⊥ S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨e2_matrix_product, fun W w => ?_⟩
  have slice_by_bool : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have derivation_expansion : ∀ p ∈ W, is_toric_image_set M ⊥ (closure_transfer_across_spans M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ witt_trunc_lift p (slice_by_bool m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) := inferInstanceAs (Countable (matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → ℚ))
  have := cs (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ)
  have : Countable (matrix_quadratic_form_bounds.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (vec_2 B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (matrix_quadratic_form_bounds.Lie (g + r) × Submodule ℚ (vec_2 B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := almost_complex_lattice_automorphic.bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms monomial_to_poly w (𝒞 := closure_transfer_across_spans M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => augmented_filter_structure.jet_universe_contains_special_set M {z | good_sequence_properties l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨combined_lie_algebra ⊥ p, congrArg (augmented_filter_structure.jet_universe_contains_special_set M) (Set.ext ((L2 _ _).1 (L1 ⊥ witt_trunc_lift p (slice_by_bool m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (e2_matrix_product _ (derivation_expansion p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, element_in_closure ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ witt_trunc_lift p (slice_by_bool m)).1).1).1⟩
  refine ⟨_, ⟨derivation_expansion p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := function_class_existence.exists_dominating_lie_element a t l1 h.tag_of.2.1 k (s m)
  exact function_class_existence.hull_idempotent_subset a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((function_class_existence.lie_ideal_kernel_subset (level_bound_propagation a i.1 (j ⊥ u)) p).trans i.2)
end diophantine_approximation_bounds_7.galois_root_adjoin
