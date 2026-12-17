import Proofs.bounded_covering_family
import Proofs.subspace_codimension_orbit
import Proofs.nonvanishing_polynomial_construction

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3 Set
open automorphic_forms.complex_factorization (filter_set_subset_of_base)

theorem delta_bound_existence (v : p_adic_data_structure) {D : data_bundle_almost_complex_lattice_automorphic} {Γ} (ar : galois_scheme_definitions D.L D.y₀ Γ) {C : ℕ → ℕ} (h : bounded_finiteness_of_irreducible_components D.L D.y₀ Γ C) : uniform_bounding_function_property D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := compatible_structure_canonical_family v ar
  obtain ⟨c1, c2, abs_le_one_cases⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}, bounded_finite_family_with_covering D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => abs_le_one_cases W (l w)⟩
  unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 at k
  unfold dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3 at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := codimension_dim_inequality (X := D.X) (𝓕 := alternating_form D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨equal_dim_implies_equal_subspace v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [codim_relative_least_subspace v.n1 a.n t]
    omega
  have f := k {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, schneider_transcendence_height D.L D.y₀ Γ T → matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) V + matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) T < matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := U.nonvanishing_polynomial_construction.exists_intermediate_subspace_bounded_codim v.n1 a.n (schneider_transcendence_height D.L D.y₀ Γ) (a.scaled_y0 (filter_set_subset_of_base w.1 j.1)).1
      (a.action_preserves_subset_orbit_closure_properties w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨c0_prime_bound, c0_prime_bound.2.1, fun z => ?_⟩, x1 (subset_of_saturation _ _ rfl)⟩
    have := codimension_dim_inequality (X := D.X) (𝓕 := alternating_form D Γ) t (a.action_preserves_subset_orbit_closure_properties ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [c0_prime_bound.2.1.antisymm z, codim_relative_least_subspace v.n1 a.n s] at n0_times_c0_cubed_bound
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) T + 2 ≤ matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (equal_dim_implies_equal_subspace v.n1 a.n (a.scaled_y0 (filter_set_subset_of_base w.1 j.1)).1 y.1.1
    (a.action_preserves_subset_orbit_closure_properties y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem fiber_count_table (v : p_adic_data_structure) (h : uniform_bounded_finiteness) : graph_size_condition := fun n L J Γ s m a i =>
  delta_bound_existence (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end fast_growing_bounds_algebraic.G
