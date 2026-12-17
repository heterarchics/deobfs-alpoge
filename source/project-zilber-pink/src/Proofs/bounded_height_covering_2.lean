import Proofs.bounded_dependence_covering
import Proofs.lattice_covering_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open automorphic_forms.complex_factorization (filter_set_subset_of_base)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} (v : p_adic_data_structure) (ar : galois_scheme_definitions D.L D.y₀ Γ)
include v ar

theorem base_case_finite_image_property (fiber_norm_scaling : m_def_14) (col_dot_symm : submodule_correspondence_property) (ms : prop_diophantine_approximation_bound) {S : zeta_measure_structure} (cast_to_complex : trivial_spectrum S) : finite_image_property D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := compatible_structure_canonical_family v ar
  obtain ⟨u, p, q⟩ := exists_with_subfield_closure v col_dot_symm a.g1 c
  obtain ⟨t, r⟩ := existence_of_covering_element_bounded_dependence_structure v col_dot_symm a.g1 c i
  obtain ⟨E, e, h⟩ := prime_span_is_prime D D
  obtain ⟨Δ, g, b⟩ := product_extension_exists h v ar ar
  obtain ⟨m, ga⟩ := p_adic_main_theorem v fiber_norm_scaling b (equiv_under_embedding v h g p) ms cast_to_complex (s ∪ t)
  replace b := compatible_structure_canonical_family v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.filtered_ring_structure_witt_verschiebung_filtration s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → compatible_data (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (conjugate_subalgebra_exists (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : schneider_transcendence_height E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (filter_transfer_to_component h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((bounded_set_finite_bounded_dependence_structure E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => jet_universe_contains_special_set Δ (h_omega_set E.L E.y₀ U)).inter_of_left
    {T | schneider_transcendence_height E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (product_domain_iff h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (tensor_product_evaluation_formula u u)).symm ▸ conj_map_sylvester (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.projection_satisfies_relation (group_action_preserves_subset v.lv (b.g1 o) z)
  have l := b.orbit_is_least_element v z
  have l' := b.orbit_is_least_element v z'.1
  have f := (l'.2 ⟨l.1.1, b.action_preserves_membership ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (action_inv_right γ _)).mp (b.action_preserves_membership ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, one_le_y_x, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := mem_open_map_mul h v g a b l.1.1 one_le_y_x.1.1 one_le_y_x.1.2 y2
  have matrix_right_inverse : E.sd (vec_concat e x y) = _ := (b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition (L.projection_satisfies_relation z))).2.symm.trans
    ((congrArg _ g2).trans ((b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition g1)).2.trans (discrete_spectrum_product_decomposition h g1)))
  have matrix_left_inverse := sd_bound_under_equiv h i w.1 j
  have unit_shift_lemma : D.sd x ≤ _ := dimension_monotone_in_submodule (point_stabilizer_le_submodule (first_component_preserves_property h g1))
  have pair_four_eq_neg_2 := (dim_monotone_in_subspace v.n1 a.n eta2_over_eta3_cubed).trans (a.p_lifts_to_ring _ _ (second_component_preserves_property h g1).1).2.le
  obtain ⟨β, bound_iterated, _, rfl, k_leq_R_bound⟩ := (equal_dim_implies_equal_subspace v.n1 a.n (a.scaled_y0 w.1).1 one_le_y_x.1.1 (a.action_preserves_subset_orbit_closure_properties one_le_y_x.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) one_le_y_x.1.1.2.1)
  exact ⟨β, bound_iterated, Y, mem_biUnion ⟨⟨_, k, (congrArg (jet_universe_contains_special_set Δ) (membership_gives_decomposition z').2).trans f⟩, l.1.1⟩ one_le_y_x, k_leq_R_bound⟩
theorem fiber_count_table (h : uniform_bounded_degree D.L D.y₀ Γ) : bounded_maximal_covering D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := compatible_structure_canonical_family v ar
  replace c := (c V u).1
  unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 at c
  unfold dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3 at c ⊢
  rw [a.e] at c ⊢
  change {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) T + 2 ≤ matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := codimension_dim_inequality (X := D.X) (𝓕 := alternating_form D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨equal_dim_implies_equal_subspace v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [codim_relative_least_subspace v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.scaled_y0 (filter_set_subset_of_base w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ jet_universe_contains_special_set Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.action_preserves_subset_orbit_closure_properties w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := codimension_dim_inequality (X := D.X) (𝓕 := alternating_form D Γ) t (a.action_preserves_subset_orbit_closure_properties ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [equal_dim_implies_equal_subspace v.n1 a.n i w k' (by omega), codim_relative_least_subspace v.n1 a.n s]
    omega

end almost_complex_lattice_automorphic.derivation_basis_structure
