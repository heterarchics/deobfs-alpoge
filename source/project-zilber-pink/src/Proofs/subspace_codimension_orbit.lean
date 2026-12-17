import Proofs.orbit_set_good_sets
import Proofs.subgroup_span_decomposition
import Proofs.transfer_structure_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base field_data)
open matrix_quadratic_form_bounds.F (theta_specialization filter_structure_irreducible_component_dimension_3 least_witness_exists)

structure p_adic_data_structure : Prop where
  n1 : matrix_quadratic_form_bounds.F.height_bound_implications
  matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T
  matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy
  proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom
  unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop
  p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms
  two_pow_le_ack_three : matrix_quadratic_form_bounds.F.gaussian_sum_period_domain
  pow_four_le_two_pow : matrix_quadratic_form_bounds.F.least_value_vanishing
  hecke_Hv_satisfies_condition : matrix_quadratic_form_bounds.F.main_quantitative_result
  tr : matrix_quadratic_form_bounds.F.lie_algebra_padic_definitions
  property_N : matrix_quadratic_form_bounds.F.structural_axioms
  a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3
  lv : F.theta_abelian_variety_heights
  le_H_plus_one_times_pi : F.gram_matrix_determinant
  galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber
  field_descent_valuation_3 : F.field_descent_valuation
  lie_algebra_decomp : F.axiom_dimension_formula
  action_preserves_subspace_and_rank : F.axiom_equivariance
  field_special_element_in_closure : F.special_element_in_closure
  t0 : F.spec_condition_b
  ch : N.arc_relation_property
  mul_e2_eq_self : divisibility_base_property
  al : master_axioms
  main_bounded_result : approximate_eigenvector_condition
  re : self_referential_property
  monomial_inverse_map : def_integral_approximation_bound
  spec : sl2_decomposition_existence
  fintype_index : refined_iterate_covering
  ho : automorphic_function_algebra
  embed_to_r_vector : automorphic_form_invariance_equiv
  fr : realization_and_frame_condition
  theta_specialization : analytic_torsor_property
  sp : tate_curve_property
  nu : ackermann_growth_bounds_3
  main_result_function_class_preservation_and_block_diagonal_maps : transfer_structure_congruence.direct_sum_preserves_base_change
  submatrix_2 : transfer_structure_congruence.Ab_condition_def
  M_of : transfer_structure_congruence.step_2_commutator_property

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_toric_image_set : Set A → Prop} {V W S : Set A} (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕)
theorem codimension_dim_inequality (s : is_toric_image_set S) (l : W ⊆ S) : matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ matrix_quadratic_form_bounds.F.dim X 𝓕 S - matrix_quadratic_form_bounds.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem dim_monotone_in_subspace (l : W ⊆ V) : matrix_quadratic_form_bounds.F.dim X 𝓕 W ≤ matrix_quadratic_form_bounds.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem equal_dim_implies_equal_subspace (a : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) (b : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V) (l : W ⊆ V) (d : matrix_quadratic_form_bounds.F.dim X 𝓕 V ≤ matrix_quadratic_form_bounds.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem codim_relative_least_subspace (h : IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S) : matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W = matrix_quadratic_form_bounds.F.dim X 𝓕 S - matrix_quadratic_form_bounds.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ dim_monotone_in_subspace n1 n (h.2 ⟨a, b⟩)⟩)
theorem exists_intermediate_subspace_bounded_codim (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V Y ∧ W ⊆ Y ∧ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set Y ≤ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := matrix_quadratic_form_bounds.F.dim X 𝓕 '' {Y | matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set Y ≤ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => dim_monotone_in_subspace n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => dim_monotone_in_subspace n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem identity_lift_in_equivalence_class (v : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V) (f : {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.Finite) : ∃ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set V ≤ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := exists_intermediate_subspace_bounded_codim n1 n (is_toric_image_set := is_toric_image_set) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure OpSubgroupStructure (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (𝓕 : Set (vec_2 D.n ℝ → ℂ)) : Prop where
  ar : galois_scheme_definitions D.L D.y₀ Γ
  g1 : Γ ≤ D.tag_of 1
  e : ring_like_structure_on_relation D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕
  cl : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set Γ W = W
  n : filter_structure_irreducible_component_dimension_3 D.X 𝓕
  gen : field_data D.X 𝓕
  p_lifts_to_ring : ∀ U y, D.compatible_tau_lie U y → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 (jet_universe_contains_special_set Γ (D.shifted_set U y)) ∧ matrix_quadratic_form_bounds.F.dim D.X 𝓕 (jet_universe_contains_special_set Γ (D.shifted_set U y)) = D.product_height U y

variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {𝓕 𝓕' : Set (vec_2 D.n ℝ → ℂ)} {V W S : Set (vec_2 D.n ℝ)} {p : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
theorem OpSubgroupStructure.congr (h : OpSubgroupStructure D Γ 𝓕) (c : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕' W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set Γ W = W) : OpSubgroupStructure D Γ 𝓕' := by
  have e : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, shift_two, degree_triple, square_cubic_bound⟩, g, l⟩ := h
  unfold matrix_quadratic_form_bounds.F.irreducible_chain_indices matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 at square_cubic_bound
  unfold field_data matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 at g
  unfold matrix_quadratic_form_bounds.F.dim matrix_quadratic_form_bounds.F.irreducible_chain_indices matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 at l
  rw [e] at d n1 shift_two degree_triple square_cubic_bound g l
  exact ⟨a, b, d, c, ⟨n1, shift_two, degree_triple, square_cubic_bound⟩, g, l⟩
theorem compatible_structure_canonical_family (v : p_adic_data_structure) (ar : galois_scheme_definitions D.L D.y₀ Γ) : OpSubgroupStructure D Γ (alternating_form D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.mul_e2_eq_self D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, m_divisible_by_three, le, iterate_B_le_ack_iterate_3, nm, c, c', n0, n, gen, sp, e⟩ := normal_basis_exists v.n1 v.proj_second_component v.p2 v.lv v.main_bounded_result v.fintype_index v.ho v.embed_to_r_vector v.theta_specialization v.sp B ar
  refine ⟨ar, g1, e, (v.embed_to_r_vector D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, automorphic_forms.complex_factorization.orbit_closure_empty_orbit_closure_filter⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [automorphic_forms.complex_factorization.orbit_closure_union_orbit_closure_filter, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [automorphic_forms.complex_factorization.dim_invariant_under_gamma_closure c'.cl v.n1 n c'.act c'.box_projection_property (automorphic_forms.complex_factorization.orbit_closure_subset_of_invariant c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := automorphic_forms.complex_factorization.exists_preimage_under_gamma c'.cl v.n1 n c'.act c'.box_projection_property w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((automorphic_forms.complex_factorization.subset_of_union_orbits c'.act (filter_set_subset_of_base y.1)).trans u)
    exact ⟨Z, z, (automorphic_forms.complex_factorization.orbit_monotone_irreducible_component_dimension_3 l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.sub_2 (sp U y u)
    have b := automorphic_forms.complex_factorization.dim_gamma_image_equals_dim c'.cl v.n1 n c'.act c'.box_projection_property (sp U y u)
    rw [← automorphic_forms.complex_factorization.dim_gamma_image_equals_dim c.cl v.n1 n c.act c.box_projection_property (sp U y u), group_span_via_action, group_span_via_action, hull_idempotent_subset le, hull_idempotent_subset iterate_B_le_ack_iterate_3,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [group_span_via_action, hull_idempotent_subset le] at a
    exact ⟨a, b⟩
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (lv : F.theta_abelian_variety_heights) (f : symmetric_matrix_def D 1 Γ) : galois_scheme_definitions D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => gamma_in_level3_implies_L_property lv (f.1 g), _, finite_range fun a : D.tag_of 1 ⧸ Γ.subgroupOf (D.tag_of 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.tag_of 1)) ⟨γ, congruent_implies_filtration_one lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem compatible_structure_from_base (v : p_adic_data_structure) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : OpSubgroupStructure D (D.tag_of 3) (theta_specialization θ) :=
  (compatible_structure_canonical_family v (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index D).1 3 three_pos))).congr (v.main_bounded_result D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (nat_le_mul_class D.n) := Function.Surjective.countable
  (f := fun s : Finset (vec_2 D.n ℚ) => Submodule.span ℚ (s : Set (vec_2 D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem orbit_map_monotone (l : W ⊆ V) : jet_universe_contains_special_set Γ W ⊆ jet_universe_contains_special_set Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem orbit_closure_translation_invariant {γ} (g : γ ∈ Γ) (W : Set (vec_2 D.n ℝ)) : jet_universe_contains_special_set Γ (multiplicative_action_instance γ '' W) = jet_universe_contains_special_set Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (action_composition_group_action_height_bounds_2 _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [action_composition_group_action_height_bounds_2, action_inv_right]⟩)
theorem orbit_closure_of_bot {n : ℕ} : real_span_lie (⊥ : nat_le_mul_class n) = ⊥ := eq_bot_iff.2 (L.real_span_le_iff.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem trivial_submodule_point_properties (u : p ∈ D.X) : D.compatible_tau_lie ⊥ p ∧ D.shifted_set ⊥ p = {p} ∧ D.product_height ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (orbit_closure_of_bot.le (L.coe_mem_real_span v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (orbit_closure_of_bot.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [data_bundle_almost_complex_lattice_automorphic.product_height, orbit_closure_of_bot, bot_inf_eq, finrank_bot]⟩
theorem dimension_monotone_in_submodule {U' : nat_le_mul_class D.n} (l : U ≤ U') : D.product_height U p ≤ D.product_height U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.real_span_mono.2 l)))
theorem point_stabilizer_le_submodule (h : D.good_sequence_properties U p) : D.minimal_sub_object p ≤ U := sInf_le h.2
theorem orbit_closure_of_point_orbit_is_arithmetic (h : D.good_sequence_properties U p) : schneider_transcendence_height D.L D.y₀ Γ (jet_universe_contains_special_set Γ (D.shifted_set U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (jet_universe_contains_special_set Γ) (membership_gives_decomposition h).2.symm⟩
theorem y0_map_eq_fun_comp : orbit_set_def D.L D.y₀ Γ = fun U y => jet_universe_contains_special_set Γ (D.shifted_set U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace OpSubgroupStructure
variable (h : OpSubgroupStructure D Γ 𝓕)
include h
theorem action_preserves_membership (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : multiplicative_action_instance γ p ∈ W := closure_eq_invariant_set.1 ((h.cl W).1 w).2 γ g p u
theorem action_preserves_subset_orbit_closure_properties (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 W) (l : V ⊆ W) : jet_universe_contains_special_set Γ V ⊆ W := (orbit_map_monotone l).trans ((h.cl W).1 w).2.le
theorem scaled_y0 (u : p ∈ D.X) : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 (jet_universe_contains_special_set Γ {p}) ∧ matrix_quadratic_form_bounds.F.dim D.X 𝓕 (jet_universe_contains_special_set Γ {p}) = 0 := by
  have := h.p_lifts_to_ring ⊥ p (trivial_submodule_point_properties u).1
  rwa [(trivial_submodule_point_properties u).2.1, (trivial_submodule_point_properties u).2.2] at this
theorem opt (zp : main_subgroup_property) : matrix_quadratic_form_bounds.F.finite_witness_set D.X 𝓕 (schneider_transcendence_height D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3 at this
  rw [h.e] at this
  exact this
variable (v : p_adic_data_structure)
include v
theorem orbit_set_decomposition (s : schneider_transcendence_height D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.good_sequence_properties U p ∧ S = jet_universe_contains_special_set Γ (D.shifted_set U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := exists_image_cover v.lv (h.g1 g) a
  have b : D.good_sequence_properties U' (multiplicative_action_instance γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (membership_gives_decomposition b).2, ← e, orbit_closure_translation_invariant g]; rfl⟩
theorem orbit_is_least_element (u : p ∈ D.X) : IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ p ∈ S} (jet_universe_contains_special_set Γ (D.shifted_set (D.minimal_sub_object p) p)) :=
  ⟨⟨orbit_closure_of_point_orbit_is_arithmetic (L.projection_satisfies_relation u), subset_of_saturation _ _ (y_in (L.strong_implies_weak_condition (L.projection_satisfies_relation u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.orbit_set_decomposition v s.1 s.2; e ▸ orbit_map_monotone fun _ t => ⟨t.1, L.real_span_mono.2 (point_stabilizer_le_submodule a) t.2⟩⟩
theorem snd : least_witness_exists D.X 𝓕 (schneider_transcendence_height D.L D.y₀ Γ) := automorphic_forms.complex_factorization.orbit_is_least_element h.gen
  ((countable_range fun U => jet_universe_contains_special_set Γ (h_omega_set D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.orbit_set_decomposition v s (e.ge (subset_of_saturation _ _ b)); e ▸ (h.p_lifts_to_ring U _ (L.strong_implies_weak_condition a)).1)
  fun _ u => ⟨_, h.orbit_is_least_element v u⟩
theorem sd_bounded_by_dim (s : schneider_transcendence_height D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ matrix_quadratic_form_bounds.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.orbit_set_decomposition v s u
  exact (dimension_monotone_in_submodule (point_stabilizer_le_submodule a)).trans (h.p_lifts_to_ring U p (L.strong_implies_weak_condition a)).2.ge
theorem identity_lift_in_equivalence_class (zp : main_subgroup_property) (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 V) : ∃ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X 𝓕 (schneider_transcendence_height D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := auxiliary_structure_parametric_polynomial_construction_3.identity_lift_in_equivalence_class v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := filter_set_subset_of_base w.1 u
  have k := h.p_lifts_to_ring _ p (L.strong_implies_weak_condition (L.projection_satisfies_relation x))
  have := (c _ (h.scaled_y0 x).1 (h.action_preserves_subset_orbit_closure_properties w.1 (singleton_subset_iff.2 u)) fun t => z (t (subset_of_saturation _ _ rfl))).trans
    (codimension_dim_inequality (h.orbit_is_least_element v x).1.1 (h.action_preserves_subset_orbit_closure_properties k.1.1 (singleton_subset_iff.2 (h.orbit_is_least_element v x).1.2)))
  rw [k.2, (h.scaled_y0 x).2] at this
  simpa [data_bundle_almost_complex_lattice_automorphic.sd] using this
end OpSubgroupStructure

end almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3
