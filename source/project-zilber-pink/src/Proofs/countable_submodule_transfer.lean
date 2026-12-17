import Proofs.complex_inner_product
import Proofs.zero_set_separation
import Proofs.admissible_map_filter_dim

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure Module
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F
open theta_series_lie_algebra (pair_well_formed)
open theta_series_lie_algebra.siegel_parabolic_covering (up v_subset_x separation_pushforward_via_up up_surjective_on_subset teichmuller_downward mem_up_iff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

theorem submodule_countability (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem countable_set_B_L : Countable (B.L r) :=
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := submodule_countability (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ)
  have : Countable (matrix_quadratic_form_bounds.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := submodule_countability (vec_2 B.E.n ℚ)
  inferInstance
theorem finrank_dim_modular_inequality {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem partial_coroot_sum_monotone_in_lattice {l l' : B.L r} (h : l ≤ l') (z : B.P r) : shifted_set l z ⊆ shifted_set l' z := fun _ t => ⟨theta_series_lie_algebra.lie_ideal_kernel_subset h.1 _ t.1, t.2.1, bounded_lattice_approximation.integral_form_monotone h.2 t.2.2⟩
theorem opaque_set_function_monotone_in_subset {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : augmented_filter_structure.tangent_space_def V z ≤ augmented_filter_structure.tangent_space_def W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (ad_J_is_idempotent_cubed : 3 ∣ M)
include a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed
theorem orbit_preserves_separation {κ : Type} {θ : B.P r → κ → ℂ} (monomial_to_poly : ∀ x ∈ B.X r, ∀ z ∈ B.X r, valid_params_probabilistic_independence_bounds (θ x) (θ z) ↔ z ∈ jet_universe_contains_special_set M (shifted_set (pair_well_formed g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) {δ} (v : δ ∈ B.D.tag_of M) : map_submodule_by_linear γ δ z ∈ B.X r ∧ valid_params_probabilistic_independence_bounds (θ z) (θ (map_submodule_by_linear γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (trace_nonneg_from_posdef g r B).1 γ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) δ (set_antitone_in_M x.lv _ ad_J_is_idempotent_cubed v)
  ⟨(t z m).1, (monomial_to_poly z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨theta_series_lie_algebra.y_in _ m.1, bounded_lattice_approximation.y_in ((maps_into_E_X B m.1).2 m.2)⟩, rfl⟩⟩

theorem main_transfer_theorem_point_properties (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (iterated_power_tower_bounded_height_finiteness : polynomial_step_bound) {B₂ : augmented_filter_structure (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (perm_cond_apply : is_product_embedding e)
    (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 b_element ζ}
    (monomial_to_poly : presentation_data_descent_data_frobenius_lifting (B.X r) θ 𝒯) (property_embedding_monotone_in_R : ∀ x ∈ B.X r, ∀ z ∈ B.X r, valid_params_probabilistic_independence_bounds (θ x) (θ z) ↔ z ∈ jet_universe_contains_special_set M (shifted_set (pair_well_formed g 𝔲, ⊥) x))
    (poly_height_bound : presentation_data_descent_data_frobenius_lifting (B₂.X (r + r)) Θ b_element)
    (h_decreasing_seq_2 : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), valid_params_probabilistic_independence_bounds (Θ x) (Θ z) ↔ z ∈ jet_universe_contains_special_set M (shifted_set (pair_well_formed (g + g) (double_submodule_via_product 𝔲), ⊥) x))
    (al : ∀ l x, compatible_tau_lie l x → pair_well_formed g 𝔲 ≤ l.1 → is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) (jet_universe_contains_special_set M (shifted_set l x)) ∧
      dim (B.X r) (theta_specialization θ) (jet_universe_contains_special_set M (shifted_set l x)) + finrank ℚ 𝔲 = product_height l x)
    (al₂ : ∀ l x, compatible_tau_lie l x → pair_well_formed (g + g) (double_submodule_via_product 𝔲) ≤ l.1 → is_irreducible_component_irreducible_component_dimension_3 (B₂.X (r + r)) (theta_specialization Θ) (jet_universe_contains_special_set M (shifted_set l x)) ∧
      dim (B₂.X (r + r)) (theta_specialization Θ) (jet_universe_contains_special_set M (shifted_set l x)) + finrank ℚ (double_submodule_via_product 𝔲) = product_height l x)
    (w_is_grade_zero : ∀ W (𝒞 : Set (Set (B.P r))), is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, ring_like_structure_on_relation (B.X r) (theta_specialization θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (main_existence_with_rank : Spec (B₂.X (r + r)) Θ (is_toric_image_set M (double_submodule_via_product 𝔲)) (closure_transfer_across_spans M (double_submodule_via_product 𝔲)) (bound_predicate M) ζ)
    (zp : finite_witness_set (B₂.X (r + r)) (theta_specialization Θ) (is_toric_image_set M (double_submodule_via_product 𝔲)))
    (c2 : ∀ W, ring_like_structure_on_relation (B.X r ×ˢ B.X r) (theta_specialization fun p => top_level_sigma_equals_base (θ p.1) (θ p.2)) W ↔ ring_like_structure_on_relation (B.X r ×ˢ B.X r) (theta_specialization fun p => Θ (pair_element e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : least_witness_exists (B.X r) (theta_specialization θ) (is_special_set_automorphic_transfer_framework M 𝔲 p) ∧ finite_witness_set (B.X r) (theta_specialization θ) (is_special_set_automorphic_transfer_framework M 𝔲 p) := by
  have no := (a.G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1
  have first_component_2 := (a.G.f.dimension_equals_height _ _ _ _ _ poly_height_bound).1
  have m : ∀ z ∈ B.X r, pair_element e p z ∈ B₂.X (r + r) := fun z t => (pair_element_in_X_iff perm_cond_apply).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, pair_element e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (pair_element_in_X_iff perm_cond_apply).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have fiber_norm_scaling := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have existence_of_torsion_free_subalgebra := @membership_iff_exists_line_segment g r M 𝔲 B B₂ e a y perm_cond_apply p witt_trunc_lift iterated_power_tower_bounded_height_finiteness
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have iterated_power_tower_bounded_height_finiteness := (iterated_power_tower_bounded_height_finiteness g r B B B₂ e E₂ e₂ perm_cond_apply p₂).1 p hp
  have cl : ∀ W, ring_like_structure_on_relation (B.X r) (theta_specialization θ) W ↔ ring_like_structure_on_relation (B.X r) (theta_specialization fun z => Θ (pair_element e p z)) W := fun W => ⟨fun c =>
    project_all ((c2 (B.X r ×ˢ W)).1 (separation_reindex (scalar_multiple_property_integrality_embedding_bounded (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (project_all c Prod.snd id (Set.prod_mono_right (v_subset_x c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => monomial_to_poly.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (v_subset_x c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => separation_iff_pointwise.2 ⟨v_subset_x c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (separation_iff_pointwise.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (separation_iff_pointwise.1 (constant_factor_removal (v := θ p) (ψ := θ) (project_all (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (pair_element e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (pair_element e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨v_subset_x c h, v q h⟩, w'⟩⟩⟩
  have discriminant_coeff : ring_like_structure_on_relation (B₂.X (r + r)) (theta_specialization Θ) (up (B₂.X (r + r)) Θ (pair_element e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.pair_product_compat g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, good_sequence_properties (𝔥, ⊤) (pair_element e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (maps_into_E_X B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.mem_real_span_top⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (le_of_span_inclusion a.l (symmetry_preserved_under_double witt_trunc_lift) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (mem_span_double_iff_pair a.l witt_trunc_lift hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : ring_like_structure_on_relation (B₂.X (r + r)) (theta_specialization Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => pair_element e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => membership_propagation c (element_in_closure ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := sumElimReindex_surjective e t
      have s := pair_in_X_implies_components_in_X perm_cond_apply (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := orbit_preserves_separation a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed h_decreasing_seq_2 ((pair_element_in_X_iff perm_cond_apply).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert separation_pushforward_via_up c' ((c2 _).1 (scalar_multiple_property_integrality_embedding_bounded (zmod_char_group_homomorphism (φ := fun q : B.P r × B.P r => θ q.1) (monomial_to_poly.ne p hp) fun q t => monomial_to_poly.ne _ t.1) fun q t => monomial_to_poly.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, complex_vector_self_inner _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, theta_series_lie_algebra.C.relation_trans_bounded_dependence_structure (membership_propagation ((c2 _).2 (zmod_char_group_homomorphism (poly_height_bound.ne _ (m _ u.2)) fun q t => poly_height_bound.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, complex_vector_self_inner _⟩ u (pairwise_product_proportional_integrality_embedding_bounded v (complex_vector_self_inner _))).2 s⟩
  have is_unit_det_of_is_unit : ∀ W, ring_like_structure_on_relation (B.X r) (theta_specialization θ) W → {z ∈ B.X r | pair_element e p z ∈ up (B₂.X (r + r)) Θ (pair_element e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (mem_up_iff m ((cl W).1 c) h.1).1 h.2, fun h => ⟨v_subset_x c h, (mem_up_iff m ((cl W).1 c) (v_subset_x c h)).2 h⟩⟩
  have hy : theta_series_lie_algebra.K.admissible_map_filter.lie_submodule_congruence_data (B.X r) (theta_specialization θ) (B₂.X (r + r)) (theta_specialization Θ) (up (B₂.X (r + r)) Θ (pair_element e p)) :=
    ⟨fun W W₁ => by ext T; simp only [theta_series_lie_algebra.siegel_parabolic_covering.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [theta_series_lie_algebra.siegel_parabolic_covering.up], ⟨fun W c => ⟨separation_pushforward_via_up discriminant_coeff ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, v_subset_x c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← is_unit_det_of_is_unit W c, e, is_unit_det_of_is_unit W₁ c₁], fun W' c => ⟨_, (cl _).2 (teichmuller_downward m c.1), up_surjective_on_subset m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have vec_val_fin_to_nat_valued : ∀ l z, good_sequence_properties l (pair_element e p z) → pair_well_formed (g + g) (double_submodule_via_product 𝔲) ≤ l.1 → is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) (jet_universe_contains_special_set M {w | good_sequence_properties l (pair_element e p w)}) ∧
      dim (B.X r) (theta_specialization θ) (jet_universe_contains_special_set M {w | good_sequence_properties l (pair_element e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(augmented_filter_structure.tangent_space_def (shifted_set l (pair_element e p z)) (pair_element e p z) ⊓ augmented_filter_structure.tangent_space_def (pair_element e p '' B.X r) (pair_element e p z)) := fun l z h u => by
    have t := (pair_in_X_implies_components_in_X perm_cond_apply h).2
    obtain ⟨k, o, u', q⟩ := box_sum_over_finite_set a y perm_cond_apply witt_trunc_lift h u
    obtain ⟨k₁, o₁, q₁, d⟩ := iterated_power_tower_bounded_height_finiteness k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := iterated_power_tower_bounded_height_finiteness (𝔭, ⊤) z ⟨(p2 _ t.1).1.top_divides_y0 a.l, (maps_into_E_X B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
    rw [show shifted_set (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (maps_into_E_X B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (maps_into_E_X B s.1).2 s.2, L.mem_real_span_top⟩⟩] at q₂
    have q₃ : shifted_set l (pair_element e p z) ∩ shifted_set k₂ (pair_element e p z) = shifted_set k₁ (pair_element e p z) := by
      rw [show shifted_set k₂ (pair_element e p z) = _ from q₂, show shifted_set k₁ (pair_element e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (pair_in_X_implies_components_in_X perm_cond_apply s).2, rfl⟩
    rw [← q, ← show shifted_set k₂ (pair_element e p z) = pair_element e p '' B.X r from q₂, ← (choice_q_H_pi_bound _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((fiber_norm_scaling _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (choice_q_H_pi_bound _ _ B₂ k₁ (pair_element e p z) o₁).2.1, show product_height k₁ (pair_element e p z) = _ from d]
    exact al k z o u'
  have e2_matrix_product : ∀ S, is_special_set_automorphic_transfer_framework M 𝔲 p S → is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := existence_of_torsion_free_subalgebra.1 h
    exact (vec_val_fin_to_nat_valued l z k u).1
  have am : ∀ z ∈ B.X r, good_sequence_properties (combined_lie_algebra (double_submodule_via_product 𝔲) (pair_element e p z)) (pair_element e p z) := fun z t => ((l1 _ _ B₂).1 _ (symmetry_preserved_under_double witt_trunc_lift) _ (m z t)).1
  let F := fun z => jet_universe_contains_special_set M {w | good_sequence_properties (combined_lie_algebra (double_submodule_via_product 𝔲) (pair_element e p z)) (pair_element e p w)}
  have list_to_fin_function : ∀ z ∈ B.X r, is_special_set_automorphic_transfer_framework M 𝔲 p (F z) := fun z t => existence_of_torsion_free_subalgebra.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have monomial_inverse_map : ∀ S, is_special_set_automorphic_transfer_framework M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := existence_of_torsion_free_subalgebra.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (orbit_map_monotone fun t k => ?_).trans (hull_idempotent_subset a fun _ s => (pair_in_X_implies_components_in_X perm_cond_apply s).2)
    have complement_wrt_subalgebra_sup := (pair_in_X_implies_components_in_X perm_cond_apply s).2
    have i' := theta_series_lie_algebra.bounded_element_satisfies_condition a.l i
    have mt := (orbit_preserves_separation a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed property_embedding_monotone_in_R (pair_in_X_implies_components_in_X perm_cond_apply k).2 (inv_mem i) (inv_mem j)).1
    have make_tuple : map_submodule_by_linear γ δ (map_submodule_by_linear γ⁻¹ δ⁻¹ t) = t := by simpa using inverse_cancels a (theta_series_lie_algebra.units_inv a.l i') δ⁻¹ (pair_in_X_implies_components_in_X perm_cond_apply k).2
    obtain ⟨γ', c, δ', d, f⟩ := exists_compatible_derivatives a perm_cond_apply x.lv hp i' (set_antitone_in_M x.lv _ ad_J_is_idempotent_cubed j)
    have k' := ((ad _ _ (am _ (orbit_preserves_separation a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed property_embedding_monotone_in_R complement_wrt_subalgebra_sup i j).1)).2 _).2 k
    rw [f w complement_wrt_subalgebra_sup, ← (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 (symmetry_preserved_under_double witt_trunc_lift) c d (m w complement_wrt_subalgebra_sup)).2.1, ← make_tuple, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (partial_coroot_sum_monotone_in_lattice (level_bound_propagation a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, make_tuple.symm⟩
    rwa [Set.mem_setOf_eq, ← inverse_cancels a c δ' (m _ mt), ← q, inverse_cancels a c δ' ⟨z.1.1, (maps_into_E_X B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @countable_set_B_L _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := w_is_grade_zero W (F '' W) h ((Set.countable_range fun l => jet_universe_contains_special_set M {w | good_sequence_properties l (pair_element e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (e2_matrix_product _ (list_to_fin_function z (v_subset_x h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, element_in_closure (am z (v_subset_x h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | is_special_set_automorphic_transfer_framework M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨list_to_fin_function z (v_subset_x h.1 u), v⟩, fun S s => monomial_inverse_map S s.1 z (s.2 u)⟩
  have relation_monotone_zero_level : ∀ W, is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) W → ∀ z ∈ W, W ⊆ F z →
      codimension_irreducible_component_dimension_3 (B₂.X (r + r)) (theta_specialization Θ) (is_toric_image_set M (double_submodule_via_product 𝔲)) (up (B₂.X (r + r)) Θ (pair_element e p) W) + finrank ℚ (double_submodule_via_product 𝔲) + dim (B.X r) (theta_specialization θ) (F z) =
        codimension_irreducible_component_dimension_3 (B.X r) (theta_specialization θ) (is_special_set_automorphic_transfer_framework M 𝔲 p) W + product_height (combined_lie_algebra (double_submodule_via_product 𝔲) (pair_element e p z)) (pair_element e p z) := fun W h z u v => by
    have t := v_subset_x h.1 u
    obtain ⟨s1, s2⟩ := main_existence_with_rank.least _ (m z t)
    have c := (main_existence_with_rank.sub _ s1.1).1.1
    have c' := (cl _).2 (teichmuller_downward m c)
    have cancellation_mod_three : ∀ w ∈ F z, pair_element e p w ∈ closure_transfer_across_spans M (double_submodule_via_product 𝔲) (pair_element e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, shift_two⟩ := orbit_preserves_separation a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed property_embedding_monotone_in_R (pair_in_X_implies_components_in_X perm_cond_apply f).2 b d
      exact (membership_propagation c' ⟨(pair_in_X_implies_components_in_X perm_cond_apply f).2, element_in_closure (((ad _ _ (am z t)).2 _).2 f)⟩ n1 shift_two).2
    rw [dimension_identity a.G.f.height_bound_implies_2 no (le W h z u v), dimension_identity a.G.f.height_bound_implies_2 first_component_2 (is_toric_image_set := is_toric_image_set M (double_submodule_via_product 𝔲)) (Z := closure_transfer_across_spans M (double_submodule_via_product 𝔲) (pair_element e p z))
      (W := up (B₂.X (r + r)) Θ (pair_element e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => membership_propagation c (cancellation_mod_three w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, complex_vector_self_inner _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := theta_series_lie_algebra.K.admissible_map_filter.dim_eq_under_morphism hy h.1
    unfold augmented_filter_structure.closure_transfer_across_spans
    omega
  refine ⟨⟨e2_matrix_product, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((theta_series_lie_algebra.K.admissible_map_filter.admissible_map_preserves_compactness hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(theta_series_lie_algebra.K.admissible_map_filter.admissible_map_preserves_compactness hy o.1.1).1 o.1, theta_series_lie_algebra.K.admissible_map_filter.mono hy o.2.1, fun W' c1 c2 abs_le_one_cases => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := theta_series_lie_algebra.K.admissible_map_filter.exists_tau_matching_JQ hy c1.1 (abs_le_one_cases.trans (theta_series_lie_algebra.K.admissible_map_filter.g_S_bound hy hV.1).2)
  have s := (theta_series_lie_algebra.K.admissible_map_filter.admissible_map_preserves_compactness hy c).2 c1
  have at_5 := (theta_series_lie_algebra.K.admissible_map_filter.admissible_map_strict_subset_iff hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s at_5 (theta_series_lie_algebra.K.admissible_map_filter.identity_2 hy c hV.1 abs_le_one_cases)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (at_5.1 u)
  have complement_wrt_subalgebra_sup := (pair_in_X_implies_components_in_X perm_cond_apply f).2
  have d1 := relation_monotone_zero_level W o.1 w (membership_propagation o.1.1 u complement_wrt_subalgebra_sup (theta_series_lie_algebra.C.frac_ring_poly_relation_is_symmetric (orbit_preserves_separation a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed property_embedding_monotone_in_R complement_wrt_subalgebra_sup b d).2))
    (v.trans (monomial_inverse_map _ (list_to_fin_function w complement_wrt_subalgebra_sup) _ ⟨γ, b, δ, d, w, am w complement_wrt_subalgebra_sup, rfl⟩))
  have d2 := relation_monotone_zero_level W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (vec_val_fin_to_nat_valued _ w (am w complement_wrt_subalgebra_sup) le_sup_right).2
  have D4_vec_mul_injective : dim _ _ (F z₁) + _ = _ := (vec_val_fin_to_nat_valued _ w f le_sup_right).2
  have complex_sum_bounded_by := finrank_dim_modular_inequality (opaque_set_function_monotone_in_subset (partial_coroot_sum_monotone_in_lattice (level_bound_propagation a f le_sup_right) (pair_element e p w)) (pair_element e p w)) (augmented_filter_structure.tangent_space_def (pair_element e p '' B.X r) (pair_element e p w))
  rw [(choice_q_H_pi_bound _ _ B₂ _ _ (ad _ _ (am w complement_wrt_subalgebra_sup)).1).2.1, (choice_q_H_pi_bound _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((fiber_norm_scaling _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (v_subset_x c u₁)))).2.2.1] at complex_sum_bounded_by
  omega
omit trace_nonneg_from_posdef ad_J_is_idempotent_cubed

theorem opaque_main_implication_from_hypotheses (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) : main_implication_statement_automorphic_transfer_framework := by
  intro trace_nonneg_from_posdef l1 _ iterated_power_tower_bounded_height_finiteness _ monomial_to_poly _ al w_is_grade_zero S sp zp g
  refine theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop (g + g)) (a.b.sym_sub_nonempty (g + g))))
    (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (monomial_to_poly g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (al g) (w_is_grade_zero g)))) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (monomial_to_poly (g + g)) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (al (g + g)) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_c_2, hg₂⟩, mu⟩, monomial_to_poly, al, w_is_grade_zero⟩, poly_height_bound, al₂, sp, zp⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B p hp
  obtain ⟨B₂, e, perm_cond_apply⟩ : ∃ (B₂ : augmented_filter_structure (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), is_product_embedding e :=
    let ⟨D, e, perm_cond_apply⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.zero_is_symplectic (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, perm_cond_apply⟩
  obtain ⟨h_cover_exists⟩ := mu (r + r) _ (symmetry_preserved_under_double 𝒟.symm)
  have b := ((S.C B.D).base M m0 ad_J_is_idempotent_cubed).1
  have b₂ := ((S.C B₂.D).base M m0 ad_J_is_idempotent_cubed).1
  obtain ⟨⟨𝒯, monomial_to_poly⟩, property_embedding_monotone_in_R⟩ := monomial_to_poly r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ b
  obtain ⟨⟨b_element, poly_height_bound⟩, h_decreasing_seq_2⟩ := poly_height_bound _ _ h_cover_exists ad_J_is_idempotent_cubed B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ h_cover_exists ad_J_is_idempotent_cubed B₂
  exact main_transfer_theorem_point_properties a x trace_nonneg_from_posdef ad_J_is_idempotent_cubed y l1 choice_q_H_pi_bound iterated_power_tower_bounded_height_finiteness perm_cond_apply 𝒟.symm monomial_to_poly property_embedding_monotone_in_R poly_height_bound h_decreasing_seq_2 (al r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ b) (al₂ _ _ h_cover_exists ad_J_is_idempotent_cubed B₂ _ _ _ b₂)
    (w_is_grade_zero r 𝔲 𝒟 ad_J_is_idempotent_cubed B _ _ _ b).2 sp (zp _ _ h_cover_exists ad_J_is_idempotent_cubed B₂)
    (pushforward_witness_existence a x perm_cond_apply ad_J_is_idempotent_cubed (a.b.ps_val_galois g r M c 𝒮 hg) (a.b.ps_val_galois _ _ M c₂ h_c_2 hg₂) 𝒟 h_cover_exists b b₂) hp
end automorphic_transfer_framework.T
