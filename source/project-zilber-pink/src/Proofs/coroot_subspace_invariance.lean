import Proofs.group_action_composition
import Proofs.lie_algebra_embedding

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {U V : nat_le_mul_class D.n} {y y' : vec_2 D.n ℝ} {γ : gl_int D.n}
theorem ad_stability_of_subspace (h : D.compatible_tau_lie U y) : ∀ a ∈ D.minimal_sub_object y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : nat_le_mul_class D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.minimal_sub_object y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ real_span_lie N from ⟨fun a u b v x w => ?_, toR_mem_span_toR.2 fun φ x w => ?_⟩)
  · rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← ad_map_linear_eq]; exact toR_mem_span_toR.1 (h.2.2 x w) φ
theorem linear_action_on_integer_vector_matches_real_embedding (γ : gl_int D.n) (y : vec_2 D.n ℝ) : map_to_real_x (int_vec_to_rat γ) *ᵥ y = multiplicative_action_instance γ y := by
  have : map_to_real_x (int_vec_to_rat γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [map_to_real_x, int_vec_to_rat]
  rw [this]; rfl
theorem partial_coroot_sum_monotone_in_lattice (h : U ≤ V) : D.shifted_set U y ⊆ D.shifted_set V y := fun _ a => ⟨a.1, real_span_mono.2 h a.2⟩
variable (x : full_theorem_hypotheses)
include x
theorem dimension_bound_for_intersection (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie V y) (s : D.shifted_set U y ⊆ D.shifted_set V y) : D.product_height U y ≤ D.product_height (U ⊓ V) y :=
  ((x.galois_gl_finite_fiber_3 D U y h).2.1 _ (inter_simultaneous_diagonalization_lie h h') fun _ a => ⟨a.1, by rw [real_span_inf]; exact ⟨a.2, (s a).2⟩⟩).1
theorem graded_hopp_exists_for_large_factorial (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie V y) (s : D.product_height U y ≤ D.product_height (U ⊓ V) y) : D.shifted_set U y ⊆ D.shifted_set V y :=
  (((x.galois_gl_finite_fiber_3 D _ y (inter_simultaneous_diagonalization_lie h h')).2.1 U h (partial_coroot_sum_monotone_in_lattice inf_le_left)).2 s).ge.trans (partial_coroot_sum_monotone_in_lattice inf_le_right)
omit x in
theorem projection_inequality_from_dimension_bound (h : D.compatible_tau_lie U y) (h' : D.compatible_tau_lie V y) (s : D.product_height U y ≤ D.product_height (U ⊓ V) y) : real_span_lie U ⊓ D.pp y ≤ real_span_lie V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 inf_le_left))
    (by rw [finrank_meet_eq_double_dim h, finrank_meet_eq_double_dim (inter_simultaneous_diagonalization_lie h h')]; omega)).ge.trans (inf_le_left.trans (real_span_mono.2 inf_le_right))
theorem equivariance_of_subspace_constructions_under_group_action (g : almost_complex_lattice_automorphic.preserves_structure D.L D.y₀ γ) (h : D.compatible_tau_lie U y) : D.compatible_tau_lie (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) ∧
    multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) ∧ D.product_height (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) = D.product_height U y ∧
    D.minimal_sub_object (multiplicative_action_instance γ y) = (D.minimal_sub_object y).map (int_vec_to_rat γ).mulVecLin ∧ (D.stewart_theorem_identity U y → D.stewart_theorem_identity (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y)) := by
  have := x.action_preserves_subspace_and_rank D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ from funext (linear_action_on_integer_vector_matches_real_embedding γ)] at this
theorem sd_decreases_under_group_action (g : almost_complex_lattice_automorphic.preserves_structure D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (multiplicative_action_instance γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := equivariance_of_subspace_constructions_under_group_action x g (strong_implies_weak_condition (projection_satisfies_relation h))
  rw [data_bundle_almost_complex_lattice_automorphic.sd, b, a]; rfl
omit x in
theorem map_mulVecLin_inv_mulVecLin_eq_id (γ : gl_int D.n) (U : nat_le_mul_class D.n) : (U.map (int_vec_to_rat γ).mulVecLin).map (int_vec_to_rat γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem map_mulVecLin_preserves_degree_bound (existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement) (g : γ ∈ D.tag_of 3) (h : D.compatible_tau_lie U y) {n : ℕ} (d : D.valuation_divisibility_property_bounded_integer_matrix_constructions U n) : D.valuation_divisibility_property_bounded_integer_matrix_constructions (U.map (int_vec_to_rat γ).mulVecLin) n := by
  obtain ⟨v, boolean_component_weight⟩ := ((x.le_H_plus_one_times_pi D U y h).2.1 n).1 d
  exact ((x.le_H_plus_one_times_pi D _ _ (equivariance_of_subspace_constructions_under_group_action x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((existence_of_commuting_projection D).choose_spec U y n v h boolean_component_weight).2.2 γ g⟩
theorem valuation_invariant_under_group_action_automorphic_transfer_framework (existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement) (g : γ ∈ D.tag_of 3) {c : ℝ} (h : H.choice_admissibility D y c) : H.choice_admissibility D (multiplicative_action_instance γ y) c := by
  obtain ⟨U, X, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h
  obtain ⟨-, -, -, bound_iterated, k_leq_R_bound⟩ := equivariance_of_subspace_constructions_under_group_action x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← map_mulVecLin_inv_mulVecLin_eq_id γ U, e, Submodule.map_bot]), k_leq_R_bound a2, bound_iterated ▸ Submodule.map_mono a3, map_mulVecLin_preserves_degree_bound x existence_of_commuting_projection g a2.1 a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩
theorem divisibility_join (existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement) (D : data_bundle_almost_complex_lattice_automorphic) (N : ℕ) : ∃ N', ∀ (U V : nat_le_mul_class D.n) y, D.compatible_tau_lie U y → D.compatible_tau_lie V y → D.compatible_tau_lie (U ⊔ V) y →
    (∃ n ≤ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U n) → (∃ n ≤ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions V n) → ∃ n ≤ N', D.valuation_divisibility_property_bounded_integer_matrix_constructions (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.valuation_divisibility_property_bounded_integer_matrix_constructions (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, shift_two⟩ ⟨m, m1, double_poly_map⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (equivariance_of_subspace_constructions_under_group_action x g' s).1
  have e := (x.le_H_plus_one_times_pi D _ _ s').1
  have d := map_mulVecLin_preserves_degree_bound x existence_of_commuting_projection (inv_mem g) s' e.choose_spec
  rw [map_mulVecLin_inv_mulVecLin_eq_id] at d
  refine ⟨_, hN ⟨(U.map (int_vec_to_rat γ).mulVecLin, V.map (int_vec_to_rat γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨map_mulVecLin_preserves_degree_bound x existence_of_commuting_projection g a shift_two, _, r, (equivariance_of_subspace_constructions_under_group_action x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨map_mulVecLin_preserves_degree_bound x existence_of_commuting_projection g b double_poly_map, _, r, (equivariance_of_subspace_constructions_under_group_action x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem strict_increase_degree_bound_exists (existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement) (M_of : transfer_structure_congruence.step_2_commutator_property) (D : data_bundle_almost_complex_lattice_automorphic) (N c : ℕ) : ∃ N', ∀ (U : nat_le_mul_class D.n) y y' t, D.compatible_tau_lie U y →
    D.shifted_set U y ⊆ D.shifted_set (D.minimal_sub_object y) y → y' ∈ D.shifted_set U y → transfer_structure_congruence.root_data_structure D U t y' → (∃ n ≤ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U n) → H.choice_admissibility D y' c →
      ∃ V, D.compatible_tau_lie V y ∧ D.shifted_set V y ⊆ D.shifted_set (D.minimal_sub_object y) y ∧ D.product_height U y < D.product_height V y ∧ ∃ n ≤ N', D.valuation_divisibility_property_bounded_integer_matrix_constructions V n := by
  obtain ⟨N', hN⟩ := divisibility_join x existence_of_commuting_projection D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, shift_two⟩ ⟨V, m, v0, v1, v2, v3, bound_g_by_beta_J⟩ => ?_⟩
  have h' := maximizer_neighborhood_membership h w
  have nm := strong_implies_weak_condition (projection_satisfies_relation h.1)
  have am := ((x.lie_algebra_decomp D _ y).1 (projection_satisfies_relation h.1)).1 y' (s w)
  have vec_mul_matrix_col_expansion : V ≤ D.minimal_sub_object y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.compatible_tau_lie (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, bound_iterated, b', k_leq_R_bound, rfl⟩ := Submodule.mem_sup.1 hb
      rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b bound_iterated) (neg_mem (ad_stability_of_subspace h' b' (v2 k_leq_R_bound) a a1))))
        (add_mem (Submodule.mem_sup_left (ad_stability_of_subspace h' a' (v2 a2) b bound_iterated)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' k_leq_R_bound)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [coe_add_2, mulVec_add, real_span_sup]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.compatible_tau_lie (U ⊔ V) y := maximizer_neighborhood_membership k ⟨h.1, real_span_mono.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', neighborhood_subset_under_tangent_order x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, shift_two⟩ ⟨m, le_max_of_le_right (by exact_mod_cast bound_g_by_beta_J), v3⟩⟩
  · obtain ⟨a, a1, b, bound_iterated, rfl⟩ := Submodule.mem_sup.1 (real_span_sup.le hz.1)
    rw [← neg_mem_iff, ← ad_y_squared_neg_one h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (projection_inequality_from_dimension_bound h nm (dimension_bound_for_intersection x h nm s) ⟨ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 a a1), _, rfl⟩)
      (ad_real_span_closure nm.2.2 _ (ad_real_span_closure nm.2.2 b (real_span_mono.2 vec_mul_matrix_col_expansion bound_iterated)))
  · have e := ((x.galois_gl_finite_fiber_3 D U y' h').2.1 _ k (partial_coroot_sum_monotone_in_lattice le_sup_left)).2 (((maximizer_dominates k' w.1).trans le).trans (maximizer_dominates h' h.1))
    have coprime_integer_valuation_unit := ((x.field_descent_valuation_3 D V y').2 v1).2.2 U y' h' ((partial_coroot_sum_monotone_in_lattice le_sup_right).trans e.ge)
    have complex_analytic_bound := mem_iff_ad_zero.1 ((((M_of D).2 y' w.1).1 _).2 (p.2 _ p.1 (ad_self_zero _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := ad_real_span_closure (W := ⊥) (fun a ha => p.2 a (coprime_integer_valuation_unit ha) (complex_analytic_bound a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← ad_y_squared_neg_one w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open theta_series_lie_algebra matrix_quadratic_form_bounds
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : triplet_structure (g + r)} (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
theorem lie_subalgebra_in_normalizer (l : symplectic_orbit_axioms_bundle) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, is_block_upper_triangular A) : 𝔩 ≤ (pair_well_formed g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.seminorm_axioms_2 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, bound_iterated, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', k_leq_R_bound, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) k_leq_R_bound, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 bound_iterated (by simp [anti_commutes_with_J])).trans (by simp [make_tuple])⟩
theorem centralizer_monotone (h : 𝔩 ≤ 𝔨) (T : triplet_structure (g + r)) : idempotent_trace_decomposition 𝔩 T ≤ idempotent_trace_decomposition 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem centralizer_subset_iff_invariant_inequality (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (h' : theta_series_lie_algebra.compatible_tau_lie 𝔨 T) : theta_series_lie_algebra.shifted_set 𝔩 T ⊆ theta_series_lie_algebra.shifted_set 𝔨 T ↔ idempotent_trace_decomposition 𝔩 T ≤ idempotent_trace_decomposition 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.orbit_topology g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (idempotent_trace_decomposition 𝔩 T) ≤ finrank ℂ (idempotent_trace_decomposition (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem centralizer_join_subset (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T) (h' : theta_series_lie_algebra.compatible_tau_lie 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : theta_series_lie_algebra.compatible_tau_lie 𝔪 T) (s : theta_series_lie_algebra.shifted_set 𝔩 T ⊆ theta_series_lie_algebra.shifted_set 𝔪 T)
    (s' : theta_series_lie_algebra.shifted_set 𝔨 T ⊆ theta_series_lie_algebra.shifted_set 𝔪 T) : theta_series_lie_algebra.shifted_set (𝔩 ⊔ 𝔨) T ⊆ theta_series_lie_algebra.shifted_set 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.orbit_topology g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := i n
  have iterate_three_eq_compose : finrank ℂ (idempotent_trace_decomposition (𝔩 ⊔ 𝔨) T) + finrank ℂ (idempotent_trace_decomposition (𝔩 ⊓ 𝔨) T) = finrank ℂ (idempotent_trace_decomposition 𝔩 T) + finrank ℂ (idempotent_trace_decomposition 𝔨 T) := inv_gamma_mul_eq_one
  have iterate_four_eq_compose := Submodule.finrank_sup_add_finrank_inf_eq (idempotent_trace_decomposition 𝔩 T) (idempotent_trace_decomposition 𝔨 T)
  rw [e] at iterate_three_eq_compose
  exact (centralizer_subset_iff_invariant_inequality a i_two_ge_one m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (centralizer_monotone le_sup_left T) (centralizer_monotone le_sup_right T)) (by omega)).ge.trans
    (sup_le ((centralizer_subset_iff_invariant_inequality a h m).1 s) ((centralizer_subset_iff_invariant_inequality a h' m).1 s')))
theorem valuation_preserved_under_group_action {𝔲 : Sub r} (witt_trunc_lift : height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {γ : multiplicative_submultiplicative (g + r)} (i : fixes_low_vectors γ) {c : ℕ} (h : height_bounds_and_theta_series_approximation.exists_nontrivial_section_with_bound 𝔲 c T) : height_bounds_and_theta_series_approximation.exists_nontrivial_section_with_bound 𝔲 c (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) := by
  obtain ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound⟩ := h
  obtain ⟨exponential_size_witness, c1⟩ := exists_equivariant_conjugate a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := approx_trace_zero a.G a.l i c1
  obtain ⟨sum_bounded_by_next_growth, -, opaque_implication_3, -⟩ := t2 T n1.1
  have implies_four_properties := ((approx_trace_zero a.G a.l i (subalgebra_action_compatibility a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have implies_conjunction_of_properties := ((approx_trace_zero a.G a.l i ((a.l.h_symplectic_axioms g r _ ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨exponential_size_witness, sum_bounded_by_next_growth n1, by rw [← opaque_implication_3, ← implies_four_properties]; exact Set.image_mono shift_two, fun u => degree_triple fun Z z => ?_, t1 c square_cubic_bound⟩
  obtain ⟨Z', integer_matrix_one, total_scale⟩ := implies_conjunction_of_properties.ge (u (opaque_implication_3.le ⟨Z, z, rfl⟩))
  rwa [← action_inv_right a.G a.l i z.1, ← total_scale, action_inv_right a.G a.l i integer_matrix_one.1]
theorem lie_chain_strict_increase_exists (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 h_lie_subalgebra : Lie (g + r)) (𝔲 theta_series_sub : Sub r) T T', height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds theta_series_sub → lie_algebra_extension_property 𝔮 𝔫 h_lie_subalgebra theta_series_sub → pair_well_formed g 𝔲 ≤ 𝔫 → theta_series_lie_algebra.good_sequence_properties 𝔮 T →
    theta_series_lie_algebra.compatible_tau_lie 𝔫 T → T' ∈ theta_series_lie_algebra.shifted_set 𝔫 T → theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra T' → theta_series_lie_algebra.shifted_set 𝔫 T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T → spectral_gap_data 𝔫 N → height_bounds_and_theta_series_approximation.exists_nontrivial_section_with_bound theta_series_sub c T' →
      ∃ 𝔪, theta_series_lie_algebra.compatible_tau_lie 𝔪 T ∧ pair_well_formed g 𝔲 ≤ 𝔪 ∧ theta_series_lie_algebra.shifted_set 𝔪 T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T ∧ theta_series_lie_algebra.product_height 𝔫 T < theta_series_lie_algebra.product_height 𝔪 T ∧ spectral_gap_data 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.approx_eigen_valuation g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.approx_eigen_valuation g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 h_lie_subalgebra 𝔲 theta_series_sub T T' witt_trunc_lift cross_term_hyp_2 s u val_in_ring_of_int n w ex_witness_2 h_mu_property sz ⟨𝔨, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ => ?_⟩
  have galois_gl_finite_fiber := a.l.orbit_topology g r
  have gram_matrix_determinant := (a.l.orbit_stabilizer_axioms_2 g r).2.2
  obtain ⟨n', w_of_EE_identity, w_of_WEx_identity⟩ := (galois_gl_finite_fiber 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := units_inv a.l i
  have back : ∀ 𝔩, theta_series_lie_algebra.compatible_tau_lie 𝔩 T' → spectral_gap_data 𝔩 (max N c) → ∃ subalgebra_normalizer ∈ 𝒩, ∃ h_main_5, compatible_data (omega_is_good γ⁻¹.1) subalgebra_normalizer h_main_5 ∧ theta_series_lie_algebra.compatible_tau_lie subalgebra_normalizer (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') ∧
      theta_series_lie_algebra.shifted_set subalgebra_normalizer (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') = matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔩 T' ∧ ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔩 → pair_well_formed g 𝔲 ≤ subalgebra_normalizer := fun 𝔩 h z => by
    obtain ⟨coset_elem, c1⟩ := exists_equivariant_conjugate a.G γ 𝔩
    obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := approx_trace_zero a.G a.l i c1
    obtain ⟨subalgebra_normalizer, m, -, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := (hN _ _ hr (t1 _ z)).2 ((sum_bounded_by_next_growth T' w.1).1 h)
    exact ⟨subalgebra_normalizer, m, _, (exists_equivariant_conjugate a.G γ⁻¹ subalgebra_normalizer).choose_spec, x1, c0_prime_bound.trans (sum_bounded_by_next_growth T' w.1).2.2.1.symm, fun 𝔲 e => n0_times_c0_cubed_bound 𝔲 (t2 𝔲 e)⟩
  obtain ⟨h_weight_result, m1, -, -, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := back 𝔫 n' (counting_function_monotone_in_k sz (le_max_left _ _))
  obtain ⟨h_poly_map, double_poly_map, -, -, one_le_y_x, y2, -⟩ := back 𝔨 matrix_right_inverse (counting_function_monotone_in_k pair_four_eq_neg_2 (le_max_right _ _))
  have u1 : pair_well_formed g theta_series_sub ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (gram_matrix_determinant T n.1).2.2.2.2.2 𝔲 witt_trunc_lift |>.1
  have am' := am.kernel_membership_iff_stability.1 (h_mu_property w)
  have equiv_gamma_in_lie_algebra := ((galois_gl_finite_fiber _ T (am.top_divides_y0 a.l)).2.1 T' (h_mu_property w)).2.1
  have km : theta_series_lie_algebra.shifted_set 𝔨 T' ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T' := matrix_left_inverse.trans (by
    rw [combined_lie_algebra, sup_comm]
    exact centralizer_join_subset a ((gram_matrix_determinant T' w.1).2.2.2.2.2 theta_series_sub cross_term_hyp_2).2.1 ((gram_matrix_determinant T' w.1).1.top_divides_y0 a.l) (lie_subalgebra_in_normalizer a.l theta_series_sub (gram_matrix_determinant T' w.1).1.2.1) (am'.top_divides_y0 a.l)
      ((lie_ideal_kernel_subset u1 _).trans (by rw [w_of_EE_identity, equiv_gamma_in_lie_algebra]; exact h_mu_property)) (lie_ideal_kernel_subset (am'.point_stabilizer_le_submodule a.l) _))
  have noetherian_implies_factorization_opaque : theta_series_lie_algebra.compatible_tau_lie (h_poly_map ⊓ h_weight_result.normalizer) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') ∧ theta_series_lie_algebra.shifted_set h_poly_map (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') ⊆ theta_series_lie_algebra.shifted_set (h_poly_map ⊓ h_weight_result.normalizer) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
    have ap := (p2 _ x1.1).1.weight_meets_normalizer a.l x1
    obtain ⟨e1, e2, -⟩ := (galois_gl_finite_fiber h_poly_map _ one_le_y_x).2.2.2.1 _ (ap.top_divides_y0 a.l)
    rw [← inf_assoc, inf_eq_left.2 (show h_poly_map ≤ 𝔭 from fun A h => (p1 A).2 (one_le_y_x.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono matrix_left_inverse).trans (((approx_trace_zero a.G a.l i (subalgebra_action_compatibility a.G a.l i theta_series_sub w.1)).2.2 T' w.1).2.2.1.le.trans (lie_ideal_kernel_subset (sup_le (ap.point_stabilizer_le_submodule a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (n0_times_c0_cubed_bound _ u1 h))) ((n0_times_c0_cubed_bound _ u1).trans h_weight_result.le_normalizer)
  have subgroup_finiteness_property_base := (((galois_gl_finite_fiber h_weight_result _ x1).2.2.2.1 _ noetherian_implies_factorization_opaque.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := exists_equivariant_conjugate a.G γ⁻¹ (h_weight_result ⊔ h_poly_map ⊓ h_weight_result.normalizer)
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := approx_trace_zero a.G a.l i' c1
  obtain ⟨opaque_implication_3, -, implies_four_properties, -⟩ := sum_bounded_by_next_growth _ x1.1
  rw [action_inv_right a.G a.l i w.1] at opaque_implication_3 implies_four_properties
  have up : ∀ 𝔩, matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔩 T' ⊆ theta_series_lie_algebra.shifted_set (h_weight_result ⊔ h_poly_map ⊓ h_weight_result.normalizer) (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T') → theta_series_lie_algebra.shifted_set 𝔩 T' ⊆ theta_series_lie_algebra.shifted_set 𝔪 T' :=
    fun 𝔩 h Z z => implies_four_properties.le ⟨_, h ⟨Z, z, rfl⟩, action_inv_right a.G a.l i z.1⟩
  have s1 := up 𝔫 (c0_prime_bound.ge.trans (lie_ideal_kernel_subset le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (noetherian_implies_factorization_opaque.2.trans (lie_ideal_kernel_subset le_sup_right _)))
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := (galois_gl_finite_fiber 𝔪 T' (opaque_implication_3 subgroup_finiteness_property_base)).2.1 T (s1 (w_of_EE_identity.ge (y_in _ n.1)))
  refine ⟨𝔪, q_bracket_bound, t2 _ ((n0_times_c0_cubed_bound _ u).trans le_sup_left), ?_, not_le.1 fun le => unit_shift_lemma ?_, counting_function_monotone_in_k (t1 _ (hz _)) (b ⟨(h_weight_result, h_poly_map), ⟨m1, double_poly_map⟩, rfl⟩)⟩
  · obtain ⟨h_move_result, c2⟩ := exists_equivariant_conjugate a.G γ (combined_lie_algebra 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (approx_trace_zero a.G a.l i c2).2.2 T' w.1
    have := centralizer_join_subset a x1 noetherian_implies_factorization_opaque.1 inf_le_right (r1 (am'.top_divides_y0 a.l)) (by rw [c0_prime_bound, ← r2, w_of_EE_identity, equiv_gamma_in_lie_algebra]; exact Set.image_mono h_mu_property)
      ((lie_ideal_kernel_subset inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [pm_identity, ← equiv_gamma_in_lie_algebra, ← implies_four_properties]
    rintro _ ⟨Z, integer_matrix_one, rfl⟩
    obtain ⟨Z', total_scale, rfl⟩ := r2.ge (this integer_matrix_one)
    rwa [action_inv_right a.G a.l i total_scale.1]
  · have e1 := weight_meet_inequality a.l n' (opaque_implication_3 subgroup_finiteness_property_base) s1
    have e2 := ((galois_gl_finite_fiber 𝔪 T' (opaque_implication_3 subgroup_finiteness_property_base)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.rank_exchange g r _ _ _ 𝔲 theta_series_sub T T' s u val_in_ring_of_int w ex_witness_2).2.2]
    exact Set.subset_inter ((s2.trans e2).trans w_of_EE_identity.le) (matrix_left_inverse.trans (lie_ideal_kernel_subset (sup_le (ex_witness_2.point_stabilizer_le_submodule a.l) (s.le.2.2.2.trans inf_le_left)) _))
end
end automorphic_transfer_framework
