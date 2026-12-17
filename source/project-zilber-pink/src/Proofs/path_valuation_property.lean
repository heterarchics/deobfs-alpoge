import Proofs.cardinality_bounds_cover
import Proofs.quadratic_form_bounds_4
import Proofs.valuation_rank_monotone
import Proofs.bounded_point_height

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure
open approximation_growth_bounds (E Le)
open good_triples_height.S (ad filter_mul_step proj_omega_action nat_poly_bound_growth_bound_predicates)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

theorem theta_ratio_finset {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : approximation_growth_bounds.growth_param_conditions Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .le_of_le_R
  have n1 : Le 0 Q 1 := .rational_num_bound
  have shift_two : Le 0 Q 2 := .rational_num_bound
  have square_cubic_bound : Le 0 Q 4 := .rational_num_bound
  have cast_to_complex : Le 2 Q x := (ad (filter_mul_step (A hr) (A hr)) n1).Le_antitone hx
  have cg : Le 9 Q z := ((filter_mul_step (filter_mul_step (A hi).le_factorial (proj_omega_action (filter_mul_step square_cubic_bound (A hM)) (filter_mul_step cast_to_complex (A hi)))) (proj_omega_action (proj_omega_action (A hM) (A h1)) (A h1))).Le_antitone hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (filter_mul_step (ad shift_two (A he)) (filter_mul_step (filter_mul_step c2 c2) (filter_mul_step c2 c2))) (filter_mul_step (ad (filter_mul_step shift_two (A hc)) shift_two) (filter_mul_step (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((nat_poly_bound_growth_bound_predicates _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (approximation_growth_bounds.le_one_of_le_enum hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((filter_mul_step (ad ((filter_mul_step (A le_rfl) (A le_rfl)).Le_antitone hw) n1)
    (filter_mul_step (A hK) (filter_mul_step (proj_omega_action (A hi) cast_to_complex) cg))).mono (by norm_num)))⟩
  ring

theorem commutator_idempotent_decomposition (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (fx : approximation_growth_bounds.symplectic_structure) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (gl_int_to_matrix_R : good_triples_height.main_prop_statement_good_triples_height) (ms : theta_series_lie_algebra.lie_algebra_dual_basis_bound)
    (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) : combined_path_valuation_and_finite_dim_prop := by
  intro F S one_point_to_k cn g M lv ⟨r, 𝔲, D, B⟩ f R amf_construction
  have to_onnf_abbrev := one_point_to_k.to_onnf_abbrev.1
  have choice_H_plus_one_le_2_b : good_triples_height.OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have lt := F_strictly_exceeds_identity to_onnf_abbrev R
  have ft' := monotone_in_matrix_rank_bound amf_construction lt.le
  replace cn : eigenvalue_bound_set (slice_by_index (theta_series_lie_algebra.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M choice_H_plus_one_le_2_b _ f _ ft'
  obtain ⟨⟨amf_construction, f1, f2, -⟩, s1, -, cancellation_mod_three, -⟩ := amf_construction
  dsimp only at amf_construction f1 f2 s1 cancellation_mod_three
  have hg := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).good
  obtain ⟨m1, double_poly_map⟩ := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).pure.1.1.le
  have hR : approximation_growth_bounds.growth_param_conditions R := s1.1
  have pair_relation_def : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans amf_construction.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans amf_construction.2
  have h3 : 3 ∣ M := lv.relation_energy_divides_M three_pos (approximation_growth_bounds.le_R_implies_le_E _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := good_triples_height.S.opaque_implication_exponential_bound_arithmetic fin_n_vector ms g M choice_H_plus_one_le_2_b r R amf_construction
  obtain ⟨G, g2, hG⟩ := bounded_coset_covering (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, theta_series_lie_algebra.fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, point_satisfies_conditions (F R) (map_submodule_by_linear γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := theta_series_lie_algebra.pade_approximation_main.existence_delta_property a.G.f.gram_det_bounds a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 fin_n_vector m.1
    let ⟨δ, u', v'⟩ := (one_point_to_k.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev (by norm_num) R
  have q_bracket_bound : F R ≤ F^[3] R := iterate_F_monotone_diophantine_approximation_bounds_8 (m := 1) to_onnf_abbrev (by norm_num) R
  have pm_identity : F (F R) ≤ F^[3] R := iterate_F_monotone_diophantine_approximation_bounds_8 (m := 2) to_onnf_abbrev (by norm_num) R
  have ev_negation_identity : F (E 9 (F R)) ≤ F^[3] R := iterate_F_succ_bound to_onnf_abbrev (iterate_bound_step_diophantine_approximation_bounds_8 (m := 1) to_onnf_abbrev (hR.mono lt.le) le_rfl)
  have four_arg_typed_product : ∀ k ≤ 999, E k R ≤ F R := fun k l => iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) to_onnf_abbrev hR le_rfl l
  have up : E 1 (F^[3] R) ≤ fast_growing_bounds_algebraic.iterate_99 F R := (iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (hR.mono q0) le_rfl).trans (iterate_F_monotone_diophantine_approximation_bounds_8 (n := 99) to_onnf_abbrev (by norm_num) R)
  have submodule_bound := (one_point_to_k.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans amf_construction.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, sum_bounded_by_next_growth⟩ := theta_series_lie_algebra.pade_approximation_main.diophantine_approximation_from_size_bounds a.G a.l D hR g1 r1
    have c := ((four_arg_typed_product 9 (by norm_num)).trans q_bracket_bound).trans ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 _).trans up)
    have y0_in_domain_X : B.D.y₀ ∈ B.D.X := N.analytic_path_existence.y0_in_domain_X
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, automorphic_transfer_framework.L.maps_into_E_X ⟨t1.1, y0_in_domain_X⟩, fun _ _ _ _ => trivial, L.mem_real_span_top⟩, ⟨theta_series_lie_algebra.counting_function_monotone_in_k t2 c, 1,
      le_trans (by omega) ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := sum_bounded_by_next_growth.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, automorphic_transfer_framework.L.maps_into_E_X ⟨v.1, m.2⟩, L.mem_real_span_top⟩, Prod.ext w (action_one_is_identity_automorphic_transfer_framework _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) w.1.1, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x₀.lv v (automorphic_transfer_framework.L.membership_X_r_iff w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, h_up_result⟩ := few_optimal_unfold (b := F R) x₀ ms (fun y q => master_result_conclusion a fin_n_vector bounded_complex_number_property_holds_root_norm_and_integrality g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (one_point_to_k.red _ _ (monotone_in_rank_bound cancellation_mod_three (lt.le.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => theta_ratio_finset (i := Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)) (x := Fintype.card (theta_series_lie_algebra.optional_ordered_pair r)) (hR.mono q0)
    (amf_construction.2.trans q0) (s1.2.1.1.trans q0) (cancellation_mod_three.2.1.1.trans q0) ((m1.trans amf_construction.1).trans q0)
    (le_trans (by simpa [two_mul] using double_poly_map.trans amf_construction.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (four_arg_typed_product 29 (by norm_num))).trans q_bracket_bound) ev_negation_identity pm_identity (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(ncard_bound_by_box a x₀ hg hb trace_nonneg_from_posdef l1 red hG h_up_result).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have e2_matrix_product := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, two_pow_le_ack_three⟩, -⟩, pow_four_le_two_pow⟩ := good_triples_height.S.multivariate_polynomial_vanishing_bound_exponential_bound_arithmetic fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (main_cardinality_bound_definable_cardinality_bounds a x₀ hg hb trace_nonneg_from_posdef l1 red hG h_up_result m_divisible_by_three cn D (fun i => (f2 i).trans_lt lt) (by omega) e2_matrix_product.1 h2) c
  rw [Fintype.card_fun (α := theta_series_lie_algebra.optional_ordered_pair r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((approximation_growth_bounds.transcendence_degree.dim_bound_for_special_set fx f.model e2_matrix_product).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (submodule_bound.trans q_bracket_bound)))).2.trans up), two_pow_le_ack_three⟩, fun _ => trivial⟩, pow_four_le_two_pow⟩
end diophantine_approximation_bounds_7.cyclic_vector_property_cartan_subalgebra_spectral
