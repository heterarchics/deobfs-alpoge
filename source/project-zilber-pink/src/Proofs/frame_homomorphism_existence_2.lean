import Proofs.bilinear_form_morphism
import Proofs.galois_independence
import Proofs.cocycle_proportionality_valuation
import Proofs.bounded_point_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem theta_series_lie_algebra.pade_approximation_main.lie_algebra_membership_bound (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) {g r R : ℕ} (hB : approximation_growth_bounds.growth_param_conditions R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : matrix_quadratic_form_bounds.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ theta_series_lie_algebra.is_block_upper_triangular A)
    {N : ℕ} (n : approximation_growth_bounds.E 9 R ≤ N) : theta_series_lie_algebra.spectral_gap_data 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := existence_of_bound_function_for_submodule l.seminorm_axioms_2 _ (fintype_card_bound_from_params hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact lie_submodule_nilpotent_transfer (bound_matrix_monotone this (le_trans (approximation_growth_bounds.up (approximation_growth_bounds.approximate_function hB (pf.val approximation_growth_bounds.Le.rational_num_bound).mono)) n))
namespace diophantine_approximation_bounds_7.frame_homomorphism_existence
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.function_class_existence automorphic_transfer_framework.augmented_filter_structure Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open fast_growing_bounds_algebraic (growth_param_conditions fast_growing_structure complex_invariance bounded_integral_element_bounded_integrality iterate_99)
variable {F : ℕ → ℕ} {S : zeta_measure_structure}
theorem divisibility_monotone_in_bound_frame_homomorphism_existence {D : data_bundle_almost_complex_lattice_automorphic} {R R' : ℕ} (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone (h.2.2 j) l⟩
theorem theta_proportional_under_action (x : full_theorem_hypotheses) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {M : ℕ} (m0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.tag_of M) :
    valid_params_probabilistic_independence_bounds (C.θ M y) (C.θ M (multiplicative_action_instance γ y)) :=
  ((C.base M m0 ad_J_is_idempotent_cubed).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem iterate_42_convergence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (h_mu_property : theta_series_lie_algebra.existence_of_cover 8) (fa : ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ i : separating_model_data g M, Nonempty (pair_nb_condition S i)) (to_onnf_abbrev : fast_growing_structure F)
    (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S) (pd : pairing_property F) (ht : condition_8_existence_of_approximant F S) : good_matrix_product_closure F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨amf_construction, h_remaining_16, eta_to_fourth, norm_estimate_quadratic_remainder, h_vanishing_height⟩
  obtain ⟨b, hg, hr, hM⟩ := good_triples_height.size_bound_condition_good_triples_height.tower_one_lower_bound lv amf_construction.1
  have m0 := lv.1
  have ad_J_is_idempotent_cubed := compatible_structure_from_base lv
  have l1 := (F_strictly_exceeds_identity to_onnf_abbrev R).le
  have choice_q_H_pi_bound := (F_strictly_exceeds_identity to_onnf_abbrev (F R)).le
  obtain ⟨_, _, go⟩ := h_mu_property g M lv
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M _ _ go
  obtain ⟨E', e', h', h_finset_prod⟩ := pd _ _ R eta_to_fourth norm_estimate_quadratic_remainder
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := sup_of_scaled_elements B.prod_card_bound h'
  obtain ⟨α, a1, a2, a3⟩ := exists_morphism_preserving_pairing B.prod_card_bound
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.complexification_tensor_lift g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.orbit_decomposition_axioms_2 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').shifted_value (p.1, B.shifted_value p) ∈ real_span_lie U := fun p => (triple_product_of_t_minus_one_is_zero _ _ _).2 rfl
  have i_two_ge_one : ∀ p ∈ B.X r, (B.up h').shifted_value (p.1, B.shifted_value p) ∈ E'.X := fun p u => maps_into_E_X (B := B.up h') (p := (p.1, B.shifted_value p)) ⟨u.1, maps_into_E_X u⟩
  have W : ∀ z, z ∈ shifted_set (B := B.up h') (𝔭, U) (o.1, B.shifted_value o) ↔ ∃ p ∈ B.X r, z = (p.1, B.shifted_value p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.coprod_map_surjective (e := B.e) z
      obtain rfl : B.π (theta_series_lie_algebra.delta_i T) = c := (triple_product_of_t_minus_one_is_zero _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 unit_shift_lemma)
      exact ⟨(T, d), ⟨matrix_right_inverse.1, ((B.prod_card_bound.2.1 _ _).1 ((h'.2.1 _ _).1 matrix_left_inverse).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, i_two_ge_one p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨amf_construction.1.1.trans l1, amf_construction.1.2.trans l1⟩, amf_construction.2.1.trans l1, fun i => (amf_construction.2.2.1 i).trans l1,
    theta_series_lie_algebra.pade_approximation_main.bound_matrix_monotone amf_construction.2.2.2 l1⟩, divisibility_monotone_in_bound_frame_homomorphism_existence norm_estimate_quadratic_remainder l1, divisibility_monotone_in_bound_frame_homomorphism_existence eta_to_fourth l1, h_finset_prod, fun i j k => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone (h_vanishing_height i j k) l1⟩ (𝔭, U) (o.1, B.shifted_value o)
    ⟨(hp' _ m.1).1, i_two_ge_one o m, u1, i0 o⟩ ⟨theta_series_lie_algebra.pade_approximation_main.lie_algebra_membership_bound a.l b hg hr hp (iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), double_submodule_via_product⟩
  have unit_divisor : fast_growing_bounds_algebraic.OpSubgroupStructure M R := ⟨m0, ad_J_is_idempotent_cubed, hM⟩
  have v3 : fast_growing_bounds_algebraic.OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, fast_growing_bounds_algebraic.coordinate_integrality ℝ R (0 : vec_2 n ℝ) := fun _ _ => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by decide) b)
  have G := nm.to_onnf_abbrev _ _ α 0 M M R norm_estimate_quadratic_remainder h_remaining_16 unit_divisor unit_divisor (a2 R b) (z0 _) a1
  have G' := nm.to_onnf_abbrev _ _ 1 0 M 3 R norm_estimate_quadratic_remainder norm_estimate_quadratic_remainder unit_divisor v3 (fun i j => by rw [one_apply]; exact indicator_is_valid_rank b _) (z0 _)
    (hom_zero_case (fun x => by simp) fun y u => (identity_matrix_action_frame_homomorphism_existence y).symm ▸ u)
  have c : ∀ {D N}, bounded_integral_element_bounded_integrality D R → fast_growing_bounds_algebraic.OpSubgroupStructure N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans choice_q_H_pi_bound)
  have K := multilinear_composition_bound to_onnf_abbrev (b.trans (l1.trans choice_q_H_pi_bound)) ((good_triples_height.R.card_triple_param_bounded_by_E b hg hr hM).trans ((iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 0) b le_rfl).trans choice_q_H_pi_bound))
    ((Fintype.card_fin _).trans_le (amf_construction.2.1.trans (l1.trans choice_q_H_pi_bound))) (c h_remaining_16 unit_divisor) (c norm_estimate_quadratic_remainder v3) (c norm_estimate_quadratic_remainder unit_divisor) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((amf_construction.2.2.1 i).trans (l1.trans choice_q_H_pi_bound))) H (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer G choice_q_H_pi_bound) (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer G' choice_q_H_pi_bound)
  refine (congrArg (complex_invariance _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, double_poly_map, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (graded_alg_hom_iterated.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 ad_J_is_idempotent_cubed).1
    obtain ⟨p1, p2⟩ := pairwise_product_proportional_iff (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (maps_into_E_X n))
      (frac_ring_poly_relation_is_symmetric (relation_trans_bounded_dependence_structure (pairwise_product_proportional_proportionality_valuation_and_cocycle_theory (((graded_alg_hom_iterated.mem γ).1 g1).2 _ n.1) (theta_proportional_under_action x (S.C B.E) m0 ad_J_is_idempotent_cubed (maps_into_E_X n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (maps_into_E_X n) _ m1).1 (frac_ring_poly_relation_is_symmetric (relation_trans_bounded_dependence_structure ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (maps_into_E_X n) _ double_poly_map).1 (frac_ring_poly_relation_is_symmetric (relation_trans_bounded_dependence_structure ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, D4_vec_mul_injective⟩ := ((y.lp _ _ _ _ B.prod_card_bound).1 M δ₁ ad_J_is_idempotent_cubed).1 d1
    obtain ⟨N, hN⟩ := exists_uniform_degree 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (map_to_real_x α *ᵥ multiplicative_action_instance δ₁ (transfer_structure_congruence.probability_x B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (map_to_real_x 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.gamma_eval_pair_compat D4_vec_mul_injective, a3] at e1
    rw [identity_matrix_action_frame_homomorphism_existence] at e2
    refine ⟨p, n, ?_, relation_trans_bounded_dependence_structure (theta_proportional_under_action x _ three_pos dvd_rfl (maps_into_E_X n) (transfer_structure_congruence.set_antitone_in_M ad_J_is_idempotent_cubed d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = mk_indexed_function (theta_series_lie_algebra.monomial_two_var 𝒟.α u) w from funext e]
    exact pairwise_product_proportional_proportionality_valuation_and_cocycle_theory (weighted_degree_preservation hN (frac_ring_poly_relation_is_symmetric p1)) (relation_trans_bounded_dependence_structure (theta_proportional_under_action x _ m0 ad_J_is_idempotent_cubed n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨theta_series_lie_algebra.co M p.1, (S.C B.E).θ M (B.shifted_value p), s • (S.C B.D).θ M p.2, ⟨_, function_class_existence.element_in_closure ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, maps_into_E_X n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, maps_into_E_X n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (identity_matrix_action_frame_homomorphism_existence _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem fixed_point_transfer (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (l1 : dimension_and_lattice_properties) (h_mu_property : theta_series_lie_algebra.existence_of_cover 8) (al : diophantine_height_bound.property_dimension_bound 8)
    (fa : ∀ S, bounded_N_property S → ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ i : separating_model_data g M, Nonempty (pair_nb_condition S i)) :
    large_k_property_instances (fun F S => pairing_property F ∧ condition_8_existence_of_approximant F S) fun F S => good_matrix_product_closure F S ∧ transfer_property_matrix_determinant_diophantine_approximation F S := fun F S p h => by
  have to_onnf_abbrev := p.to_onnf_abbrev.tofast_growing_structure
  have L := iterate_42_convergence a x y h_mu_property (fa S p.modular_form_norm_estimates) to_onnf_abbrev p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (L g M lv i f R k) (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : good_triples_height.OpSubgroupStructure 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.modular_form_norm_estimates g M lv i
  obtain ⟨f, hf⟩ := existence_of_good_function_proportionality_valuation_and_cocycle_theory to_onnf_abbrev p.nm a y y.conj l1 fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.pair_action_identity h_mu_property al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := good_triples_height.size_bound_condition_good_triples_height.tower_one_lower_bound lv k.1.1
  have l := (F_strictly_exceeds_identity to_onnf_abbrev R).le
  have c : Fintype.card f.closure_transfer_across_spans.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, compatible_structure_from_base lv, hM⟩).r) ((ackermann_level_ordering (by decide) _).trans (to_onnf_abbrev.le _)))
  have u := iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, integral_element_ring_monotone (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer ?_ (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (complex_invariance _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (existential_quantifier_elimination to_onnf_abbrev (b.trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 0) (by norm_num) R)) (c.trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem main_existence_result_frame_homomorphism_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (l1 : dimension_and_lattice_properties) (h_mu_property : theta_series_lie_algebra.existence_of_cover 8) (al : diophantine_height_bound.property_dimension_bound 8)
    (fa : ∀ S, bounded_N_property S → ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ i : separating_model_data g M, Nonempty (pair_nb_condition S i)) (pd : ∀ F, fast_growing_structure F → pairing_property F) : prop_d_via_conjunction_transfer :=
  fun F S p h => fixed_point_transfer a x y l1 h_mu_property al fa F S p ⟨pd F p.to_onnf_abbrev.tofast_growing_structure, h⟩
end diophantine_approximation_bounds_7.frame_homomorphism_existence
