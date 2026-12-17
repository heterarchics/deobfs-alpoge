import Proofs.integrality_embedding_bound
import Proofs.diophantine_join_analytic_bounds
import Proofs.proportional_cancellation
import Proofs.bounded_point_height
import Proofs.matrix_cover_decomp

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure diophantine_approximation_bounds_7 diophantine_approximation_bounds_7.trivial_iteration_bounds
open fast_growing_bounds_algebraic (growth_param_conditions A complex_invariance pair_in_scaled_fiber_product)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra (combine_integrals co monomial_two_var)
open theta_series_lie_algebra.C (frac_ring_poly_relation_is_symmetric relation_trans_bounded_dependence_structure)
variable {g r M : ℕ}

theorem product_expansion_via_diagonal_action {𝔲 : theta_series_lie_algebra.Sub r} (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {c c'} (h : valid_params_probabilistic_independence_bounds c c') : valid_params_probabilistic_independence_bounds (monomial_two_var 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : monomial_two_var 𝒟.α c' = _) ▸ theta_series_lie_algebra.C.weighted_degree_preservation n h
theorem tensor_factorization_of_related_vectors {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : valid_params_probabilistic_independence_bounds a a') (p : valid_params_probabilistic_independence_bounds (top_level_sigma_equals_base a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := relation_trans_bounded_dependence_structure (pairwise_product_proportional_integrality_embedding_bounded (frac_ring_poly_relation_is_symmetric h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} {E₂ : data_bundle_almost_complex_lattice_automorphic} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem M_of (perm_cond_apply : is_product_embedding e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := sumElimReindex_surjective e u
  rwa [sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, ← product_domain_iff perm_cond_apply]
theorem coproduct_base_change_equivalence (x : full_theorem_hypotheses) (perm_cond_apply : is_product_embedding e) (ad_J_is_idempotent_cubed : 3 ∣ M) {𝔲 h_sub : theta_series_lie_algebra.Sub r} (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (h_base_changed_data : theta_series_lie_algebra.cell_lifting_data g r M h_sub) {𝒮 h_c_2}
    (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒮) (h_aux_bound_4 : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra (g + g) (r + r) M h_c_2) {π₁ π₂ : theta_series_lie_algebra.coefficient_sum_type (g + g) (r + r) M → theta_series_lie_algebra.coefficient_sum_type g r M}
    (hπ : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, ∀ T' ∈ theta_series_lie_algebra.extended_siegel_domain g r, ∀ k, co M (combine_integrals T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (trace_zero_sl2_subalgebra : ∀ k k' : theta_series_lie_algebra.coefficient_sum_type g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 hl_bound b_element} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' hl_bound) (b₂ : B₂.D.Base M Θ b_element) {𝔥 U} {G : nat_le_mul_class E₂.n} {W}
    (iterated_power_tower_bounded_height_finiteness : ∀ (z : B.P r) (z' : B'.P r), good_sequence_properties (B := B₂) (𝔥, U) (combine_integrals z.1 z'.1, probability_x e z.2 z'.2) ↔ paired_relation_structure B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ good_sequence_properties (B := B₂) (𝔥, U) z) (h_intro_96 : ∀ X, theta_series_lie_algebra.good_sequence_properties 𝔥 X → ∃ T T', X = combine_integrals T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin h_base_changed_data.n × Fin n' → ℂ)) :
    (∃ z z', paired_relation_structure B B' e₂ 𝔥 G z z' ∧ valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ z) v.1 ∧ valid_params_probabilistic_independence_bounds (slice_by_index h_base_changed_data.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ jet_universe_contains_special_set M W, valid_params_probabilistic_independence_bounds (slice_by_index (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      pair_in_scaled_fiber_product B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ pair_in_scaled_fiber_product B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ h_base_changed_data.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), paired_relation_structure B B' e₂ 𝔥 G z z' → (z.1 ∈ theta_series_lie_algebra.extended_siegel_domain g r ∧ z'.1 ∈ theta_series_lie_algebra.extended_siegel_domain g r) ∧ vec_concat e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(theta_series_lie_algebra.LT.block_matrix_bilinear.mem_set_block_diag_iff _ _).1 t.1.1, ((B₂.prod_card_bound.2.1 _ _).1 ((iterated_power_tower_bounded_height_finiteness _ _).2 t).2.1).2⟩
  have zeta_norm_bounds : ∀ {κ : Type} (c : κ → ℂ), valid_params_probabilistic_independence_bounds c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := tensor_factorization_of_related_vectors (product_expansion_via_diagonal_action 𝒟 (zeta_norm_bounds _)) q
    obtain ⟨s', h_coefficient_update, q'⟩ := tensor_factorization_of_related_vectors (product_expansion_via_diagonal_action h_base_changed_data (zeta_norm_bounds _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (vec_concat e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(combine_integrals z.1 z'.1, probability_x e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((iterated_power_tower_bounded_height_finiteness _ _).2 t), Prod.ext (theta_series_lie_algebra.gl_rep_one _).symm (bounded_lattice_approximation.gl_rep_one _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, h_coefficient_update, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨sum_problem_instance_parameters, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := h_intro_96 T o.1
  obtain ⟨u, u', rfl⟩ := sumElimReindex_surjective e u
  have poly_size_bound := (iterated_power_tower_bounded_height_finiteness (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ poly_size_bound
  replace pa := relation_trans_bounded_dependence_structure (pairwise_product_proportional_integrality_embedding_bounded (((h_aux_bound_4.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (bounded_lattice_approximation.action_preserves_parabolic (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := theta_series_lie_algebra.C.complement_level_set_sup h_aux_bound_4 o.1.1
  have shift_two := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 shift_two
  have p1 := filter_add_step (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := filter_add_step (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) shift_two
  rw [show co M (combine_integrals T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (graded_alg_hom_iterated.off _ m).2 none
  obtain ⟨i', hi'⟩ := (graded_alg_hom_iterated.off _ m').2 none
  have two_pow_le_ack_three := filter_add_step (fun k => trace_zero_sl2_subalgebra k (none, i') (.inr rfl)) hi' p1 (theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated m)
  have pow_four_le_two_pow := filter_add_step (b' := c) (a' := c') (fun k => (trace_zero_sl2_subalgebra (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated m')
  have period_domain_implies_product_expansion : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → valid_params_probabilistic_independence_bounds (θ u) (θ fun i => v (e (.inl i))) ∧
      valid_params_probabilistic_independence_bounds (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (relation_trans_bounded_dependence_structure p2 (frac_ring_poly_relation_is_symmetric ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (mem_special_subset_iff_pair perm_cond_apply x.lv ad_J_is_idempotent_cubed _).1 d
    have := (product_domain_iff perm_cond_apply _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (M_of perm_cond_apply n).1).2 ⟨ε, d1, by rw [action_pair_decompose, sumElimReindex_inl_recovers_x]⟩, (b'.sep _ this.2 _ (M_of perm_cond_apply n).2).2 ⟨ε', d2, by rw [action_pair_decompose, sumElimReindex_inr_recovers_xprime]⟩⟩
  exact ⟨_, _, poly_size_bound, (funext q).symm.subst (pairwise_product_proportional_integrality_embedding_bounded (product_expansion_via_diagonal_action 𝒟 two_pow_le_ack_three) (relation_trans_bounded_dependence_structure (period_domain_implies_product_expansion _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (pairwise_product_proportional_integrality_embedding_bounded (product_expansion_via_diagonal_action h_base_changed_data pow_four_le_two_pow) (relation_trans_bounded_dependence_structure (period_domain_implies_product_expansion _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem combined_analytic_property_from_nonempty (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (l1 : dimension_and_lattice_properties) (go : theta_series_lie_algebra.existence_of_cover 8) (mu : good_triples_height.bounded_degree_polynomial_existence_good_triples_height) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2)
    (fa : ∀ S, bounded_N_property S → ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ i : separating_model_data g M, Nonempty (pair_nb_condition S i)) : combined_analytic_property := by
  rintro F S one_point_to_k ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨amf_construction, property_B_monotone_in_R⟩ h_sub h_base_changed_data B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ h_coord_eval ⟨N, coordinate_cell, bounded_of_succ⟩ h_intro_96
  dsimp only at *
  have to_onnf_abbrev := one_point_to_k.to_onnf_abbrev.tofast_growing_structure
  obtain ⟨f_preserves_bound, seq_E6_toM, rR, transfer_relation_at_N⟩ := good_triples_height.size_bound_condition_good_triples_height.tower_one_lower_bound lv amf_construction.1
  replace f_preserves_bound : growth_param_conditions R := f_preserves_bound
  have ad_J_is_idempotent_cubed : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, z_prime, t₀⟩ := (em (∃ z z' : _ × _, paired_relation_structure (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have galois_root_adjoin : R + R ≤ F R := (fast_growing_bounds_algebraic.K.ackermann_bound_index_leq_A1 f_preserves_bound _).trans ((diophantine_approximation_bounds_7.ackermann_level_ordering (by omega) R).trans (to_onnf_abbrev.le R))
  have a2 := F_strictly_exceeds_identity to_onnf_abbrev (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (Nat.zero_le 5) _
  have h_amf_construction := amf_construction.1.2
  obtain ⟨D₂, e, perm_cond_apply, sd⟩ := pd B.D B'.D R property_B_monotone_in_R.1 sa'.1
  obtain ⟨B₂, rfl, block_extract_lower_right⟩ := one_point_to_k.from_y (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, entrywise_differentiability_quadratic_form_factorization, iterated_power_tower_bounded_height_finiteness⟩ := existence_compatible_subspace_integrality_embedding_bounded (r := r) a x submatrix_2 to_onnf_abbrev one_point_to_k.red perm_cond_apply p₂ (integrality_monotone property_B_monotone_in_R (by omega)) (integrality_monotone sa' (by omega)) block_extract_lower_right (monotone_in_rank_bound s₂ (by omega)) G
  replace entrywise_differentiability_quadratic_form_factorization := entrywise_differentiability_quadratic_form_factorization N (by omega) _ (L.strong_implies_weak_condition t₀.2) bounded_of_succ
  replace iterated_power_tower_bounded_height_finiteness := iterated_power_tower_bounded_height_finiteness 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ fast_growing_bounds_algebraic.iterate_99 F R := ((diophantine_approximation_bounds_7.ackermann_level_ordering (by omega) _).trans (to_onnf_abbrev.le _)).trans
    ((iterate_F_succ_bound to_onnf_abbrev (iterate_F_succ_bound to_onnf_abbrev (m := 7) le_rfl)).trans (iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (by omega) R))
  generalize F^[5] _ = Y at a7 entrywise_differentiability_quadratic_form_factorization fin
  have coefficient_inl := F_strictly_exceeds_identity to_onnf_abbrev Y
  have y : growth_param_conditions Y := le_trans f_preserves_bound (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, h_c_2, hg₂⟩ := (go (g + g)).doubling M lv
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c 𝒮 hg
  have h_aux_bound_4 := a.b.ps_val_galois _ (r + r) M c₂ h_c_2 hg₂
  obtain ⟨π₁, π₂, hπ, trace_zero_sl2_subalgebra⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨h_cover_exists, d1, d2⟩ := mu _ M c₂ h_c_2 hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have eventually_property_c_at_top := (iterate_bound_step_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S one_point_to_k.modular_form_norm_estimates _ M lv.doubling ⟨r + r, ⊥, h_cover_exists, B₂⟩
  have H := ht _ M lv.doubling _ f₂ Y ⟨⟨⟨amf_construction.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans eventually_property_c_at_top, fun i => (d2 i).trans eventually_property_c_at_top, bot_le⟩,
    integrality_monotone block_extract_lower_right a7⟩ (𝔥, U) _ ((iterated_power_tower_bounded_height_finiteness _ _).2 t₀) ⟨theta_series_lie_algebra.counting_function_monotone_in_k h_coord_eval (by omega), entrywise_differentiability_quadratic_form_factorization⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((iterated_power_tower_bounded_height_finiteness _ _).2 t₀)).2
  have iterated_schwartz_lemma_alg_closed : fast_growing_bounds_algebraic.OpSubgroupStructure M Y := ⟨lv.1, ad_J_is_idempotent_cubed, by omega⟩
  have h_remaining_16 := monotone_in_rank_bound property_B_monotone_in_R.1 (show R ≤ Y by omega)
  have h_a_prime_component := monotone_in_rank_bound sa'.1 (show R ≤ Y by omega)
  have norm_estimate_quadratic_remainder := monotone_in_rank_bound block_extract_lower_right.1 a7
  obtain ⟨α, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := existence_of_commuting_projection (fun i => e (.inl i)) y (fun u h => (M_of perm_cond_apply h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := sumElimReindex_surjective e u
    obtain ⟨_, _, rfl⟩ := sumElimReindex_surjective e v
    rw [product_adjoint_mul_compat perm_cond_apply, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x]
  obtain ⟨α', k1', action_intertwines_real, h3_left⟩ := existence_of_commuting_projection (fun i => e (.inr i)) y (fun u h => (M_of perm_cond_apply h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := sumElimReindex_surjective e u
    obtain ⟨_, _, rfl⟩ := sumElimReindex_surjective e v
    rw [product_adjoint_mul_compat perm_cond_apply, sumElimReindex_inr_recovers_xprime, sumElimReindex_inr_recovers_xprime, sumElimReindex_inr_recovers_xprime]
  have h_main_conjunction := one_point_to_k.nm.to_onnf_abbrev _ _ α 0 M M Y norm_estimate_quadratic_remainder h_remaining_16 iterated_schwartz_lemma_alg_closed iterated_schwartz_lemma_alg_closed matrix_right_inverse (fun _ => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by decide) y)) matrix_left_inverse
  have G2 := one_point_to_k.nm.to_onnf_abbrev _ _ α' 0 M M Y norm_estimate_quadratic_remainder h_a_prime_component iterated_schwartz_lemma_alg_closed iterated_schwartz_lemma_alg_closed k1' (fun _ => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (le_trans (by decide) y)) action_intertwines_real
  simp only [unit_shift_lemma, h3_left] at h_main_conjunction G2
  have u1 := (diophantine_approximation_bounds_7.ackermann_level_ordering (m := 1) (by omega) Y).trans (to_onnf_abbrev.le Y)
  have := fiber_product_decomposition_tower_additivity_and_fiber_product_bounds (le_trans y coefficient_inl.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => h_base_changed_data.α i k) ⟨(scalar_coefficient_map y (by omega) (by omega) iterated_schwartz_lemma_alg_closed.2.2).trans u1,
    (scalar_coefficient_map y (by omega) (by omega) iterated_schwartz_lemma_alg_closed.2.2).trans u1, amf_construction.2.1.trans (by omega), ft'.2.1.trans (by omega), (one_point_to_k.nm.nm _ M Y h_remaining_16 iterated_schwartz_lemma_alg_closed).r,
    (one_point_to_k.nm.nm _ M Y h_a_prime_component iterated_schwartz_lemma_alg_closed).r, (one_point_to_k.nm.nm _ M Y norm_estimate_quadratic_remainder iterated_schwartz_lemma_alg_closed).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((amf_construction.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H h_main_conjunction G2
  exact predicate_transfer_tower_additivity_and_fiber_product_bounds this fin (coproduct_base_change_equivalence x perm_cond_apply ad_J_is_idempotent_cubed 𝒟 h_base_changed_data graded_alg_hom_iterated h_aux_bound_4 hπ trace_zero_sl2_subalgebra ((S.C _).base M lv.1 ad_J_is_idempotent_cubed).1 ((S.C _).base M lv.1 ad_J_is_idempotent_cubed).1
    ((S.C _).base M lv.1 ad_J_is_idempotent_cubed).1 iterated_power_tower_bounded_height_finiteness w h_intro_96)

end automorphic_transfer_framework.T
