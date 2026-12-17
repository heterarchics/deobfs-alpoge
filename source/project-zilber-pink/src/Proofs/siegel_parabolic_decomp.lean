import Proofs.ackermann_growth_bounds_3
import Proofs.congruence_subgroup_bound_3
import Proofs.orbit_invariance_density

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial good_triples_height good_triples_height.siegel_parabolic_covering
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le E_add_cancel E_monotone E_mono_left E_geq_R_monotone_lower_bound le_R_implies_le_E le_one_of_le_enum)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def base_three_property_automorphism_valuation_transfer (o : optional_ordered_pair (n + 1)) : optional_ordered_pair (n + 1) := if fin_enum_to_poly_ring o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def successor_index_selector (o : optional_ordered_pair (n + 1)) (j : Fin n) : optional_ordered_pair (n + 1) := if fin_enum_to_poly_ring o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem zeroth_selector_preserves_zeroth (o : optional_ordered_pair (n + 1)) : fin_enum_to_poly_ring (base_three_property_automorphism_valuation_transfer o) 0 = fin_enum_to_poly_ring o 0 ∧ ∀ j : Fin n, fin_enum_to_poly_ring (base_three_property_automorphism_valuation_transfer o) j.succ = 0 := by
  unfold base_three_property_automorphism_valuation_transfer
  split_ifs with h
  · exact ⟨by rw [h]; simp [fin_enum_to_poly_ring], fun j => by simp [fin_enum_to_poly_ring]⟩
  · exact ⟨((binary_valued_entries o 0).resolve_right h).symm, fun _ => rfl⟩
theorem co_evaluation_at_zeroth_selector (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + (n + 1))} (h : T ∈ extended_siegel_domain g (n + 1)) (o : optional_ordered_pair (n + 1)) (c : separating_model_data g M) :
    co M T (base_three_property_automorphism_valuation_transfer o, c) = box_sum_over_finite_set M (delta_i T) (fun i => abs_ev T i 0 * fin_enum_to_poly_ring o 0) c * exp_decay_factor (siegel_parabolic_covering.filter_mul_step o 0 0 * at_5 T 0 0) := by
  rw [co_gaussian_formula bound_iterated h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (zeroth_selector_preserves_zeroth o).1, (zeroth_selector_preserves_zeroth o).2]
  · simp [weighted_trace, siegel_parabolic_covering.filter_mul_step, trace, mul_apply, Fin.sum_univ_succ, (zeroth_selector_preserves_zeroth o).1, (zeroth_selector_preserves_zeroth o).2]
theorem co_evaluation_with_shifted_vector (H : derivation_basis_structure) (bound_iterated : germ_valuation_axioms) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : optional_ordered_pair (n + 1)) (c : separating_model_data g M) : co M (scaled_y0 τ (matrix_map_subtype n v) (theta_log_map y + t • single 0 0 1)) (o, c) =
      box_sum_over_finite_set M τ (fun i => v i * fin_enum_to_poly_ring o 0) c * exp_decay_factor (siegel_parabolic_covering.filter_mul_step o 0 0 * t) * ∏ j, if fin_enum_to_poly_ring o j.succ = 1 then y j else 1 := by
  rw [co_gaussian_formula bound_iterated (H.lift_zero_mem hτ _ (shifted_single_is_symm y t)), H.proj_left_inverse hτ _ (shifted_single_is_symm y t), H.representative_v_projection hτ _ (shifted_single_is_symm y t),
    H.representative_s_projection hτ _ (shifted_single_is_symm y t), shifted_formula (α := fun j => if fin_enum_to_poly_ring o j.succ = 1 then 1 else 0) (fun j => by
      rcases binary_valued_entries o j.succ with h | h <;> simp [siegel_parabolic_covering.filter_mul_step, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, matrix_map_subtype, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem decomposition_siegel_parabolic_covering (p : parameter_triple g n) (t : ℂ) : block_matrix_embedding_good_triples_height p t = reindexed_product_function p + e_is g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : triplet_structure (n + 1)) = theta_log_map p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [theta_log_map, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [block_matrix_embedding_good_triples_height, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [reindexed_product_function, e_is, corner_pair, matrix_map_subtype]
theorem plus_equals_shifted_eval (H : derivation_basis_structure) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    reindexed_product_function (τ, affine_transform τ v, y) + e_is g n t = scaled_y0 τ (matrix_map_subtype n v) (theta_log_map y + (bounded_mem τ v + t) • single 0 0 1) := by
  rw [theta_shift_identity_siegel_parabolic_covering, e_is, ← H.additive_in_weights hτ _ (shifted_single_is_symm y _), add_assoc, ← add_smul]
theorem unit_has_degree_zero {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    basis_product x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [monomial_additive_exponent, monomial_sum_finsupp_to_prod]; simp [basis_product]
def degree_n_plus_one_eval_agreement (g n M : ℕ) (β β' : coefficient_sum_type g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ convex_set_univ g n, ∀ t, basis_product (co M (reindexed_product_function p + e_is g n t)) β = basis_product (co M (reindexed_product_function p + e_is g n t)) β'
theorem co_decomposition_existence (H : derivation_basis_structure) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + (n + 1))} (h : T ∈ extended_siegel_domain g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', degree_n_plus_one_eval_agreement g n M β β' → basis_product (co M T) β = basis_product (co M T) β') :
    ∃ p ∈ convex_set_univ g n, ∃ t, co M T = co M (reindexed_product_function p + e_is g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (base_three_property_automorphism_valuation_transfer o, c) * ∏ j : Fin n, if fin_enum_to_poly_ring o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (base_three_property_automorphism_valuation_transfer o, c) 1 + ∑ j, Finsupp.single (successor_index_selector o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := element_triple_decomposition decomposition_preserved_under_polynomial_op hp
          rw [unit_has_degree_zero, unit_has_degree_zero, plus_equals_shifted_eval H hτ, co_evaluation_with_shifted_vector H bound_iterated hτ v hy _ o, co_evaluation_with_shifted_vector H bound_iterated hτ v hy _ (base_three_property_automorphism_valuation_transfer o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [siegel_parabolic_covering.filter_mul_step, of_apply, (zeroth_selector_preserves_zeroth o).1, (zeroth_selector_preserves_zeroth o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold successor_index_selector
          split_ifs
          · rw [co_ratio_equals_yj H bound_iterated hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [unit_has_degree_zero, unit_has_degree_zero] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold successor_index_selector
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [fin_enum_to_poly_ring]), mul_zero])
  refine ⟨(delta_i T, affine_transform (delta_i T) fun i => abs_ev T i 0, _), ⟨h.2, hy⟩, at_5 T 0 0 - bounded_mem (delta_i T) fun i => abs_ev T i 0,
    funext fun x => ?_⟩
  rw [plus_equals_shifted_eval H (τ := delta_i T) h.2, add_sub_cancel, co_evaluation_with_shifted_vector H bound_iterated (τ := delta_i T) h.2 _ hy _ x.1 x.2, ← co_evaluation_at_zeroth_selector bound_iterated h, ← key]

def symmetric_nonempty_conjecture : Prop := ∀ g M, OpSubgroupStructure 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (cell_lifting_data g r M 𝔲)
theorem sufficient_hypotheses_imply_main_result (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (main_bounded_result : main_conjecture_unfolded) (go : main_prop_statement_good_triples_height) (sp : sl2_decomposition_existence) (mu' : symmetric_nonempty_conjecture) (z : instantiated_finiteness_property) :
    main_theorem_lie_variety := by
  intro g n M hM hd Γ hN V base_exp_two_b_pow_b
  have H : derivation_basis_structure := ⟨G.f.gram_det_bounds, G.f.diff_order_2, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2⟩
  have decomposition_preserved_under_polynomial_op := automorphic_form_characterization_under_h2 G.f.gram_det_bounds
  have us := main_result_conclusion_3 G.f l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 l.complex_conjugation_axioms_2 l.orbit_stabilizer_axioms_2 l.h_symplectic_axioms l.stabilizer_axioms_2 l.chart_existence l.analytic_range_containment_2 b.hB1 b.ps_val_galois
  have lv := congruence_subset hM hd
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  have h_mu_property := (go g M choice_H_plus_one_le_2_b).good
  have graded_alg_hom_iterated := b.ps_val_galois g (n + 1) M _ _ h_mu_property
  obtain ⟨⟨hl_bound, md'⟩, -⟩ := b.exists_reduction_family_2 g (n + 1) M _ _ h_mu_property
  obtain ⟨D₀, e, d1, d2⟩ := diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated md'
  obtain ⟨D⟩ := mu' g M choice_H_plus_one_le_2_b (n + 1) (sub_zero_one n) elements_symmetric
  have s1 := sp g M choice_H_plus_one_le_2_b _ _ D
  obtain ⟨P, hP⟩ := (l.symplectic_embedding_axioms_2 g (n + 1)).2.1
  obtain ⟨e_map_i_idempotent, -⟩ := opaque_diophantine_approximation_result G.f l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 l.complex_conjugation_axioms_2 l.orbit_stabilizer_axioms_2 l.h_symplectic_axioms l.rational_pullback_bounds k.transfer_theta b.hB1 b.ps_val_galois b.exists_reduction_family_2 b.transc_rank_props main_bounded_result h_mu_property hM
    dvd_rfl D₀ (sp g M choice_H_plus_one_le_2_b _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := dim_and_rank_invariant_under_eq e_map_i_idempotent D₀.is_toric_image_set
  have group_span_via_action := (dimension_invariance_under_equal_closure e_map_i_idempotent D₀.is_toric_image_set).2.1 (G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D₀.model (sp g M choice_H_plus_one_le_2_b _ _ D₀)).1
  obtain ⟨c1, col_dot_symm⟩ := congruence_subgroup_spec_bound H decomposition_preserved_under_polynomial_op l.orbit_stabilizer_axioms_2 G.f l.h_symplectic_axioms k.transfer_theta b.hB1 b.ps_val_galois b.transc_rank_props main_bounded_result us
    (opaque_main_result_zero_set H G.f.power_existence_subgroups G.f.quad_norm_bound l.orbit_stabilizer_axioms_2 b.hB1 b.ps_val_galois decomposition_preserved_under_polynomial_op) h_mu_property hM dvd_rfl D s1 hN V base_exp_two_b_pow_b
  obtain ⟨-, 𝔶, weight_decomposition_data, v1, v2, v3, -⟩ := us g n M _ _ h_mu_property D
  have sY : D.is_toric_image_set (up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (convex_set_univ g n)) := ⟨𝔶, weight_decomposition_data, v1, v2, v3⟩
  have submatrix_2 := fun p (h : p ∈ convex_set_univ g n) => (projection_reconstruction_property H decomposition_preserved_under_polynomial_op h).1
  have c2 := separation_pushforward_via_up (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization W → ∀ p ∈ convex_set_univ g n, ∀ t, reindexed_product_function p + e_is g n t ∈ W ↔ reindexed_product_function p ∈ W :=
    fun W c p hp t => F_equivalence_transfer c (submatrix_2 p hp) (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t)
      ((theta_equivalence_via_translation H l.orbit_stabilizer_axioms_2 D (submatrix_2 p hp) (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t)).2 ⟨1, one_mem _, t, (gl_rep_one _).symm⟩)
  simp only [height_bounded_polynomial_parametrization, bounded_fibration_lie_section, low_degree_vanishing_condition_good_triples_height, lie_subalgebra_section_condition, decomposition_siegel_parabolic_covering]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← mem_up_iff submatrix_2 c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, q_bracket_bound, -, rfl⟩, pm_identity, ev_negation_identity⟩ := separation_elimination ((separation_iff_pointwise b h_mu_property).1 c2).1 (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t) x
    exact ev_negation_identity (h Q ⟨⟨j, q_bracket_bound⟩, pm_identity⟩)
  rintro δ Dg rational_bounded_by h0 ⟨K, _, 𝒢, matrix_right_inverse, matrix_left_inverse, eval_at_point_derivation_wronskian_galois_invariance⟩
  have am : ∀ (x : coefficient_sum_type g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ basis_product x β = basis_product x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, basis_product]
  have unit_shift_lemma : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', degree_n_plus_one_eval_agreement g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ rational_bounded_by * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(matrix_left_inverse Q h).1.imp fun j y => ⟨by omega, y.2⟩, (matrix_left_inverse Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, shift_two, -⟩, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := main_bounded_degree_covering z lv D₀ e d1 d2 h0 matrix_right_inverse unit_shift_lemma (Z := up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function V) (by
    rw [up_computation_formula H decomposition_preserved_under_polynomial_op l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated D (v_subset_x base_exp_two_b_pow_b)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := shift_preserves_siegel_parabolic_covering H (submatrix_2 p (v_subset_x base_exp_two_b_pow_b hp)) t
      refine ⟨H.action_preserves_parabolic ((graded_alg_hom_iterated.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (unit_shift_lemma Q h).1
      refine homogeneous_eval_invariant_under_equivalence y (((graded_alg_hom_iterated.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(eval_at_point_derivation_wronskian_galois_invariance p (v_subset_x base_exp_two_b_pow_b hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (v_subset_x base_exp_two_b_pow_b hp) t)]
    · obtain ⟨p, hp, t, x⟩ := co_decomposition_existence H decomposition_preserved_under_polynomial_op b.hB1 h.1 (graded_alg_hom_iterated.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := graded_alg_hom_iterated.sep _ (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) t) T h.1 (x ▸ frac_ring_poly_reflexive _)
      exact ⟨γ, a, _, ⟨p, (eval_at_point_derivation_wronskian_galois_invariance p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at w_of_EE_identity w_of_WEx_identity W_cubed_zero
  have of := fun W => spectrum_equality G l k b h_mu_property s1 group_span_via_action c2 (W := W)
  have sub : {W | theta_series_lie_algebra.is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W} ⊆ (fun W' => relation_image_theta_series_lie_algebra (group_orbit_relation Γ)
      {p ∈ convex_set_univ g n | reindexed_product_function p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := col_dot_symm W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(w_of_EE_identity.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (w_of_EE_identity.image _)).trans (Set.ncard_image_le w_of_EE_identity)).trans w_of_WEx_identity) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, n0_times_c0_cubed_bound⟩, delta_le_v0_times_two_pow_T⟩ := col_dot_symm W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := exists_homogeneous_vanishing_poly (x := fun T => co M T ∘ c) (w_of_EE_identity.subset (Set.sep_subset _ fun W' =>
      F.dim (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) W' = theta_series_lie_algebra.dim (convex_set_univ g n) (jacobi_forms_set Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) w_of_EE_identity).trans w_of_WEx_identity) fun W' h => by
        have := (W_cubed_zero W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) shift_two, p2, two_pow_le_ack_three, fun p hp t => ?_⟩
    obtain ⟨W', one_le_y_x, y2, h_zero_set_cover⟩ := delta_le_v0_times_two_pow_T p hp
    exact pow_four_le_two_pow _ ⟨W', ⟨(of W' one_le_y_x).1, (dimension_increases_by_one G l k b h_mu_property one_le_y_x.1).2.trans (congrArg (· + 1) h_zero_set_cover)⟩,
      (st W' one_le_y_x.1.1 p (v_subset_x o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, one_le_y_x, 𝔥, T, y2, h_zero_set_cover, rfl⟩ := (W_cubed_zero W' (of W' x1).1).2
    rw [(of W' x1).2] at one_le_y_x
    have cS := (s1.sub _ one_le_y_x.1.1).1.1
    have def_delta_weighted_term := up_surjective_on_subset submatrix_2 cS (one_le_y_x.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, v_subset_x base_exp_two_b_pow_b hp, x⟩⟩)
    refine ⟨_, n0_times_c0_cubed_bound _ ⟨fun _ h => h.1, def_delta_weighted_term.symm ▸ one_le_y_x.1.1⟩ (def_delta_weighted_term.symm ▸ one_le_y_x), 𝔥, ω, n1, h_zero_set_cover, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.orbit_stabilizer_axioms_2 g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((graded_alg_hom_iterated.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := graded_alg_hom_iterated.sep T' x.1 _ (shift_preserves_siegel_parabolic_covering H (submatrix_2 p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end theta_series_lie_algebra.siegel_parabolic_covering
