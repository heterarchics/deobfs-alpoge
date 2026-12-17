import Proofs.group_action_composition

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic augmented_filter_structure matrix_quadratic_form_bounds.F diophantine_approximation_structure_automorphic_transfer_framework
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (matrix_quadratic_form_bounds.multiplicative_submultiplicative G) := have : Countable (matrix_quadratic_form_bounds.matrix_over G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (gl_int n) := have : Countable (sq_matrix n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem orbit_set_def (a₀ : main_hypotheses_bundle_automorphic_transfer_framework_3) (lv : F.theta_abelian_variety_heights) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, compatible_tau_lie l x → theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 → ring_like_structure_on_relation (B.X r) 𝓕 (jet_universe_contains_special_set M (shifted_set l x))) (em : ring_like_structure_on_relation (B.X r) 𝓕 ∅)
    (block_to_move_alt : ∀ W (𝒞 : Set (Set (B.P r))), is_irreducible_component_irreducible_component_dimension_3 (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, ring_like_structure_on_relation (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : compatible_tau_lie l x) (shift_two : theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : is_irreducible_component_irreducible_component_dimension_3 (B.X r) 𝓕 W)
    (w_is : p ∈ W) (w_of_EE_identity : W ⊆ jet_universe_contains_special_set M (shifted_set l x)) (w_of_WEx_identity : W ⊆ closure_transfer_across_spans M 𝔲 p) : ∃ b ∈ shifted_set l x, b ∈ jet_universe_contains_special_set M {p} ∧ product_height (combined_lie_algebra 𝔲 b) b = product_height (combined_lie_algebra 𝔲 p) p ∧
      compatible_tau_lie (l ⊓ combined_lie_algebra 𝔲 b) b ∧ W ⊆ jet_universe_contains_special_set M (shifted_set (l ⊓ combined_lie_algebra 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 witt_trunc_lift x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => transport_preserves_fiber_and_metric (γ := γ) (δ := δ) trace_nonneg_from_posdef l1 witt_trunc_lift (theta_series_lie_algebra.bounded_element_satisfies_condition (M := M) a₀.l u) (set_antitone_in_M lv _ h3 v) hp
  have span_power : ∀ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ δ ∈ B.D.tag_of M, ∀ b ∈ shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set (combined_lie_algebra 𝔲 p) p,
      compatible_tau_lie l b ∧ good_sequence_properties (combined_lie_algebra 𝔲 (map_submodule_by_linear γ δ p)) b ∧ shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set (combined_lie_algebra 𝔲 p) p = shifted_set l b ∩ shifted_set (combined_lie_algebra 𝔲 (map_submodule_by_linear γ δ p)) b ∧
        product_height (combined_lie_algebra 𝔲 (map_submodule_by_linear γ δ p)) b = product_height (combined_lie_algebra 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, abs_le_one_cases, -⟩ := ((L _ _).2 matrix_right_inverse).2.2.1 b hb.2
    exact ⟨bound_iterated, (matrix_left_inverse b).1 hb.2, by rw [k_leq_R_bound, c2], abs_le_one_cases.trans sum_bounded_by_next_growth⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, one_point_weighted_sum_probabilistic_independence_bounds⟩ := block_to_move_alt _
    ((fun q : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n => jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear q.1 q.2 '' shifted_set (combined_lie_algebra 𝔲 p) p)) ''
      {q | q.1 ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M ∧ q.2 ∈ B.D.tag_of M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set (combined_lie_algebra 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set (combined_lie_algebra 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show ring_like_structure_on_relation _ _ (jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set (combined_lie_algebra 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := span_power γ u δ v b hb
        obtain ⟨block_matrix_assembly, le_two_pow_T, -⟩ := ((L l b).2 bound_iterated).2.2.2 _ ((L _ b).1 k_leq_R_bound).1
        have := al _ b block_matrix_assembly (le_inf shift_two le_sup_right)
        rwa [le_two_pow_T, ← card_le_two_pow_T] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := w_of_EE_identity hw
      obtain ⟨γ₂, a_le_t_minus_invR_times_J_with_Q, δ₂, ackermann_bound_by_A, b₂, iterate_ack_four_le_ack_six, e2⟩ := w_of_WEx_identity hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) a_le_t_minus_invR_times_J_with_Q, mul_mem (inv_mem a2) ackermann_bound_by_A⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, iterate_ack_four_le_ack_six, ?_⟩, e1⟩
      have i_two_ge_one := theta_series_lie_algebra.bounded_element_satisfies_condition a₀.l a1
      rw [transitivity_of a₀ (theta_series_lie_algebra.bounded_element_satisfies_condition a₀.l a_le_t_minus_invR_times_J_with_Q) (theta_series_lie_algebra.units_inv a₀.l i_two_ge_one) _ _ (((L _ p).2 (nm p hp)).2.1 iterate_ack_four_le_ack_six),
        show map_submodule_by_linear γ₂ δ₂ b₂ = map_submodule_by_linear γ₁ δ₁ b₁ from e2.symm.trans e1, inverse_cancels a₀ i_two_ge_one _ (lx.2.1 a3)])
  obtain ⟨b, hb, galois_span, -⟩ := hull_pairwise_connection a₀ (fun _ z => lx.2.1 z.1) (one_point_weighted_sum_probabilistic_independence_bounds w_is)
  obtain ⟨γ', u', δ', v', p₀, term_soudpy, prime_bound⟩ := id galois_span
  rw [show p₀ = p from term_soudpy] at prime_bound
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := span_power γ u δ v b hb
  have left_gap_positive_part_langlands_T_sequence_bounds := lx.2.1 hb.1
  have le_two_pow_T : product_height (combined_lie_algebra 𝔲 b) b = product_height (combined_lie_algebra 𝔲 p) p := by rw [prime_bound]; exact (mm γ' u' δ' v').2.2
  have poly_struct_invariance := (((L _ b).2 ((L _ b).1 k_leq_R_bound).1).2.2.2 _ (nm b left_gap_positive_part_langlands_T_sequence_bounds)).2.2.2.2 (by rw [inf_eq_right.2 (level_bound_propagation a₀ k_leq_R_bound le_sup_right)]; omega)
  obtain ⟨p_adic_quotient_comp, h_bound_le_threshold, -⟩ := ((L l b).2 bound_iterated).2.2.2 _ (nm b left_gap_positive_part_langlands_T_sequence_bounds)
  exact ⟨b, hb.1, galois_span, le_two_pow_T, p_adic_quotient_comp, one_point_weighted_sum_probabilistic_independence_bounds.trans (orbit_map_monotone (by rw [h_bound_le_threshold]; exact card_le_two_pow_T.le.trans (Set.inter_subset_inter_right _ poly_struct_invariance)))⟩

theorem ultrafilter_limit_induction_step_theta_series_lie_algebra_4 (a₀ : main_hypotheses_bundle_automorphic_transfer_framework_3) (lv : F.theta_abelian_variety_heights) : theorem_main_1_statement := by
  intro trace_nonneg_from_posdef l1 basis_product al w_is_grade_zero ge sl S g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (al g) (w_is_grade_zero g)) (chain_threshold_structure.tower_le_prod (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, w_is_grade_zero⟩, ge, sl⟩ h3 f a V base_exp_two_b_pow_b sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : separating_model_data g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : separating_model_data g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_orbit_dim_eq : ∀ (b : separating_model_data g M), ∀ x ∈ b.B.X b.r, (f b).closure_transfer_across_spans.sd x + Module.finrank ℚ b.𝔲 = product_height (combined_lie_algebra b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, double_submodule_via_product⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, compatible_tau_lie l x ∧ theta_series_lie_algebra.pair_well_formed g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, compatible_tau_lie l x ∧ theta_series_lie_algebra.pair_well_formed g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 h_lie_subalgebra theta_series_sub h_cell_lifting t E' e' h s1 s2 R cancellation_mod_three existence_bound_nat_param using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p complex_coeq_id z0 => ?_⟩
  have no := bdd_above_implies a₀.G (f a).closure_transfer_across_spans
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := base_exp_two_b_pow_b; exact fun _ h => h.1
  have hp := VX complex_coeq_id
  have s0 := theta_in_specialization_locus (S := (f a).closure_transfer_across_spans) (K := algebraic_closure_Q_in_C) a₀.G hp
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := exists_intermediate_subspace_bounded_codim a₀.G.f.height_bound_implies_2 no (exists_bounded_solution_with_divisibility M a.𝔲) s0 (theta_series_lie_algebra.trunc_sub_x base_exp_two_b_pow_b complex_coeq_id)
  obtain ⟨l, m1, x, n1, shift_two, degree_triple⟩ := double_submodule_via_product W w_of_WEx_identity
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, shift_two⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have cancellation_mod_three := cancellation_mod_three i; have existence_bound_nat_param := existence_bound_nat_param i
  rw [hl] at s1 s2 cancellation_mod_three existence_bound_nat_param
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, le_two_pow_T, p_adic_quotient_comp, h_bound_le_threshold⟩ := orbit_set_def a₀ lv trace_nonneg_from_posdef l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (w_is_grade_zero a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 shift_two hp s0 (theta_series_lie_algebra.element_in_own_fiber _ _ hp) (w_of_EE_identity.trans degree_triple.1.2)
    (theta_series_lie_algebra.trunc_sub_x (theta_is_specialization_of (S := (f a).closure_transfer_across_spans) a₀.G hp) ((f a).spec.least p hp).1.2)
  have bound_iterated := (lx.2.2.1 b hb).1
  have ul : theta_series_lie_algebra.pair_well_formed g a.𝔲 ≤ (l ⊓ combined_lie_algebra a.𝔲 b).1 := le_inf shift_two le_sup_right
  have d1 := codim_bound_by_dim_difference (X := a.B.X a.r) (𝓕 := theta_specialization (a.θ S)) (is_toric_image_set := exists_bounded_solution_with_divisibility M a.𝔲) ⟨_, b, p_adic_quotient_comp, ul, rfl⟩ h_bound_le_threshold
  have d2 := dimension_identity a₀.G.f.height_bound_implies_2 no degree_triple
  obtain ⟨q_bracket_bound, pm_identity, p', ev_negation_identity⟩ := s2 b bound_iterated
  have pi_type_subset : p' ∈ (a.B.up (h i)).X a.r := ⟨ev_negation_identity.2.1.1, ev_negation_identity.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, integer_matrix_one, total_scale, -⟩ := hull_pairwise_connection a₀ lx.2.1 (degree_triple.1.2 hw)
    exact (existence_bound_nat_param w (VX (w_of_WEx_identity.2.1 hw)) p' pi_type_subset).2 ⟨z, total_scale, p', element_in_closure rfl, ev_negation_identity.move l1 ((lx.2.2.1 b hb).2.1.ge integer_matrix_one)⟩
  obtain ⟨w, one_le_y_x, y2⟩ := exists_zero_weight_element a₀.G a₀.k (f a).closure_transfer_across_spans hp
  have h_zero_set_cover := theta_series_lie_algebra.valuation_inequality_under_relation a₀.k.hRK ((f a).model.ne _ one_le_y_x.1) ((f ⟨_, _, h_cell_lifting i, a.B.up (h i)⟩).model.ne _ pi_type_subset) ((R i).mem _ _ (rel w (w_of_EE_identity one_le_y_x))).2.2.1
  have def_delta_weighted_term : (f a).closure_transfer_across_spans.good_dim ((f a).closure_transfer_across_spans.cluster_set_def algebraic_closure_Q_in_C p) = (f a).closure_transfer_across_spans.height_of_evaluation p := specialization_measure_eq_theta_val a₀.G a₀.k hp
  have h_self_of_nhds_2 : (f a).closure_transfer_across_spans.good_dim ((f a).closure_transfer_across_spans.cluster_set_def algebraic_closure_Q_in_C p) ≤ (f a).closure_transfer_across_spans.good_dim W := mono a₀.G w_of_EE_identity
  refine ⟨i, p', W, w_of_WEx_identity.1, w_of_EE_identity (theta_series_lie_algebra.element_in_own_fiber _ _ hp), w_of_WEx_identity.2.1, rel, Nat.le_zero.1 (h_zero_set_cover.trans y2.le), lt_of_lt_of_le z0 (def_delta_weighted_term.ge.trans h_self_of_nhds_2), ?_⟩
  have h_pred := (basis_product g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 shift_two q_bracket_bound ev_negation_identity).1
  have h_growth_bound_9 := h_orbit_dim_eq ⟨_, _, h_cell_lifting i, a.B.up (h i)⟩ p' pi_type_subset
  have y_le_y_pow8 := h_orbit_dim_eq a p hp
  have height_bound_7 : (f a).closure_transfer_across_spans.good_dim (jet_universe_contains_special_set M (shifted_set l x)) + Module.finrank ℚ a.𝔲 = product_height l x := (al a l x n1 shift_two).2
  have h_dim_eq_2 : (f a).closure_transfer_across_spans.good_dim (jet_universe_contains_special_set M (shifted_set (l ⊓ combined_lie_algebra a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = product_height (l ⊓ combined_lie_algebra a.𝔲 b) b := (al a _ b p_adic_quotient_comp ul).2
  have h_s2_component := (s2 x n1).2.1
  have h_y_le_pow : ((f a).closure_transfer_across_spans.good_dim (jet_universe_contains_special_set M (shifted_set l x)) : ℤ) - (f a).closure_transfer_across_spans.good_dim W ≤
      (f a).closure_transfer_across_spans.good_dim (jet_universe_contains_special_set M (shifted_set (l ⊓ combined_lie_algebra a.𝔲 b) b)) - (f a).closure_transfer_across_spans.good_dim ((f a).closure_transfer_across_spans.cluster_set_def algebraic_closure_Q_in_C p) := (d2.ge.trans W_cubed_zero).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ def_delta_weighted_term h_pred h_growth_bound_9 y_le_y_pow8 height_bound_7 h_dim_eq_2 h_s2_component h_y_le_pow cancellation_mod_three le_two_pow_T
end automorphic_transfer_framework
