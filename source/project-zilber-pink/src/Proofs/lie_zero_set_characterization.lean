import Proofs.lie_subalgebra_fiber_membership

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Module Matrix Metric Filter Topology
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

open theta_series_lie_algebra matrix_quadratic_form_bounds Complex in
theorem join_decomposition_of_relation (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (hu : height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {𝔥 : matrix_quadratic_form_bounds.Lie (g + r)} {T₀ : triplet_structure (g + r)} (h : theta_series_lie_algebra.compatible_tau_lie 𝔥 T₀) : theta_series_lie_algebra.compatible_tau_lie (pair_well_formed g 𝔲 ⊔ 𝔥) T₀ ∧
    ∀ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲 ⊔ 𝔥) T₀, ∃ T' ∈ theta_series_lie_algebra.shifted_set 𝔥 T₀, T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T' := by
  have l := a.l
  obtain ⟨a1, -, a3, -⟩ := l.seminorm_axioms_2 g r
  have nm := lie_subalgebra_in_normalizer l 𝔲 h.2.1
  refine ⟨(((l.orbit_topology g r _ _ (((l.orbit_stabilizer_axioms_2 g r).2.2 _ h.1).2.2.2.2.2 𝔲 hu).2.1).2.2.2.1 _ h).2.2.2.2 nm).1, fun T w => ?_⟩
  have hT := w.1
  obtain ⟨witness_lie, e⟩ : ∃ witness_lie : matrix_quadratic_form_bounds.Lie (g + r), witness_lie.toSubmodule = (pair_well_formed g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((pair_well_formed g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : pair_well_formed g 𝔲 ⊔ 𝔥 ≤ witness_lie := sup_le (fun _ h => e.ge (Submodule.mem_sup_left h)) fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨Y, one_le_y_x, Y', y2, h_zero_set_cover⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := theta_series_lie_algebra.cons_bit (pair_well_formed g 𝔲) ⊔ theta_series_lie_algebra.cons_bit 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show theta_series_lie_algebra.toC (a + b) = theta_series_lie_algebra.toC a + theta_series_lie_algebra.toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) (orthogonal_antitone l1 w.2))
  have z : ∀ t (S S' : neighborhood_structure r ℂ), submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S + t • submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S' = submodule_of_sub 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : submodule_of_sub 0 0 (0 : is_product_function g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, bound_iterated, rfl⟩ : ∃ S : neighborhood_structure r ℂ, S.IsSymm ∧ Y = submodule_of_sub 0 0 0 S := by
    clear h_zero_set_cover
    induction one_le_y_x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
        simp [theta_series_lie_algebra.toC, submodule_of_sub, fromBlocks_2]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 _ hT.2 (abs_ev T) _ (((l.orbit_decomposition_axioms_2 g r).1 T hT).2.1.add (bound_iterated.smul (I / 2)))
  have linear_bound_coefficient := (l.complex_conjugation_axioms_2 g r _ c1).2.2.1
  rw [c2, abs_le_one_cases, main_result_step_three, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at linear_bound_coefficient
  have main_result_final := linear_bound_coefficient.trans (Eq.trans (by simp [delta_i]) ((congrArg (· + (-1 : ℂ) • submodule_of_sub 0 0 0 S) (l.complex_conjugation_axioms_2 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [main_result_final, add_sub_right_comm, ← h_zero_set_cover]; simpa using y2⟩, hT, by rw [main_result_final]; simpa using one_le_y_x⟩

theorem bool_pair_y_evaluation (x : B.P r) : B.shifted_value x ∘ (B.e ∘ .inr) = x.2 := funext fun i => coprod_map_apply_inr i
theorem membership_in_product_lie_subalgebra {𝔩 : matrix_quadratic_form_bounds.Lie (g + r)} {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ shifted_set (𝔩, make_tuple (B.e ∘ .inr) ⊥) x ↔ z.1 ∈ theta_series_lie_algebra.shifted_set 𝔩 x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have e : (B.shifted_value z - B.shifted_value x) ∘ (B.e ∘ .inr) = z.2 - x.2 := by rw [← bool_pair_y_evaluation z, ← bool_pair_y_evaluation x]; rfl
  refine ⟨fun u => ?_, fun u => ⟨maps_into_E_X ⟨w.1, u ▸ h.2⟩, mem_comap_iff_comp.2 (by rw [e, u, sub_self]; exact zero_mem _)⟩⟩
  have := mem_comap_iff_comp.1 u.2
  rw [e] at this
  exact sub_eq_zero.1 (orbit_closure_of_bot.le this)

theorem non_special_implies_algebraic_closure (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_cp_log_q_bound : sublattice_dimension_bound) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (monomial_to_poly : property_existence_and_separation) (al : property_dimension_bound) : fiberwise_zariski_density_condition := by
  intro g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (al g)) (chain_threshold_structure.tower_le_prod (monomial_to_poly g) (brumerkraemer_bound a from_a weighted_matrix_sum al g)))
    (chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (a.a.nonvanishing_bound g))) ?_
  rintro M M0 ⟨⟨⟨weighted_matrix_sum, al⟩, monomial_to_poly, a0⟩, ⟨c, hl_bound, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ complex_coeq_id excluded_index T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨h_homogeneous_6, m₀⟩, weighted_matrix_sum, -⟩ := weighted_matrix_sum r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (monomial_to_poly r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => excluded_index ?_
  have hp := theta_series_lie_algebra.N.subset_X hV complex_coeq_id
  obtain ⟨c₀, hc⟩ := ((a.b.ps_val_galois g r M c hl_bound hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := theta_series_lie_algebra.N.modification_preserving_properties a.l hT₁ (P := fun Z => theta_series_lie_algebra.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((theta_series_lie_algebra.N.unit_eigenvalue_nonzero (theta_series_lie_algebra.N.co_preserves_analyticity a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact theta_series_lie_algebra.y_in _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, w_of_EE_identity, -, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := theta_series_lie_algebra.N.existence_of_minimal_neighborhood a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (theta_series_lie_algebra.N.co_preserves_analyticity a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have a_le_t_minus_invR_times_J_with_Q := a3 1 _ (minimum_exponential_sum_implies_zero_derivative _ h2) fun j => (W_Ex_zero_if_EE_eigen fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [proportional_entries_from, slice_by_index, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 a_le_t_minus_invR_times_J_with_Q
  have base_u_squared : B.E.compatible_tau_lie (make_tuple (B.e ∘ .inr) ⊥) (B.shifted_value (T₁ 0, y)) := (right_inclusion_is_embedding B.prod_card_bound).top_divides_y0 (maps_into_E_X hp) (by rw [bool_pair_y_evaluation]; exact trivial_submodule_point_properties hp.2)
  have n : compatible_tau_lie (B := B) (𝔩, make_tuple (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, base_u_squared⟩
  have ackermann_bound_by_A := (choice_cp_log_q_bound g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : nat_le_mul_class B.D.n)) (funext fun i => (coprod_map_apply_inr i).symm))).2
  rw [bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure] at ackermann_bound_by_A
  obtain ⟨integer_matrix_one, total_scale⟩ := a0 _ _ n
  have h_finset_exists : W = jet_universe_contains_special_set M (shifted_set (B := B) (𝔩, make_tuple (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.height_bound_implies_2 _ _ _ (a.G.f.dimension_equals_height _ _ _ _ _ m₀).1).2.2.2.2 W w_of_EE_identity).2 _ integer_matrix_one
      ((W_cubed_zero _ integer_matrix_one.1 fun t h => element_in_closure ((membership_in_product_lie_subalgebra hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at ackermann_bound_by_A
    omega
  have embed_torsion_mem := h_finset_exists.ge.trans (W_cubed_zero V (((weighted_matrix_sum ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := join_decomposition_of_relation a 𝒟.symm a1
  have n' : compatible_tau_lie (B := B) (theta_series_lie_algebra.pair_well_formed g 𝔲 ⊔ 𝔩, make_tuple (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, base_u_squared⟩
  obtain ⟨q_bracket_bound, pm_identity⟩ := al _ _ n' le_sup_left
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, q_bracket_bound, element_in_closure matrix_right_inverse, fun z hz => ?_, not_lt.1 fun lt => t2 (fin24_to_fin4_integer_table _ _ double_submodule_via_product.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have growth_rate_param := theta_series_lie_algebra.N.subset_X q_bracket_bound.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (membership_in_product_lie_subalgebra hp).1 v
    obtain ⟨Z, v3, bound_g_by_beta_J⟩ := s2 _ v1
    have one_point_weighted_sum_probabilistic_independence_bounds : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact theta_series_lie_algebra.N.F_equivalence_transfer hV (embed_torsion_mem (element_in_closure ((membership_in_product_lie_subalgebra (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) growth_rate_param
      ((sep _ one_point_weighted_sum_probabilistic_independence_bounds z growth_rate_param).2 ⟨γ, i, δ, d, z₁, (orbit_under_symmetric_subspace a from_a 𝒟.symm one_point_weighted_sum_probabilistic_independence_bounds).2 ⟨bound_g_by_beta_J, v2⟩, e⟩)
  · refine ((pair_four_eq_neg_2 _ double_submodule_via_product).2.2.2.2 ?_ ((membership_in_product_lie_subalgebra (z := (T t, y)) hp).2 ⟨theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), triple_product_of_t_minus_one_is_zero]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, double_poly_map⟩ := transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 𝒟.symm (theta_series_lie_algebra.bounded_element_satisfies_condition a.l i) (set_antitone_in_M x₀.lv _ h3 d) (matrix_left_inverse v)
    have one_le_y_x := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have h_zero_set_cover := (unit_shift_lemma z₁ v).2.2.2 𝔲 le_sup_left
    have def_delta_weighted_term := (((((l1 g r B).2 _ _).2 (pair_four_eq_neg_2 _ (nm _ hp)).1).2.2.2 _ double_submodule_via_product).2.2.1)
    rw [inf_eq_right.2 (show ((theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), triple_product_of_t_minus_one_is_zero] at def_delta_weighted_term
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ one_le_y_x y2 double_poly_map h_zero_set_cover def_delta_weighted_term pm_identity
end automorphic_transfer_framework
