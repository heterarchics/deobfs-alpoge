import Proofs.countable_module_transfer
import Proofs.homogeneous_poly_separation_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.B
open almost_complex_lattice_automorphic hiding jet_universe_contains_special_set
open automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step Function
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (fx : approximation_growth_bounds.symplectic_structure)
include a y fx

theorem trivial_hypothesis_chain_instance : main_hypothesis_chain_diophantine_approximation_bounds_8 := fun t l1 make_tuple iterated_power_tower_bounded_height_finiteness g r j B B' e perm_cond_apply M M' κ κ' _ _ θ θ' dvd_map L L' => by
  obtain ⟨bound_iterated, k_leq_R_bound, ⟨k, card_le_two_pow_T⟩, block_matrix_assembly, le_two_pow_T⟩ := make_tuple g r j B B' e perm_cond_apply
  obtain ⟨T1, iterated_tower_bounds⟩ := iterated_power_tower_bounded_height_finiteness g r j B B' e perm_cond_apply M M' κ κ' θ θ' dvd_map L L'
  obtain ⟨𝒯, monomial_to_poly⟩ := L.mod
  obtain ⟨hl_bound, h_exists_13⟩ := L'.mod
  obtain ⟨good_pair, three_p_pow_j_pos⟩ := exists_shifted monomial_to_poly j
  have first_component_6 := (a.G.f.dimension_equals_height _ _ _ _ _ h_exists_13).1
  have excluded_index := (a.G.f.dimension_equals_height _ _ _ _ _ three_p_pow_j_pos).1
  have N := a.G.f.height_bound_implies_2 _ _ _ (a.G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1
  have N' := a.G.f.height_bound_implies_2 _ _ _ first_component_6
  have witness_nat := a.G.f.height_bound_implies_2 _ _ _ excluded_index
  have d0 : ∀ {W p}, reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ B'.X _ → reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ W → p ∈ bounded_of_succ (r := r) e M W := fun m h => ⟨_, fun i => ⟨(k_leq_R_bound _).1 m i, element_in_closure rfl⟩, h⟩
  have d1 : ∀ {W W'}, W ⊆ W' → bounded_of_succ (r := r) e M W ⊆ bounded_of_succ e M W' := fun s _ ⟨p, u, v⟩ => ⟨p, u, s v⟩
  have left_gap_positive_part_langlands_T_sequence_bounds : reindex_family_via_equiv_structure_transfer_via_reindexing e '' pi_type_subset j (B.X r) ⊆ B'.X _ := by rintro _ ⟨p, h, rfl⟩; exact (k_leq_R_bound p).2 fun i => h i trivial
  have d2 : ∀ {W}, W ⊆ reindex_family_via_equiv_structure_transfer_via_reindexing e '' pi_type_subset j (B.X r) → bounded_of_succ e M (jet_universe_contains_special_set M' W) = bounded_of_succ e M W := fun s => Set.Subset.antisymm (by
    rintro q ⟨p, u, v⟩
    obtain ⟨_, w, -, v⟩ := hull_pairwise_connection a (s.trans left_gap_positive_part_langlands_T_sequence_bounds) v
    obtain ⟨p₀, m, rfl⟩ := s w
    obtain ⟨c1, c2⟩ := span_singleton_dim_zero a l1 L' (left_gap_positive_part_langlands_T_sequence_bounds ⟨_, m, rfl⟩)
    obtain ⟨abs_le_one_cases, main_result_step_three⟩ := iterated_tower_bounds _ (orbit_map_monotone (Set.singleton_subset_iff.2 ⟨_, m, rfl⟩)) c1
    have : bounded_of_succ e M (jet_universe_contains_special_set M' {reindex_family_via_equiv_structure_transfer_via_reindexing e p₀}) ⊆ Set.univ.pi fun i => jet_universe_contains_special_set M {p₀ i} := by_contra fun h => Nat.not_lt_zero _
      (((witness_nat.2.2.2.2 _ (at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly fun i => (span_singleton_dim_zero a l1 L (m i trivial)).1)).2 _ abs_le_one_cases
        ⟨fun q h => ⟨p₀, fun i => ⟨m i trivial, h i trivial⟩, element_in_closure rfl⟩, h⟩).trans_eq (main_result_step_three.trans c2))
    exact ⟨p₀, fun i => ⟨m i trivial, this ⟨p, u, v⟩ i trivial⟩, w⟩) (d1 fun _ => element_in_closure)
  have bound_n_H : ∀ {l p}, good_sequence_properties l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) → shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ⊆ Set.range (reindex_family_via_equiv_structure_transfer_via_reindexing e) → shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ⊆ reindex_family_via_equiv_structure_transfer_via_reindexing e '' pi_type_subset j (B.X r) := fun o s z u => by
    obtain ⟨q, rfl⟩ := s u
    exact ⟨q, fun i _ => (k_leq_R_bound q).1 ((implies_properties l1 o).2.2.1 u) i, rfl⟩
  have e2_matrix_product : ∀ {l p}, good_sequence_properties l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) → shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ⊆ Set.range (reindex_family_via_equiv_structure_transfer_via_reindexing e) →
      matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (pi_type_subset j (B.X r)) (theta_specialization (nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) θ))) (bounded_of_succ e M (shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p))) ∧
      matrix_quadratic_form_bounds.F.dim (pi_type_subset j (B.X r)) (theta_specialization (nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) θ))) (bounded_of_succ e M (shifted_set l (reindex_family_via_equiv_structure_transfer_via_reindexing e p))) = product_height l (reindex_family_via_equiv_structure_transfer_via_reindexing e p) := fun o s => by
    obtain ⟨c1, c2⟩ := L'.alg _ _ (implies_properties l1 o).1
    rw [← c2, ← d2 (bound_n_H o s)]
    exact iterated_tower_bounds _ (orbit_map_monotone (bound_n_H o s)) c1
  have wr : ∀ {p}, reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ B'.X _ → shifted_set (combined_lie_algebra ⊥ (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) (reindex_family_via_equiv_structure_transfer_via_reindexing e p) ⊆ Set.range (reindex_family_via_equiv_structure_transfer_via_reindexing (r := r) e) := fun m z u =>
    have o := (card_le_two_pow_T _).2 ⟨m, _, rfl⟩
    ((card_le_two_pow_T z).1 ((implies_properties l1 o).2.2.2.le (monotone_linear_algebra_transfer a l1 o u))).2
  have monomial_inverse_map : ∀ {p}, reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ B'.X _ → IsLeast {Z | is_special_set_diophantine_approximation_bounds_8 (r := r) e M Z ∧ p ∈ Z} (neighborhood_of_lifted_point e M p) := fun {p} m => by
    refine ⟨⟨⟨_, p, relation_holds_linear_algebra_transfer l1 m, wr m, rfl⟩, d0 m (implies_properties l1 (relation_holds_linear_algebra_transfer l1 m)).2.1⟩, ?_⟩
    rintro _ ⟨⟨l, p₀, o, s, rfl⟩, p₁, u, v⟩ q ⟨q₁, u', v'⟩
    choose γ g1 δ g2 _ eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result using fun i => (u i).2
    obtain rfl : _ = p₁ := funext eta2_over_eta3_cubed
    obtain rfl := funext analytic_zeta_polynomial_dependence_result
    obtain ⟨γ', c1, c2⟩ := block_diagonal_lift_linear_algebra_transfer a j γ fun i => theta_series_lie_algebra.bounded_element_satisfies_condition a.l (g1 i)
    obtain ⟨δ', abs_le_one_cases, main_result_step_three⟩ := diagonal_product_factorization y.lv _ j _ e perm_cond_apply δ fun i => set_antitone_in_M y.lv _ L.tag_of.2.1 (g2 i)
    have c : ∀ x, (∀ i, x i ∈ B.X r) → map_submodule_by_linear γ' δ' (reindex_family_via_equiv_structure_transfer_via_reindexing e x) = reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => map_submodule_by_linear (γ i) (δ i) (x i) := fun x h =>
      Prod.ext (c2 _ fun i => (h i).1) (main_result_step_three fun i => (x i).2)
    obtain ⟨-, -, approximation_step_ten, eA⟩ := implies_properties l1 o
    have linear_bound_coefficient := (transport_preserves_fiber_and_metric t l1 witt_trunc_lift c1 abs_le_one_cases (approximation_step_ten v)).2.1
    rw [c _ fun i => (u i).1] at linear_bound_coefficient
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := linear_bound_coefficient.ge v'
    have W_cubed_zero := eA.ge ((implies_properties l1 (eA.le v)).2.2.2.le (monotone_linear_algebra_transfer a l1 (eA.le v) w_of_EE_identity))
    obtain ⟨x, hx, rfl⟩ := bound_n_H o s W_cubed_zero
    obtain rfl := bound_iterated ((c x fun i => hx i trivial).symm.trans w_of_WEx_identity)
    exact ⟨x, fun i => ⟨hx i trivial, span_singleton_transitive_subset a (Set.singleton_subset_iff.2 (hx i trivial)) ⟨_, g1 i, _, g2 i, _, rfl, rfl⟩ (u' i).2⟩, W_cubed_zero⟩
  have d3 : ∀ {Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (pi_type_subset j (B.X r)) (theta_specialization (nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) θ))) Z → bounded_of_succ e M (jet_universe_contains_special_set M' (reindex_family_via_equiv_structure_transfer_via_reindexing e '' Z)) ⊆ Z := fun c => by
    rw [d2 (Set.image_mono (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x c))]
    rintro q ⟨_, u, p, v, w⟩
    obtain rfl := bound_iterated w
    have m := fun i => span_singleton_in_BX a l1 L (u i).1 (u i).2
    exact membership_via_coordinate_equivalence c (fun i _ => m i) v fun i => (L.sep _ (m i) _ (u i).1).2 (span_singleton_transitivity a (u i).1 (u i).2)
  have relation_monotone_zero_level : ∀ {W}, W ⊆ jet_universe_contains_special_set M' (reindex_family_via_equiv_structure_transfer_via_reindexing e '' pi_type_subset j (B.X r)) → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B'.X _) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M') θ')) W →
      matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 (pi_type_subset j (B.X r)) (theta_specialization (nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) θ))) (is_special_set_diophantine_approximation_bounds_8 e M) (bounded_of_succ e M W) =
        matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 (B'.X _) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M') θ')) (is_toric_image_set M' ⊥) W := fun {W} s c => by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, u⟩, v⟩ := exists_point_in_ball_containing_set a l1 L' (P := reindex_family_via_equiv_structure_transfer_via_reindexing e '' pi_type_subset j (B.X r) ∩ W) c (Set.inter_subset_left.trans left_gap_positive_part_langlands_T_sequence_bounds) fun w h => by
      obtain ⟨z, u, v, v'⟩ := hull_pairwise_connection a left_gap_positive_part_langlands_T_sequence_bounds (s h)
      exact orbit_map_monotone (Set.singleton_subset_iff.2 (Set.mem_inter u (theta_image_set a l1 L' c.1 h v))) v'
    have m := left_gap_positive_part_langlands_T_sequence_bounds ⟨p, m, rfl⟩
    have o := relation_holds_linear_algebra_transfer l1 m
    have q := is_least_closed_set_containing_point a y t l1 L' m
    rw [dimension_identity a.G.f.height_bound_implies_2 first_component_6 ⟨⟨q.1.1, v⟩, fun Z h => q.2 ⟨h.1, h.2 u⟩⟩, dimension_identity a.G.f.height_bound_implies_2 excluded_index (Z := neighborhood_of_lifted_point e M p)
      ⟨⟨(monomial_inverse_map m).1.1, (d1 v).trans (d2 (bound_n_H o (wr m))).le⟩, fun Z h => (monomial_inverse_map m).2 ⟨h.1, h.2 (d0 m u)⟩⟩]
    exact congrArg₂ (fun u v : ℕ => (u : ℤ) - v) ((e2_matrix_product o (wr m)).2.trans (L'.alg _ _ (implies_properties l1 o).1).2.symm) (iterated_tower_bounds W s c).2
  refine ⟨⟨?_, ⟨?_, fun p m => monomial_inverse_map (left_gap_positive_part_langlands_T_sequence_bounds ⟨p, m, rfl⟩)⟩, ?_, ?_⟩, fun Z W c ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ => ?_⟩
  · rintro _ ⟨l, p, o, s, rfl⟩
    exact (e2_matrix_product o s).1
  · have := countable_set_B_L (B := B') (r := r * j)
    refine (Set.countable_range fun l : B'.L (r * j) => bounded_of_succ e M {z | good_sequence_properties l z}).mono ?_
    rintro _ ⟨l, p, o, -, rfl⟩
    exact ⟨l, congrArg _ (implies_properties l1 o).2.2.2.symm⟩
  · rintro _ Z p ⟨l, x, n, -, rfl⟩ h T lt -
    obtain ⟨-, approximation_step_ten, f, -⟩ := ((l1 g r B).2 l x).2 n
    obtain ⟨c1, c2⟩ := L.alg _ _ n
    obtain ⟨z, integer_matrix_one, total_scale⟩ := exists_point_in_ball_containing_set a l1 L c1 approximation_step_ten subset_rfl
    choose q q_bracket_bound pm_identity ev_negation_identity using fun i => hull_pairwise_connection a approximation_step_ten (h i).2.1
    have m := (k_leq_R_bound q).2 fun i => approximation_step_ten (q_bracket_bound i)
    have combine_tori := fun z h => (L.alg _ z (implies_properties l1 (relation_holds_linear_algebra_transfer l1 h)).1).2
    refine ⟨q, fun i => ⟨approximation_step_ten (q_bracket_bound i), (L.sep _ (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x c1.1 (h i).2.1) _ (approximation_step_ten (q_bracket_bound i))).2 (pm_identity i)⟩,
      (Nat.cast_le.2 ((e2_matrix_product (relation_holds_linear_algebra_transfer l1 m) (wr m)).2.le.trans (le_two_pow_T l x q n q_bracket_bound))).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨n', e1, e2, -⟩ := f _ (q_bracket_bound i)
    have g_inverse_lipschitz := ((((l1 g r B).2 l _).2 n').2.2.1 z (e1.ge integer_matrix_one)).2.2.2 ⊥ (bottom_le_lie_ideal _)
    have eventually_property_c_at_top := (N.2.2.2.1 _ _ (lt.2 ⟨(is_least_closed_set_containing_point a y t l1 L (approximation_step_ten integer_matrix_one)).1.1, total_scale⟩)).trans (combine_tori z (approximation_step_ten integer_matrix_one)).le
    have bounded_height_and_index_main_implication := (combine_tori _ (approximation_step_ten (q_bracket_bound i))).ge.trans (N.2.2.2.1 _ _ ((is_least_closed_set_containing_point a y t l1 L (approximation_step_ten (q_bracket_bound i))).2 ⟨(h i).1, by
      obtain ⟨⟨l', x', o, -, e⟩, -, u⟩ := h i
      exact theta_image_set a l1 L (e ▸ (L.alg _ _ (implies_properties l1 o).1).1.1) u (pm_identity i)⟩))
    omega
  · intro V Y p c lt h s
    have index_map_apply : ∀ Y, exists_bounded_solution_with_divisibility M ⊥ Y → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) Y := by
      rintro _ ⟨l, x, n, -, rfl⟩
      exact (L.alg _ _ n).1
    have Y_main := theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x (index_map_apply Y lt.1.1).1
    obtain ⟨n, -, approximation_step_ten, -⟩ := implies_properties l1 (relation_holds_linear_algebra_transfer l1 ((k_leq_R_bound p).2 fun i => Y_main (lt.1.2 (h i))))
    have key : ∀ τ : Finset (Fin j), ∀ q, (∀ i, q i ∈ Y) → (∀ i ∉ τ, q i ∈ V) → q ∈ neighborhood_of_lifted_point e M p := fun τ => by
      induction τ using Finset.induction_on with
      | empty => exact fun q _ u => s fun i _ => u i (Finset.notMem_empty i)
      | insert i τ _ ih =>
        intro q u v
        let F := fun x : Fin j → B.P r => {z | reindex_family_via_equiv_structure_transfer_via_reindexing e (update x i z) ∈ shifted_set (combined_lie_algebra ⊥ (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) (reindex_family_via_equiv_structure_transfer_via_reindexing e p)}
        have twist_map : ∀ x, (F x).Nonempty → exists_bounded_solution_with_divisibility M ⊥ (jet_universe_contains_special_set M (F x)) := fun x ⟨z, m⟩ => by
          obtain ⟨n', e1, -⟩ := (((l1 _ _ B').2 _ _).2 n).2.2.1 _ m
          obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := block_matrix_assembly _ _ i n'
          refine ⟨k, _, matrix_right_inverse, bottom_le_lie_ideal _, congrArg _ ?_⟩
          simp only [matrix_left_inverse, e1, update_idem, F]
        obtain ⟨_, ⟨x, ⟨x1, c0_prime_bound⟩, rfl⟩, c'⟩ := bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms monomial_to_poly c (((Set.countable_univ_pi fun k => countable_span_singleton (M := M) (q k)).mono
          (Set.inter_subset_left (t := {x | (F x).Nonempty}))).image fun x => jet_universe_contains_special_set M (F x))
          (by rintro _ ⟨x, h, rfl⟩; exact (index_map_apply _ (twist_map x h.2)).1) fun z m => by
            obtain ⟨x, x1, c0_prime_bound⟩ := ih (update q i z) ((forall_update_iff q fun _ z => z ∈ Y).2 ⟨lt.1.2 m, fun k _ => u k⟩)
              ((forall_update_iff q fun k z => k ∉ τ → z ∈ V).2 ⟨fun _ => m, fun k h h' => v k (by simp [h, h'])⟩)
            have n0_times_c0_cubed_bound : x i ∈ F (update x i (q i)) := by simpa only [F, Set.mem_setOf_eq, update_idem, update_eq_self] using c0_prime_bound
            refine ⟨_, ⟨update x i (q i), ⟨fun k _ => (forall_update_iff x fun k z => z ∈ jet_universe_contains_special_set M {q k}).2 ⟨element_in_closure rfl, fun k h => ?_⟩ k,
              _, n0_times_c0_cubed_bound⟩, rfl⟩, orbit_map_monotone (Set.singleton_subset_iff.2 n0_times_c0_cubed_bound) (update_self i z q ▸ (x1 i).2)⟩
            exact span_singleton_transitivity a (x1 k).1 (update_of_ne h z q ▸ (x1 k).2)
        obtain ⟨γ, g1, δ, g2, z, m, e1⟩ := lt.2 ⟨twist_map x c0_prime_bound, c'⟩ (u i)
        exact ⟨update x i z, fun k => ⟨(k_leq_R_bound _).1 (approximation_step_ten m) k, (forall_update_iff x fun k z => q k ∈ jet_universe_contains_special_set M {z}).2
          ⟨⟨γ, g1, δ, g2, z, rfl, e1⟩, fun k _ => span_singleton_transitivity a (Y_main (u k)) (x1 k trivial)⟩ k⟩, m⟩
    exact (dim_lower_bound_pi_product monomial_to_poly fx _ (fun _ => Y) (fun _ => index_map_apply Y lt.1.1) (by simp)).trans (witness_nat.2.2.2.1 _ _ fun q u =>
      key Finset.univ q (fun i => u i trivial) fun i v => absurd (Finset.mem_univ i) v)
  · obtain ⟨f1, f2⟩ := N'.2.1 _ (T1 W w_of_EE_identity.1)
    have set_def := orbit_map_monotone (M := M') (Set.image_mono (f := reindex_family_via_equiv_structure_transfer_via_reindexing e) (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x c))
    have h_max_prop := orbit_map_monotone (M := M') (Set.image_mono (f := reindex_family_via_equiv_structure_transfer_via_reindexing e) w_of_WEx_identity)
    obtain ⟨_, ⟨W', ⟨⟨u1, double_submodule_via_product⟩, -⟩, rfl⟩, triple_product_of_t_minus_one_is_zero⟩ := (witness_nat.2.2.1 _ (f1.image (bounded_of_succ e M)) (by
      rintro _ ⟨W', u, rfl⟩
      exact (iterated_tower_bounds W' (u.1.2.trans (h_max_prop.trans set_def)) u.1.1).1.1)).2 W w_of_EE_identity fun p m => by
        obtain ⟨W', u, v⟩ := f2.le (element_in_closure ⟨p, m, rfl⟩)
        exact ⟨_, ⟨W', u, rfl⟩, d0 (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x u.1.1.1 v) v⟩
    obtain rfl := triple_product_of_t_minus_one_is_zero.antisymm ((d1 double_submodule_via_product).trans (d3 w_of_EE_identity.1))
    refine ⟨W', ⟨u1, double_submodule_via_product.trans h_max_prop, fun W'' v1 v2 v3 => ?_⟩, rfl⟩
    obtain ⟨bound_g_by_beta_J, height_one_spectrum_at_five⟩ := iterated_tower_bounds W'' (v3.trans set_def) v1
    rw [← relation_monotone_zero_level (v3.trans set_def) v1, ← relation_monotone_zero_level (double_submodule_via_product.trans (h_max_prop.trans set_def)) u1]
    refine W_cubed_zero _ bound_g_by_beta_J ⟨d1 v2.1, fun h => ?_⟩ ((d1 v3).trans (d3 c))
    exact absurd ((N'.2.2.2.2 _ u1).2 _ v1 v2) (not_lt.2 (height_one_spectrum_at_five.ge.trans ((witness_nat.2.2.2.1 _ _ h).trans (iterated_tower_bounds W' (double_submodule_via_product.trans (h_max_prop.trans set_def)) u1).2.le)))
end diophantine_approximation_bounds_7.B
