module
public import Proofs.lift_measure_construction
public import Proofs.admissible_valuation_limit
public import Proofs.signed_support_orthogonal
import Proofs.character_orthogonality_galois
import all Proofs.adjugate_matrix_norm_bounds

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds index_pairing_independence
variable {p : ℕ} [Fact p.Prime]

section heights_valuations_kahler
variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))} {z z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → M.F}

theorem pairwise_relation_preserved_under_map {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, normed_smul_metric_space.sieve_parameter_conditions n n' (z v)) (s) :
    normed_smul_metric_space.sieve_parameter_conditions n n' (limit_of_frobenius_twists p N z s) :=
  (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).1 (distance_preserved_under_construction p N z s hn fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).2 (hk v boolean_component_weight))

theorem scalar_shift_of_aggregated_point {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ N, normed_smul_metric_space.sieve_parameter_conditions n n' (z v))
    (a : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → ℝ≥0) (s) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ a v • n) s = limit_of_frobenius_twists p N z s ⊞₂ (∑ v ∈ N, a v) • n :=
  shift_linearity_of_construction p N z s hn (fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).2 (hk v boolean_component_weight)) a

theorem aggregation_with_convergent_shift {P : Set M.F} (hP : cone_structure_probabilistic_independence_bounds P) {x : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → M.F}
    {φ : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → M.F → ℝ} (hz : ∀ v ∈ N, z v ∈ P) (hx : ∀ v, fiber_data_structure P (x v) (φ v)) {y : M.F}
    (hy : fiber_data_structure P y fun u => ∑ v ∈ N, φ v u) (s) : limit_of_frobenius_twists p N (fun v => z v ⊞₂ x v) s = limit_of_frobenius_twists p N z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ N, ∃ y, fiber_data_structure P y (fun u => ∑ v ∈ D, φ v u) ∧
      limit_of_frobenius_twists p N (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = limit_of_frobenius_twists p N z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, fiber_data_structure.zero_2 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', H_dominates_image, par⟩ := (hx a).exists_good_approximant
      have mem : ∀ v ∈ N, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v boolean_component_weight => by
        split_ifs
        exacts [hP.box _ (hz v boolean_component_weight) _ (hx v).mem, hz v boolean_component_weight]
      have one := scalar_shift_of_aggregated_point H_dominates_image (fun v boolean_component_weight => par _ (mem v boolean_component_weight)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq', ite_eq_left (hD (Finset.mem_insert_self a D)), one_smul] at one
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image (pairwise_relation_preserved_under_map H_dominates_image (fun v boolean_component_weight => par _ (hz v boolean_component_weight)) s) (par y hy.mem), ← e, ← one]
      refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v _ => ?_
      by_cases boolean_component_weight : v = a
      · simp [boolean_component_weight, ha]
      · simp [boolean_component_weight]
  obtain ⟨y', hy', e⟩ := part N subset_rfl
  rw [hy.unique_2 hy' fun _ _ => rfl, ← e]
  exact congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => (ite_eq_left boolean_component_weight).symm

theorem aggregation_well_defined_off_N (h : ∀ s ∉ N, limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N z' s) : limit_under_at_top_construction p N z = limit_under_at_top_construction p N z' := by
  have off : ∀ᶠ s in cofinite, s ∉ N := N.eventually_cofinite_notMem
  have prod : ∀ r, (∀ s ∉ N, norm_from_origin (limit_of_frobenius_twists p N z s) = r) → inner_product_form (limit_under_at_top_construction p N z) (limit_under_at_top_construction p N z') = r ^ 2 := fun r hr =>
    tendsto_nhds_unique ((limit_under_at_top_construction p N z).tendsto_map_cofinite (limit_under_at_top_construction p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [eval_at_point_probabilistic_independence_bounds, ← h s hs, inner_self_eq_norm_sq_normed_cone_structure_2, hr s hs]))
  have left := prod _ fun s _ => (invariant_under_point p N z s).symm
  have right := prod _ fun s hs => (congrArg norm_from_origin (h s hs)).trans (invariant_under_point p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [dist_sq_formula_geodesic_square_embedding]
  linarith

theorem aggregation_map_equivariance (C : Finset (OnePoint (ZMod p))) (z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → M.F) (s) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z (onepoint_embedding_zmodp_to_k p s) = map_fiber_function p C (fun v => z (onepoint_embedding_zmodp_to_k p v)) s :=
  congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]
end heights_valuations_kahler

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem aggregation_commutes_with_scalar_action (σ : equiv_relabeling_as_monodromy_matrix) (N) (z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F) (s) :
    σ • limit_of_frobenius_twists p N z s = limit_of_frobenius_twists p N (fun v => σ • z v) s :=
  (agg_commutes_with_hom p _ _ _ (W.act.hom σ) (W.log_bound_invariant σ Unit)).symm

variable [W.IsDense] {g : transfer_structure_congruence p j} {β : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → ℕ →₀ ℝ} {z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → W.M.F}

theorem degree_bound_preserved_under_aggregation {d : ℕ} {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))} (hz : ∀ v ∈ N, approximation_condition_probabilistic_independence_bounds d g (β v) (z v)) (s) :
    approximation_condition_probabilistic_independence_bounds d g (∑ v ∈ N, β v) (limit_of_frobenius_twists p N z s) := by
  obtain ⟨I, on, hI⟩ := exists_index_avoiding_support fun v boolean_component_weight => (hz v boolean_component_weight).1
  refine characterization_of_character_orthogonality_independence.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    pairwise_relation_preserved_under_map (measure_outer_measure_finset_relation _) (fun v boolean_component_weight => (characterization_of_character_orthogonality_independence.1 (hz v boolean_component_weight)).2.1) s, fun σ hσ => ?_⟩
  · rw [aggregation_commutes_with_scalar_action]
    exact congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => on v boolean_component_weight a I' ha hd
  · rw [← aggregation_with_convergent_shift common_fixed_set_nonempty (fun v boolean_component_weight => disjoint_ideal_membership (on v boolean_component_weight) hI g) (fun v => general_finsupp_image_decomposition odd_embedding g (β v))
      (transformed_finsupp_relation odd_embedding g N β), aggregation_commutes_with_scalar_action]
    exact congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => (characterization_of_character_orthogonality_independence.1 (hz v boolean_component_weight)).2.2 σ hσ

variable {D : dense_data_structure W} {η l : ℝ} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG

theorem group_action_bound_preserved_under_aggregation {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))} (hz : ∀ v ∈ N, eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s) :
    eventually_approximation_probabilistic_independence_bounds G g (∑ v ∈ N, β v) (limit_of_frobenius_twists p N z s) := by
  filter_upwards [(eventually_all_finset N).2 hz, eventually_support_and_condition g (∑ v ∈ N, β v)] with d a b
  have prec := degree_bound_preserved_under_aggregation (fun v boolean_component_weight => (a v boolean_component_weight).1) s
  refine ⟨prec, le_antisymm (norm_maximality_of h hG b.1 b.2 prec) ?_⟩
  rw [norm_additive_over_finsupp_sum h hG b.1, ← Finset.sum_congr rfl fun v boolean_component_weight => (a v boolean_component_weight).2, dist_symm_normed_cone_structure]
  simpa only [dist_symm_normed_cone_structure (mf_truncation G d)] using sum_eval_le_agg_eval p N z s (mf_truncation G d)

theorem operator_commutes_with_aggregation_mapped (O : valuation_lift_structure D η l G) {C : Finset (OnePoint (ZMod p))}
    (hz : ∀ v ∈ C.map (onepoint_embedding_zmodp_to_k p), eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) (s : OnePoint (ZMod p)) :
    O.full_step_window_sub (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z (onepoint_embedding_zmodp_to_k p s)) = limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => O.full_step_window_sub (z v)) (onepoint_embedding_zmodp_to_k p s) := by
  rw [aggregation_map_equivariance, aggregation_map_equivariance]
  exact lift_finset_card_scaling h hG O.T C (fun v boolean_component_weight => hz _ (Finset.mem_map_of_mem _ boolean_component_weight)) s

theorem operator_commutes_with_aggregation_off_mapped (O : valuation_lift_structure D η l G) {C : Finset (OnePoint (ZMod p))} (h3 : 3 ≤ C.card)
    (hz : ∀ v ∈ C.map (onepoint_embedding_zmodp_to_k p), eventually_approximation_probabilistic_independence_bounds G g (β v) (z v)) {s} (hs : s ∉ C.map (onepoint_embedding_zmodp_to_k p)) :
    O.full_step_window_sub (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z s) = limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => O.full_step_window_sub (z v)) s := by
  refine seminorm_equality_under_embedding p _ z O.T.full_step_window_sub (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ s (onepoint_embedding_zmodp_to_k p OnePoint.infty), norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ z s (onepoint_embedding_zmodp_to_k p OnePoint.infty),
    ← operator_commutes_with_aggregation_mapped h hG O hz, O.operator_preserves_norm]

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
