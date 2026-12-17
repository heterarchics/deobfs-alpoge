module
public import Proofs.submodule_index_structure
public import Proofs.aggregation_bounds
public import Proofs.orthogonal_lift_decomposition
public import Proofs.transvection_swap_ops
import Proofs.teichmuller_lift_props

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds sc_teichmuller_lift
variable {p : ℕ} [Fact p.Prime]

open Classical in
def exceptional_set_three_points (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def choose_element {α : Type} (a b c : α) (v : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : α :=
  if v = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) then a else if v = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) then b else c

theorem ring_hom_preserves_zero_in_zmod : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
theorem ring_hom_preserves_one_in_zmod : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
theorem image_set_is_mapped_exceptional : three_point_finset p = (exceptional_set_three_points p).map (onepoint_embedding_zmodp_to_k p) := by
  classical
  rw [three_point_finset, exceptional_set_three_points, Finset.map_insert, Finset.map_insert, Finset.map_singleton, ring_hom_preserves_zero_in_zmod, ring_hom_preserves_one_in_zmod]
  congr
theorem exceptional_set_cardinality_three : (exceptional_set_three_points p).card = 3 := by
  classical
  rw [exceptional_set_three_points, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem sum_over_exceptional_set {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ three_point_finset p, choose_element a b c v = a + b + c := by
  classical
  rw [three_point_finset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [choose_element]
abbrev lifted_point_value (j : ℕ) (s : OnePoint (ZMod p)) : finsupp_zmod_p p := sc_teichmuller_lift.lifted_element_from_pair (1 : transfer_structure_congruence p j) s

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j} [W.IsDense]

def triple_complementary_flag (O : valuation_lift_structure D η l G) (g : transfer_structure_congruence p j) (γ : ℝ → ℝ≥0) (w : finsupp_zmod_p p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.full_step_window_sub u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (step_update g 1) ⊞₂ w.2.1 • O.G' (step_update g 0)

def integral_data (g : transfer_structure_congruence p j) : Prop := modular_pair_constructions.multiplicative_submultiplicative g {0, 1} = modular_pair_constructions.multiplicative_submultiplicative 1 {0, 1}

variable {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : modular_function_space W (j + 1)}
  {g : transfer_structure_congruence p j}
include h hG

theorem lift_implies_good_condition (hq : O.Lift c γ q) (g : transfer_structure_congruence p j) : triple_complementary_flag O g γ (reduce_mod_p_probabilistic_independence_bounds_2 (step_update g 0), c, 0) (q (lift_to_zmod_p_pow (step_update g 0))) :=
  ⟨scaled_grid_lattice.eval_coeff_nonzero g 0, by simpa using hq.lift_finsupp_single h hG g 0, by
    rw [hq.lift_eval_nonzero h hG (scaled_grid_lattice.eval_coeff_nonzero g 0), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right, add2_comm]⟩
theorem lift_cocycle_evaluation (hq : O.Lift c γ q) (g : transfer_structure_congruence p j) : triple_complementary_flag O g γ (reduce_mod_p_probabilistic_independence_bounds_2 (step_update g 1), 0, c) (q (lift_to_zmod_p_pow (step_update g 1))) :=
  ⟨scaled_grid_lattice.eval_coeff_nonzero g 1, by simpa using hq.lift_finsupp_single h hG g 1, by
    rw [hq.lift_eval_nonzero h hG (scaled_grid_lattice.eval_coeff_nonzero g 1), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right, add2_comm]⟩

theorem valuation_subring_independent_of_g (hg : integral_data g) : V' O g = V' O 1 := by
  rw [V', V', modular_pair_constructions.gprime_join_of_distinct O h hG g zero_ne_one, modular_pair_constructions.gprime_join_of_distinct O h hG 1 zero_ne_one, span_equality_implies_G_equality h hG g 1 _ _ hg]
theorem membership_equiv_under_g (hg : integral_data g) {u : W.M.F} : eventually_approximation_probabilistic_independence_bounds G g (two_point_finsupp_orthogonal_lift_decomposition c) u ↔ eventually_approximation_probabilistic_independence_bounds G 1 (two_point_finsupp_orthogonal_lift_decomposition c) u := by
  rw [two_point_finsupp_orthogonal_lift_decomposition, ← modular_pair_constructions.finsupp_sum_pair_split zero_ne_one]
  exact ⟨modular_pair_constructions.predicate_invariant_under_equiv_modular_pair_constructions h hG hg, modular_pair_constructions.predicate_invariant_under_equiv_modular_pair_constructions h hG hg.symm⟩

theorem lift_cocycle_at_infinity (hq : O.Lift c γ q) (hg : integral_data g) (s) :
    triple_complementary_flag O g γ (lifted_point_value j s, c, c) (map_to_w_mf q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, full_step_window_sub⟩ := lift_decomposition_single_cocycle h hG hq 1 s
  have d := lifted_element_nonzero (1 : transfer_structure_congruence p j) s
  refine ⟨d, (membership_equiv_under_g h hG hg).2 mem, ?_⟩
  rw [full_step_window_sub, ← valuation_subring_independent_of_g h hG hg, (computable_binary_composition_computable_function_closure_5 O h hG g).shift (condition_holds_for_zf O h hG g hq.invariant_extends_to_all_levels d).1]

def t_n_f_definition (O : valuation_lift_structure D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : O.T.N.F :=
  limit_of_frobenius_twists p (three_point_finset p) (fun v => O.Z.F γ (choose_element (lifted_point_value j (0 : ZMod p)) (lifted_point_value j (1 : ZMod p)) (lifted_point_value j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem t_n_f_at_one_point (s : OnePoint (ZMod p)) : t_n_f_definition O γ (onepoint_embedding_zmodp_to_k p s) = finset_sum_zf O γ 1 (exceptional_set_three_points p) s := by
  rw [t_n_f_definition, image_set_is_mapped_exceptional, aggregation_map_equivariance]
  refine sum_congr_left _ s fun v boolean_component_weight => congrArg _ ?_
  simp only [exceptional_set_three_points, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
  rcases boolean_component_weight with rfl | rfl | rfl
  · simp [choose_element, ring_hom_preserves_zero_in_zmod]
  · simp [choose_element, ring_hom_preserves_one_in_zmod]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem to_multilinear_map (hγ : measurable_bdd_above_condition p γ) (hg : integral_data g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ sum_problem_instance_parameters : W.M.F}
    (h₀ : triple_complementary_flag O g γ (lifted_point_value j (0 : ZMod p), a₀, b₀) u₀) (h₁ : triple_complementary_flag O g γ (lifted_point_value j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : triple_complementary_flag O g γ (lifted_point_value j OnePoint.infty, a₂, b₂) sum_problem_instance_parameters) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hs : s ∉ three_point_finset p ∨ ∃ t, onepoint_embedding_zmodp_to_k p t = s) :
    limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters) s ∈ closure_approximable_set G 1 ∧
      O.full_step_window_sub (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters) s) = t_n_f_definition O γ s ⊞₂ e • V' O 1 := by
  have T := computable_binary_composition_computable_function_closure_5 O h hG g
  set d : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → finsupp_zmod_p p := choose_element (lifted_point_value j (0 : ZMod p)) (lifted_point_value j (1 : ZMod p)) (lifted_point_value j OnePoint.infty)
  have all : ∀ v, triple_complementary_flag O g γ (d v, choose_element a₀ a₁ a₂ v, choose_element b₀ b₁ b₂ v) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters v) := fun v => by
    simp only [d, choose_element, one_point_case_split_module_map_teichmuller]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ three_point_finset p) => (all v).2.1
  have eval_with_bound := fun v => condition_holds_for_zf O h hG g hγ (all v).1
  constructor
  · have := group_action_bound_preserved_under_aggregation h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, sum_over_exceptional_set, sum_over_exceptional_set, ha, hb] at this
    exact eventually_approximation_probabilistic_independence_bounds.closure_subset_range ((membership_equiv_under_g h hG hg).1 this)
  have bot : O.full_step_window_sub (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters) s) =
      limit_of_frobenius_twists p (three_point_finset p) (fun v => O.full_step_window_sub (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters v)) s := by
    rw [image_set_is_mapped_exceptional] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [operator_commutes_with_aggregation_off_mapped h hG O exceptional_set_cardinality_three.ge mem hs, operator_commutes_with_aggregation_mapped h hG O mem t]
  rw [bot, congr_valuation_probabilistic_independence_bounds p _ _ _ s fun v _ => (all v).2.2,
    scalar_shift_of_aggregated_point T.teichmuller_orthogonality fun v _ => normed_smul_metric_space.sieve_parameter_conditions.box T.teichmuller_orthogonality (eval_with_bound v).1 (T.keep.smul _),
    scalar_shift_of_aggregated_point T.orthogonality_pair fun v _ => (eval_with_bound v).2, sum_over_exceptional_set, sum_over_exceptional_set, ha, hb, ← valuation_subring_independent_of_g h hG hg,
    ← T.shift (pairwise_relation_preserved_under_map T.teichmuller_orthogonality (fun v _ => (eval_with_bound v).1) s)]
  rfl

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
