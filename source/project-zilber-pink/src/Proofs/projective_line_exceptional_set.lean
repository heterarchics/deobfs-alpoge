module
public import Proofs.submodule_index_log
public import Proofs.frobenius_sum_decomposition
public import Proofs.gauss_sum_orthogonality_2
public import Proofs.unipotent_transvection_swaps
import Proofs.teichmuller_lift_properties_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds sc_teichmuller_lift
variable {p : ℕ} [Fact p.Prime]

open Classical in
def exceptional_set_three_points (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def one_point_case_split_teichmuller_lift_aggregation {α : Type} (a b c : α) (v : OnePoint (positive_valuation_set p)) : α :=
  if v = ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) then a
  else if v = ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) then b else c

theorem embed_zero_teichmuller_lift_aggregation :
    proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) :=
  congrArg Option.some (map_zero _)

theorem embed_one_teichmuller_lift_aggregation :
    proportional_entries_from (K := positive_valuation_set p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : positive_valuation_set p) : OnePoint (positive_valuation_set p)) :=
  congrArg Option.some (map_one _)

private theorem ring_hom_preserves_infinity : proportional_entries_from (K := positive_valuation_set p) p OnePoint.infty = OnePoint.infty := rfl

theorem projective_line_image : three_point_finset p = (exceptional_set_three_points p).map (proportional_entries_from p) := by
  ext v; simp [three_point_finset, exceptional_set_three_points, embed_zero_teichmuller_lift_aggregation, embed_one_teichmuller_lift_aggregation, ring_hom_preserves_infinity, eq_comm]

theorem projective_line_card : (exceptional_set_three_points p).card = 3 := by simp [exceptional_set_three_points]

theorem sum_over_projective_line_teichmuller_lift_aggregation {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ three_point_finset p, one_point_case_split_teichmuller_lift_aggregation a b c v = a + b + c := by
  simp [three_point_finset, one_point_case_split_teichmuller_lift_aggregation, Finset.sum_insert, add_assoc]

abbrev lifted_point_value (j : ℕ) (s : OnePoint (ZMod p)) : finsupp_zmod_p p := sc_teichmuller_lift.evaluate_group_homomorphism_at_point (1 : transfer_structure_congruence p j) s

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j} [W.IsDense]

def triple_complementary_flag (O : valuation_lift_structure D η l G) (g : transfer_structure_congruence p j) (γ : ℝ → ℝ≥0) (w : finsupp_zmod_p p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.to_onnf_abbrev u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (apply_group_element_at_index g 1) ⊞₂ w.2.1 • O.G' (apply_group_element_at_index g 0)

def integral_data (g : transfer_structure_congruence p j) : Prop := modular_pair_constructions.multiplicative_submultiplicative g {0, 1} = modular_pair_constructions.multiplicative_submultiplicative 1 {0, 1}

variable {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : divisibility_structure W (j + 1)} {g : transfer_structure_congruence p j}
include h hG

theorem lift_eval_at_zero_teichmuller_lift_aggregation (hq : O.Lift c γ q) (g : transfer_structure_congruence p j) :
    triple_complementary_flag O g γ (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 0), c, 0) (q (lift_to_zmod_p_pow (apply_group_element_at_index g 0))) := by
  refine ⟨modular_pair_constructions.endo_coeff_nonzero g 0, by simpa using hq.lift_eval_on_single h hG g 0, ?_⟩
  rw [hq.lift_eval_on_atom h hG (modular_pair_constructions.endo_coeff_nonzero g 0), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right, op_commutativity]

theorem lift_eval_at_one (hq : O.Lift c γ q) (g : transfer_structure_congruence p j) :
    triple_complementary_flag O g γ (reduce_mod_p_probabilistic_independence_bounds_3 (apply_group_element_at_index g 1), 0, c) (q (lift_to_zmod_p_pow (apply_group_element_at_index g 1))) := by
  refine ⟨modular_pair_constructions.endo_coeff_nonzero g 1, by simpa using hq.lift_eval_on_single h hG g 1, ?_⟩
  rw [hq.lift_eval_on_atom h hG (modular_pair_constructions.endo_coeff_nonzero g 1), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right, op_commutativity]

theorem V_prime_independent_of_g (hg : integral_data g) : V' O g = V' O 1 := by
  rw [V', V', modular_pair_constructions.growth_of_distinct_indices O h hG g zero_ne_one, modular_pair_constructions.growth_of_distinct_indices O h hG 1 zero_ne_one,
    span_equality_implies_invariant_equality h hG g 1 _ _ hg]

theorem membership_equiv_under_g (hg : integral_data g) {u : W.M.F} : eventually_approximation_probabilistic_independence_bounds G g (finsupp_single_zero_one c) u ↔ eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_single_zero_one c) u := by
  rw [finsupp_single_zero_one, ← modular_pair_constructions.finset_pair_indicator_decomposition zero_ne_one]
  exact ⟨modular_pair_constructions.relation_transfer_across_spans h hG hg, modular_pair_constructions.relation_transfer_across_spans h hG hg.symm⟩

theorem lift_eval_at_j_plus_one (hq : O.Lift c γ q) (hg : integral_data g) (s) :
    triple_complementary_flag O g γ (lifted_point_value j s, c, c) (scaled_grid_construction q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, to_onnf_abbrev⟩ := lift_decomposition_zero_param h hG hq 1 s
  refine ⟨group_homomorphism_evaluation_nonzero 1 s, (membership_equiv_under_g h hG hg).2 mem, ?_⟩
  rw [to_onnf_abbrev, ← V_prime_independent_of_g h hG hg]
  exact (iterate_R_ge_two O h hG g).shift (admissibility_of_Z_F O h hG g hq.is_orthogonal_to_span_generalized (group_homomorphism_evaluation_nonzero 1 s)).1 c

def tnf_from_lift (O : valuation_lift_structure D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (positive_valuation_set p)) : O.T.N.F :=
  limit_of_frobenius_twists p (three_point_finset p)
    (fun v => O.Z.F γ (one_point_case_split_teichmuller_lift_aggregation (lifted_point_value j (0 : ZMod p)) (lifted_point_value j (1 : ZMod p)) (lifted_point_value j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem tnf_eq (s : OnePoint (ZMod p)) : tnf_from_lift O γ (proportional_entries_from p s) = Z_F_family O γ 1 (exceptional_set_three_points p) s := by
  rw [tnf_from_lift, projective_line_image, sum_index_reindexing]
  refine sum_map_congruence _ s fun v boolean_component_weight => ?_
  simp only [exceptional_set_three_points, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
  rcases boolean_component_weight with rfl | rfl | rfl <;> simp [one_point_case_split_teichmuller_lift_aggregation, embed_zero_teichmuller_lift_aggregation, embed_one_teichmuller_lift_aggregation, ring_hom_preserves_infinity]

theorem base_structure_exists (hγ : measurable_bdd_above_on_Ico p γ) (hg : integral_data g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ sum_problem_instance_parameters : W.M.F}
    (h₀ : triple_complementary_flag O g γ (lifted_point_value j (0 : ZMod p), a₀, b₀) u₀) (h₁ : triple_complementary_flag O g γ (lifted_point_value j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : triple_complementary_flag O g γ (lifted_point_value j OnePoint.infty, a₂, b₂) sum_problem_instance_parameters) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (positive_valuation_set p)} (hs : s ∉ three_point_finset p ∨ ∃ t, proportional_entries_from p t = s) :
    limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters) s ∈ closure_approximable_set G 1 ∧
      O.to_onnf_abbrev (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters) s) = tnf_from_lift O γ s ⊞₂ e • V' O 1 := by
  have T := iterate_R_ge_two O h hG g
  have coeff_matrix_eigenvector_relation : ∀ v ∈ three_point_finset p, triple_complementary_flag O g γ (one_point_case_split_teichmuller_lift_aggregation (lifted_point_value j (0 : ZMod p)) (lifted_point_value j (1 : ZMod p))
      (lifted_point_value j OnePoint.infty) v, one_point_case_split_teichmuller_lift_aggregation a₀ a₁ a₂ v, one_point_case_split_teichmuller_lift_aggregation b₀ b₁ b₂ v) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters v) := by
    simp only [three_point_finset, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [one_point_case_split_teichmuller_lift_aggregation, one_point_case_split_module_map_teichmuller]
  have local_system_index_fintype := fun v boolean_component_weight => admissibility_of_Z_F O h hG g hγ (coeff_matrix_eigenvector_relation v boolean_component_weight).1
  have hz : ∀ v ∈ three_point_finset p, eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single 0 ((one_point_case_split_teichmuller_lift_aggregation a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((one_point_case_split_teichmuller_lift_aggregation b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (one_point_case_split_module_map_teichmuller u₀ u₁ sum_problem_instance_parameters v) :=
    fun v boolean_component_weight => (coeff_matrix_eigenvector_relation v boolean_component_weight).2.1
  have sum := sum_preserves_group_condition h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, sum_over_projective_line_teichmuller_lift_aggregation, sum_over_projective_line_teichmuller_lift_aggregation, ha, hb] at sum
  refine ⟨eventually_approximation_probabilistic_independence_bounds.closure_subset_2 ((membership_equiv_under_g h hG hg).1 sum), ?_⟩
  rw [projective_line_image] at hz hs
  rw [projective_line_image,
    hs.elim (operator_commutes_with_sum_off_support h hG O projective_line_card.ge hz) fun ⟨t, e⟩ => e ▸ operator_commutes_with_sum_on_points h hG O hz t,
    ← projective_line_image, sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => (coeff_matrix_eigenvector_relation v boolean_component_weight).2.2,
    scalar_shift_of_aggregated_point T.teichmuller_orthogonality (fun v boolean_component_weight => .box T.teichmuller_orthogonality (local_system_index_fintype v boolean_component_weight).1 (T.keep.smul _)),
    scalar_shift_of_aggregated_point T.orthogonality_pair (fun v boolean_component_weight => (local_system_index_fintype v boolean_component_weight).2), sum_over_projective_line_teichmuller_lift_aggregation, sum_over_projective_line_teichmuller_lift_aggregation, ha, hb, ← V_prime_independent_of_g h hG hg]
  exact (T.shift (pairing_vanishes_on_sum T.teichmuller_orthogonality (fun v boolean_component_weight => (local_system_index_fintype v boolean_component_weight).1) s) e).symm

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
