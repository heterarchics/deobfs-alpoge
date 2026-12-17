module
public import Proofs.weighted_index_constructions

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev filtration_structure_filtration_weight_decomposition (J : Type) (x : ℕ) := J ⊕ decomposition_data_weight_decomposition_proximity x × J × Bool
abbrev tree_edge (J : Type) (x w : ℕ) := J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) ⊕ Bool × filtration_structure_filtration_weight_decomposition J x
abbrev differential_order (J T : Type) (x w : ℕ) := decomposition_data_weight_decomposition_proximity x × indexed_product_type J T x w ⊕ Bool × filtration_structure_filtration_weight_decomposition J x
abbrev three_way_index_sum_type (J hensel_lift_structure T : Type) (x w : ℕ) := (core_index_type J hensel_lift_structure x w ⊕ tree_edge J x w) ⊕ differential_order J T x w
abbrev flat_up_to_order (J : Type) (x : ℕ) := Option (is_real_vector x) × J ⊕ decomposition_data_weight_decomposition_proximity x × J × index_type_circuit_complexity_encoding_2 (x + 1)
abbrev seminorm_structure (J hensel_lift_structure : Type) (x : ℕ) :=
  (J × (Bool ⊕ hensel_lift_structure) ⊕ J × structure_special_element_closure_congruence x) ⊕ decomposition_data_weight_decomposition_proximity x × J × index_type_circuit_complexity_encoding_2 (x + 1) ⊕ Bool × filtration_structure_filtration_weight_decomposition J x ⊕ Bool × filtration_structure_filtration_weight_decomposition J x

variable {x w D i s u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J hensel_lift_structure T T' : Type} [Fintype J] [Fintype hensel_lift_structure] [Fintype T] [Fintype T']
  (A : conditional_gate_encoding x w) (good_point_structure_analytic_rigidity_jet_transfer : dependent_function_type J hensel_lift_structure T x w) (etale_and_subring : hensel_lift_structure ↪ T) (em : structure_special_element_closure_congruence x ↪ Fin w) (e : (Option (is_real_vector x) ⊕ decomposition_data_weight_decomposition_proximity x) ⊕ T ↪ T')

def compose_inl_eq_pi (c : J → Bool ⊕ hensel_lift_structure → F) (m : J → structure_special_element_closure_congruence x → F) (q : Bool × filtration_structure_filtration_weight_decomposition J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def bool_pair_y_evaluation (Y : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F) (q : Bool × filtration_structure_filtration_weight_decomposition J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def commutation_relation_equality_condition (z : core_index_type J hensel_lift_structure x w → F) (a : tree_edge J x w → F) : p_adic_condition :=
  lift_equiv ((fun q => a (.inr q)) = compose_inl_eq_pi (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def combined_map_def (z : core_index_type J hensel_lift_structure x w → F) (a : tree_edge J x w → F) : p_adic_condition :=
  commutation_relation_equality_condition z a * solve_linear_system A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def bracket_scaled (z : three_way_index_sum_type J hensel_lift_structure T x w → F) : p_adic_condition :=
  lift_equiv ((fun q => z (.inr (.inr q))) = bool_pair_y_evaluation fun κ k => z (.inr (.inl (κ, k)))) *
    (commutation_relation_equality_condition (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      embedding_data_embedding_scheme_construction A good_point_structure_analytic_rigidity_jet_transfer (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def case_split_apply_on_indexed_sum (z : three_way_index_sum_type J hensel_lift_structure T x w → F) (q : flat_up_to_order J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => ratio_of_values_A1 etale_and_subring em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def threshold_count (z : three_way_index_sum_type J hensel_lift_structure T x w → F) : flat_up_to_order J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  gray_code_list e (Sum.map Prod.fst Prod.fst) (case_split_apply_on_indexed_sum etale_and_subring em z)
def inject_uniform_coefficient_into_indexed_sum : seminorm_structure J hensel_lift_structure x → three_way_index_sum_type J hensel_lift_structure T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma coproduct_map_decomposition_weighted_index_constructions (z : three_way_index_sum_type J hensel_lift_structure T x w → F) : e7_structure (threshold_count etale_and_subring em e z) = vanishing_condition_conditional_gate_encoding etale_and_subring em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) :=
  multilinear_map_split_product e (case_split_apply_on_indexed_sum etale_and_subring em z)

lemma wt_split_bool_sum (c : J → Bool ⊕ hensel_lift_structure → F) (m : J → structure_special_element_closure_congruence x → F) (b : Bool) :
    wt (fun j => compose_inl_eq_pi c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [wt_eq_sum_mul]
  exact (congrArg _ zero_polynomial_root_height_bounds_3).trans (add_zero _)
private lemma mul_eq_one_iff_both_one {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma bool_weight_sum_decomposition (Y : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F) (b : Bool) : wt (fun j => bool_pair_y_evaluation Y (b, j)) = ∑ κ, count_matching_bool_pairs (Y κ) b := by
  rw [wt_eq_sum_mul, show (fun j => bool_pair_y_evaluation Y (b, Sum.inl j)) = fun _ => 0 from rfl, zero_polynomial_root_height_bounds_3, zero_add, wt_prod_fubini]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [wt, count_matching_bool_pairs, bool_pair_y_evaluation, Sum.elim_inr, mul_eq_one_iff_both_one]

variable {A}
lemma base_case_weighted_index_constructions (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : polynomial_identity_condition A D i p) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J) 0 (fun z : core_index_type J hensel_lift_structure x w → F => e7_structure (fun j => z (.inl j)) *
      lift_equiv (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (combined_map_def A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine relation_sum_type_decomposition (f' := fun (z : core_index_type J hensel_lift_structure x w → F) (a : J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) → F) => solve_linear_system A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (j, k))
    (g := fun (z : core_index_type J hensel_lift_structure x w → F) (a : J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) → F) => compose_inl_eq_pi (fun j k => z (.inl (j, .inl k))) fun j k => a (j, .inl (.inl k))) ?_
  refine relation_pointwise_lift fun z => ?_
  refine (one_is_in_ideal h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [approximation_scheme_axioms, indicator_prod_eq_forall]
    congr 1
    exact prop_to_field_indicator_iff ⟨fun h j k => h (j, k), fun h q => h q.1 q.2⟩
  · simp only [wt_split_bool_sum]
    exact sum_curry_pair_type fun v => lift_equiv ((fun b => wt fun j => v j (sigma_w_bound b) * z (.inl (j, .inl (.inl false)))) = k) *
      solve_linear_system A _ _ _ v

lemma inductive_step_weighted_index_constructions (h1 : nonzero_eval_subtype A) (hA : ∀ b y, central_idempotent_structure i (i + 1) (A b y) ∧ p_adic_norm_formula D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_complexity_condition_weighted_index_constructions good_point_structure_analytic_rigidity_jet_transfer D (i + 1) p u m) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (decomposition_data_weight_decomposition_proximity x) * u) (card J * (2 * s) + card (decomposition_data_weight_decomposition_proximity x) * m)
      (fun z : (core_index_type J hensel_lift_structure x w → F) × (tree_edge J x w → F) => combined_map_def A z.1 z.2)
      (fun z a => bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim z.1 z.2) a) * e7_structure (threshold_count etale_and_subring em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [bracket_scaled, coproduct_map_decomposition_weighted_index_constructions, mul_assoc]
  refine relation_sum_type_decomposition (f' := fun (z : (core_index_type J hensel_lift_structure x w → F) × (tree_edge J x w → F)) (a : decomposition_data_weight_decomposition_proximity x × indexed_product_type J T x w → F) => commutation_relation_equality_condition z.1 z.2 *
    (embedding_data_embedding_scheme_construction A good_point_structure_analytic_rigidity_jet_transfer (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => a (κ, k)) *
      vanishing_condition_conditional_gate_encoding etale_and_subring em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k))) fun κ k => a (κ, k)))
    (g := fun (_ : (core_index_type J hensel_lift_structure x w → F) × (tree_edge J x w → F)) (a : decomposition_data_weight_decomposition_proximity x × indexed_product_type J T x w → F) => bool_pair_y_evaluation fun κ k => a (κ, k)) ?_
  refine relation_pointwise_lift fun z => ?_
  have h := relation_scalar_multiply (m' := 0) (exp_le_two_pow good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em (c := fun j k => z.1 (.inl (j, .inl k)))
    (y := fun j k => z.1 (.inl (j, .inr k))) (t := fun j q => z.1 (.inr (q.1, j, q.2))) h1 hA h3
    fun j k => z.2 (.inl (j, k))) (fun _ => commutation_relation_equality_condition z.1 z.2) (fun _ => is_sign_type_value.term_soudpy (is_sign_type_value.lift_equiv _))
    fun _ => (unit_norm_leq_one _).trans (by norm_num)
  refine (h.mono le_rfl (zero_add _).le).congr (fun _ => rfl) fun _ k => ?_
  simp only [bool_weight_sum_decomposition]
  exact sum_curry_pair_type fun Y => lift_equiv ((fun b => ∑ κ, count_matching_bool_pairs (Y κ) b) = k) * (commutation_relation_equality_condition z.1 z.2 *
    (embedding_data_embedding_scheme_construction A good_point_structure_analytic_rigidity_jet_transfer _ _ _ _ _ Y * vanishing_condition_conditional_gate_encoding etale_and_subring em _ _ Y))

lemma function_agreement_on_components_weighted_index_constructions_3 (z z' : three_way_index_sum_type J hensel_lift_structure T x w → F) (h : (fun q => z (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z' (inject_uniform_coefficient_into_indexed_sum q)) :
    (∀ j, threshold_count etale_and_subring em e z (j, .inl (.inl true)) = threshold_count etale_and_subring em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have H := congrFun h
  refine ⟨fun j => ?_, fun c j => ⟨H (.inr (.inr (.inl (c, j)))), H (.inr (.inr (.inr (c, j))))⟩⟩
  rcases j with ⟨_ | r, j⟩ | κ
  · exact H (.inl (.inl (j, .inl true)))
  · exact H (.inl (.inr (j, .inl r)))
  · exact H (.inr (.inl κ))

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
