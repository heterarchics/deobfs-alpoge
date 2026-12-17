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

abbrev weight_support_and_adic_conditions (J : Type) (x : ℕ) := J ⊕ bool_prod_fin_succ2 x × J × Bool
abbrev tree_edge (J : Type) (x w : ℕ) := J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) ⊕ Bool × weight_support_and_adic_conditions J x
abbrev differential_order (J T : Type) (x w : ℕ) := bool_prod_fin_succ2 x × indexed_product_type J T x w ⊕ Bool × weight_support_and_adic_conditions J x
abbrev three_way_index_sum_type (J coproduct_type T : Type) (x w : ℕ) := (core_index_type J coproduct_type x w ⊕ tree_edge J x w) ⊕ differential_order J T x w
abbrev option_product_coproduct_index (J : Type) (x : ℕ) := Option (total_rank_sum x) × J ⊕ bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1)
abbrev is_norm_on_R2 (J coproduct_type : Type) (x : ℕ) :=
  (J × (Bool ⊕ coproduct_type) ⊕ J × nested_sum_type_x x) ⊕ bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1) ⊕ Bool × weight_support_and_adic_conditions J x ⊕ Bool × weight_support_and_adic_conditions J x

variable {x w D i s u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J coproduct_type T T' : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  (A : conditional_gate_encoding x w) (good_point_analytic_differentiability : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

def bool_pair_coefficient_map (c : J → Bool ⊕ coproduct_type → F) (m : J → nested_sum_type_x x → F) (q : Bool × weight_support_and_adic_conditions J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def bool_pair_y_evaluation (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (q : Bool × weight_support_and_adic_conditions J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def commutation_relation_equality_condition (z : core_index_type J coproduct_type x w → F) (a : tree_edge J x w → F) : valuation_and_derivative_properties :=
  of_submodule ((fun q => a (.inr q)) = bool_pair_coefficient_map (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def commutation_relation_with_lifting (z : core_index_type J coproduct_type x w → F) (a : tree_edge J x w → F) : valuation_and_derivative_properties :=
  commutation_relation_equality_condition z a * product_term_definition A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def full_commutation_relation_product (z : three_way_index_sum_type J coproduct_type T x w → F) : valuation_and_derivative_properties :=
  of_submodule ((fun q => z (.inr (.inr q))) = bool_pair_y_evaluation fun κ k => z (.inr (.inl (κ, k)))) *
    (commutation_relation_equality_condition (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      embedding_data_embedding_scheme_construction A good_point_analytic_differentiability (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def case_split_apply_on_indexed_sum (z : three_way_index_sum_type J coproduct_type T x w → F) (q : option_product_coproduct_index J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => extended_field_element cylinder_indicator em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def eval_S (z : three_way_index_sum_type J coproduct_type T x w → F) : option_product_coproduct_index J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  gray_code_list e (Sum.map Prod.fst Prod.fst) (case_split_apply_on_indexed_sum cylinder_indicator em z)
def inject_uniform_coefficient_into_indexed_sum : is_norm_on_R2 J coproduct_type x → three_way_index_sum_type J coproduct_type T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma coproduct_map_decomposition_weighted_index_constructions (z : three_way_index_sum_type J coproduct_type T x w → F) : well_typed_assignment (eval_S cylinder_indicator em e z) = vanishing_condition_conditional_gate_encoding cylinder_indicator em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) :=
  multilinear_map_split_product e (case_split_apply_on_indexed_sum cylinder_indicator em z)

lemma wt_split_bool_sum (c : J → Bool ⊕ coproduct_type → F) (m : J → nested_sum_type_x x → F) (b : Bool) :
    wt (fun j => bool_pair_coefficient_map c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [wt_sum_additivity]
  exact (congrArg _ wt_zero_is_zero_weighted_index_constructions_3).trans (add_zero _)
private lemma mul_eq_one_iff_both_one {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma bool_weight_sum_decomposition (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (b : Bool) : wt (fun j => bool_pair_y_evaluation Y (b, j)) = ∑ κ, count_matching_bool_pairs (Y κ) b := by
  rw [wt_sum_additivity, show (fun j => bool_pair_y_evaluation Y (b, Sum.inl j)) = fun _ => 0 from rfl, wt_zero_is_zero_weighted_index_constructions_3, zero_add, wt_prod_fubini]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [wt, count_matching_bool_pairs, bool_pair_y_evaluation, Sum.elim_inr, mul_eq_one_iff_both_one]

variable {A}
lemma base_case_weighted_index_constructions (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : polynomial_identity_condition A D i p) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J) 0 (fun z : core_index_type J coproduct_type x w → F => well_typed_assignment (fun j => z (.inl j)) *
      of_submodule (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (commutation_relation_with_lifting A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine relation_sum_type_decomposition (f' := fun (z : core_index_type J coproduct_type x w → F) (a : J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) → F) => product_term_definition A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (j, k))
    (g := fun (z : core_index_type J coproduct_type x w → F) (a : J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) → F) => bool_pair_coefficient_map (fun j k => z (.inl (j, .inl k))) fun j k => a (j, .inl (.inl k))) ?_
  refine relation_pointwise_lift fun z => ?_
  refine (multi_index_counting_bound h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [bool_independent_t, indicator_prod_eq_forall]
    congr 1
    exact prop_to_field_indicator_iff ⟨fun h j k => h (j, k), fun h q => h q.1 q.2⟩
  · simp only [wt_split_bool_sum]
    exact sum_curry_pair_type fun v => of_submodule ((fun b => wt fun j => v j (bool_injection b) * z (.inl (j, .inl (.inl false)))) = k) *
      product_term_definition A _ _ _ v

lemma inductive_step_weighted_index_constructions (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_complexity_condition_weighted_index_constructions good_point_analytic_differentiability D (i + 1) p u m) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m)
      (fun z : (core_index_type J coproduct_type x w → F) × (tree_edge J x w → F) => commutation_relation_with_lifting A z.1 z.2)
      (fun z a => full_commutation_relation_product A good_point_analytic_differentiability (Sum.elim (Sum.elim z.1 z.2) a) * well_typed_assignment (eval_S cylinder_indicator em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [full_commutation_relation_product, coproduct_map_decomposition_weighted_index_constructions, mul_assoc]
  refine relation_sum_type_decomposition (f' := fun (z : (core_index_type J coproduct_type x w → F) × (tree_edge J x w → F)) (a : bool_prod_fin_succ2 x × indexed_product_type J T x w → F) => commutation_relation_equality_condition z.1 z.2 *
    (embedding_data_embedding_scheme_construction A good_point_analytic_differentiability (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => a (κ, k)) *
      vanishing_condition_conditional_gate_encoding cylinder_indicator em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k))) fun κ k => a (κ, k)))
    (g := fun (_ : (core_index_type J coproduct_type x w → F) × (tree_edge J x w → F)) (a : bool_prod_fin_succ2 x × indexed_product_type J T x w → F) => bool_pair_y_evaluation fun κ k => a (κ, k)) ?_
  refine relation_pointwise_lift fun z => ?_
  have h := relation_scalar_multiply (m' := 0) (inductive_step_bound_combined good_point_analytic_differentiability cylinder_indicator em (c := fun j k => z.1 (.inl (j, .inl k)))
    (y := fun j k => z.1 (.inl (j, .inr k))) (t := fun j q => z.1 (.inr (q.1, j, q.2))) h1 hA h3
    fun j k => z.2 (.inl (j, k))) (fun _ => commutation_relation_equality_condition z.1 z.2) (fun _ => is_sign_type_value.bounded_complexity_in_range (is_sign_type_value.of_submodule _))
    fun _ => (unit_norm_leq_one _).trans (by norm_num)
  refine (h.mono le_rfl (zero_add _).le).congr (fun _ => rfl) fun _ k => ?_
  simp only [bool_weight_sum_decomposition]
  exact sum_curry_pair_type fun Y => of_submodule ((fun b => ∑ κ, count_matching_bool_pairs (Y κ) b) = k) * (commutation_relation_equality_condition z.1 z.2 *
    (embedding_data_embedding_scheme_construction A good_point_analytic_differentiability _ _ _ _ _ Y * vanishing_condition_conditional_gate_encoding cylinder_indicator em _ _ Y))

lemma function_agreement_on_components_weighted_index_constructions_3 (z z' : three_way_index_sum_type J coproduct_type T x w → F) (h : (fun q => z (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z' (inject_uniform_coefficient_into_indexed_sum q)) :
    (∀ j, eval_S cylinder_indicator em e z (j, .inl (.inl true)) = eval_S cylinder_indicator em e z' (j, .inl (.inl true))) ∧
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
