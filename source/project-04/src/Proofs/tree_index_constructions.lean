module

public import Proofs.core_weighted_index_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev bounded_height_hom_structure (J : Type) (x : ℕ) := J ⊕ bool_prod_fin_succ2 x × J × Bool
abbrev tree_edge (J : Type) (x w : ℕ) := J × (lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w) ⊕ Bool × bounded_height_hom_structure J x
abbrev differential_order (J T : Type) (x w : ℕ) := bool_prod_fin_succ2 x × indexed_product_type J T x w ⊕ Bool × bounded_height_hom_structure J x
abbrev three_way_index_sum_type (J coproduct_type T : Type) (x w : ℕ) := (core_index_type J coproduct_type x w ⊕ tree_edge J x w) ⊕ differential_order J T x w
abbrev option_product_coproduct_index (J : Type) (x : ℕ) := Option (total_rank_sum x) × J ⊕ bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1)
abbrev dimension_parameters (J coproduct_type : Type) (x : ℕ) :=
  (J × (Bool ⊕ coproduct_type) ⊕ J × nested_sum_type_x x) ⊕ bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1) ⊕ Bool × bounded_height_hom_structure J x ⊕ Bool × bounded_height_hom_structure J x

variable {x w D i s u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J coproduct_type T T' : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  (A : conditional_gate_encoding x w) (full_reduction_construction : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

def bool_pair_coefficient_map (c : J → Bool ⊕ coproduct_type → F) (m : J → nested_sum_type_x x → F) (q : Bool × bounded_height_hom_structure J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def bool_pair_y_evaluation (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (q : Bool × bounded_height_hom_structure J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def commutation_relation_equality_condition (z : core_index_type J coproduct_type x w → F) (a : tree_edge J x w → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero ((fun q => a (.inr q)) = bool_pair_coefficient_map (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def commutation_relation_with_lifting (z : core_index_type J coproduct_type x w → F) (a : tree_edge J x w → F) : main_structure_valuation_derivation_bounds_2 :=
  commutation_relation_equality_condition z a * weighted_summable_submodule A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def full_commutation_relation_product (z : three_way_index_sum_type J coproduct_type T x w → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero ((fun q => z (.inr (.inr q))) = bool_pair_y_evaluation fun κ k => z (.inr (.inl (κ, k)))) *
    (commutation_relation_equality_condition (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      embedding_data_embedding_scheme_construction A full_reduction_construction (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def case_split_apply_on_indexed_sum (z : three_way_index_sum_type J coproduct_type T x w → F) (q : option_product_coproduct_index J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => nested_eliminate cylinder_indicator em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def threshold_count (z : three_way_index_sum_type J coproduct_type T x w → F) : option_product_coproduct_index J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  gray_code_list e (Sum.map Prod.fst Prod.fst) (case_split_apply_on_indexed_sum cylinder_indicator em z)
def inject_uniform_coefficient_into_indexed_sum : dimension_parameters J coproduct_type x → three_way_index_sum_type J coproduct_type T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma weight_of_lifted_case_split_decomposes (z : three_way_index_sum_type J coproduct_type T x w → F) : valuation_adic_condition (threshold_count cylinder_indicator em e z) = product_weighted_pair cylinder_indicator em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := extend_weighted_sum_decomposition e _

lemma weight_bool_pair_factorization (c : J → Bool ⊕ coproduct_type → F) (m : J → nested_sum_type_x x → F) (b : Bool) :
    wt (fun j => bool_pair_coefficient_map c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [wt_sum_additivity]; exact congrArg (_ + ·) wt_zero_is_zero_weighted_index_constructions_2
lemma weight_two_tuple_equals_sum_over_trace (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (b : Bool) : wt (fun j => bool_pair_y_evaluation Y (b, j)) = ∑ κ, count_matching_pairs_circuit_complexity_encoding (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [wt_sum_additivity, wt_prod_fubini]
  simp only [bool_pair_y_evaluation, Sum.elim_inl, Sum.elim_inr, wt_zero_is_zero_weighted_index_constructions_2, zero_add]
  simp only [wt, count_matching_pairs_circuit_complexity_encoding, k]

variable {A}
lemma bounded_rank_factorization_under_hypotheses (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : multilinear_identity_predicate A D i p) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J) 0 (fun z : core_index_type J coproduct_type x w → F => valuation_adic_condition (fun j => z (.inl j)) *
      ite_one_zero (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (commutation_relation_with_lifting A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine sum_type_reindex (f' := fun (z : core_index_type J coproduct_type x w → F) v => weighted_summable_submodule A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : core_index_type J coproduct_type x w → F) v => bool_pair_coefficient_map (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (intro_unit fun z => ?_)
  refine (indexed_multilinear_identity h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [bool_independent_t, prod_ite_eq_ite_all, Prod.forall (α := J)]; rfl
  · simp only [weight_bool_pair_factorization]
    exact sum_curry_pair_type fun v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F =>
      ite_one_zero ((fun b => wt fun j => v j (bool_injection b) * z (.inl (j, .inl (.inl false)))) = k) * weighted_summable_submodule A _ _ _ v

lemma multilinear_map_extension_bound (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_extension_property_weighted_index_constructions full_reduction_construction D (i + 1) p u m) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m)
      (fun z : (core_index_type J coproduct_type x w → F) × (tree_edge J x w → F) => commutation_relation_with_lifting A z.1 z.2)
      (fun z a => full_commutation_relation_product A full_reduction_construction (Sum.elim (Sum.elim z.1 z.2) a) * valuation_adic_condition (threshold_count cylinder_indicator em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [full_commutation_relation_product, weight_of_lifted_case_split_decomposes, mul_assoc]
  refine sum_type_reindex (f' := fun (z : (core_index_type J coproduct_type x w → F) × (tree_edge J x w → F)) (Y : bool_prod_fin_succ2 x × indexed_product_type J T x w → F) => commutation_relation_equality_condition z.1 z.2 *
    (embedding_data_embedding_scheme_construction A full_reduction_construction (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * product_weighted_pair cylinder_indicator em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => bool_pair_y_evaluation fun κ k => Y (κ, k)) (intro_unit fun z => ?_)
  refine ((mul_bound_weighted_index_constructions (m' := 0) (inductive_step_combined_bound full_reduction_construction cylinder_indicator em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => commutation_relation_equality_condition z.1 z.2)
    (fun _ => (is_sign_type_value.ite_one_zero _).poly_range_in_domain) fun _ => by simpa [commutation_relation_equality_condition] using weight_valuation_le_one _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [weight_two_tuple_equals_sum_over_trace]
  exact sum_curry_pair_type fun Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F => ite_one_zero ((fun b => ∑ κ, count_matching_pairs_circuit_complexity_encoding (Y κ) b) = k) *
    (commutation_relation_equality_condition z.1 z.2 * (embedding_data_embedding_scheme_construction A full_reduction_construction _ _ _ _ _ Y * product_weighted_pair cylinder_indicator em _ _ Y))

lemma function_agreement_on_components_weighted_index_constructions_2 (z z' : three_way_index_sum_type J coproduct_type T x w → F) (h : (fun q => z (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z' (inject_uniform_coefficient_into_indexed_sum q)) :
    (∀ j, threshold_count cylinder_indicator em e z (j, .inl (.inl true)) = threshold_count cylinder_indicator em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
