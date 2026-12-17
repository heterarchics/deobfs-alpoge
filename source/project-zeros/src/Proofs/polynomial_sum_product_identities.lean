module

public import Proofs.dependent_type_abbreviations
public import Proofs.bounded_rank_factorization
import Proofs.masking_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J coproduct_type : Type} [Fintype J] [Fintype coproduct_type] (A : conditional_gate_encoding x w)

def polynomial_identity_condition (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) : Prop := ∀ (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) t,
  smoothness_data_structure D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, of_submodule (boolean_component_spec a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev bool_injection (b : Bool) : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w := .inl (.inl (.inl (.inl b)))
def product_term_definition (c : J → Bool ⊕ coproduct_type → F) (y : J → index_pair_type_circuit_complexity_encoding x w → F) (t : J → Bool × index_pair_type_circuit_complexity_encoding x w → F)
    (v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) : valuation_and_derivative_properties :=
  of_submodule (mf_truncation c) * (of_submodule (∀ j, v j = v (swap_pair c j)) *
    ∏ j, transform_state A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sum_indicator_lemma {R : Type} {a : Bool ⊕ R → F} (h : boolean_component_weight a ≤ 1) (k : Bool → ℕ) :
    ∑ st : optional_bool, of_submodule ((fun c => if st = some c then 1 else 0) = k) * of_submodule (boolean_component_spec a st) =
      (of_submodule ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : valuation_and_derivative_properties) := by
  obtain ⟨s, hs⟩ := transcendence_height_bounds.unique_minimizer_exists (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, boolean_component_spec a st ↔ st = s := hs
  simp only [hs', mul_comm _ (of_submodule (_ = s)), indicator_delta_right, (hs' s).2 rfl _, indicator_prop_eq_one_iff]

lemma polynomial_equality_lemma (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : polynomial_identity_condition A D i p) (y y' : index_pair_type_circuit_complexity_encoding x w → F)
    (t t' : Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun _ : Unit => of_submodule (y = y') * bool_independent_t t * bool_independent_t t')
      (fun _ (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          bool_independent_t t'))
      fun _ v c => if v (bool_injection c) = 1 then 1 else 0 := by
  refine (relation_scalar_multiply (m' := 0) (subexponential_growth_ultrafilter_limit_independence.stab_one fun _ => h2 (fun b => cond b y' y) t) (fun _ => bool_independent_t t')
    (fun _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range) fun _ => (unit_norm_leq_one _).trans (by simp)).congr
    (fun _ => by simp only [← prop_to_field_indicator_mul, cond_false, cond_true, bool_independent_t]; ring) fun _ k => ?_
  conv_lhs => rw [sum_sum_elim_split, sum_sum_elim_split, sum_sum_elim_split]
  simp only [bool_injection, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset optional_bool))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : boolean_component_weight a ≤ 1
  · erw [← sum_indicator_lemma ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma single_index_counting_bound (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun _ : Unit => bool_independent_t t)
    (fun _ (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) =>
      of_submodule ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * bool_independent_t t)
    fun _ v c => if v (bool_injection c) = 1 then 1 else 0 := by
  have z (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := lie_ideal_dimension_bounds x w) (β := approx_condition_A x w)]
  refine ((subexponential_growth_ultrafilter_limit_independence.const (f := fun _ : Unit => bool_independent_t t) (m := 0) (fun _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range)
    fun _ => (unit_norm_leq_one _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [prop_to_field_indicator_iff (z _), mul_left_comm _ (of_submodule (_ = (0 : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F))), indicator_delta_right]
  simp [bool_injection]

lemma multi_index_counting_bound (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : polynomial_identity_condition A D i p) (c : J → Bool ⊕ coproduct_type → F)
    (y : J → index_pair_type_circuit_complexity_encoding x w → F) (t : J → Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J) 0
      (fun _ : Unit => of_submodule (mf_truncation c ∧ ∀ i j, compatible_pair_circuit_complexity_encoding c i j → ∀ k, y i k = y j k) * ∏ j, bool_independent_t (t j))
      (fun _ => product_term_definition A c y t) fun _ v b => wt fun j => v j (bool_injection b) * c j (.inl false) := by
  by_cases hV : mf_truncation c
  swap
  · exact relation_zero_functions (fun _ => by simp [hV]) fun _ _ => by simp [product_term_definition, hV]
  have hπ := involution_from_condition c hV
  have pair (j : {j // homogeneous_eval_membership_relation c j}) : subexponential_growth_ultrafilter_limit_independence D i p 1 0
      (fun _ : Unit => if swap_pair c j = j then bool_independent_t (t j) else
        of_submodule (y j = y (swap_pair c j)) * bool_independent_t (t j) * bool_independent_t (t (swap_pair c j)))
      (fun _ (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) =>
        transform_state A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if swap_pair c j = j then 1 else transform_state A (c (swap_pair c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (swap_pair c j)) (t (swap_pair c j)))
      fun _ v b => if v (bool_injection b) = 1 then 1 else 0 := by
    by_cases n : swap_pair c j = j
    · exact (single_index_counting_bound (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [transform_state, n, involution_fixed_point_nonunit hπ n]
    · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := involution_nonfixed_value_pattern hπ n j.2
      exact (polynomial_equality_lemma h0 h1 h2 (y j) (y (swap_pair c j)) (t j) (t (swap_pair c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [transform_state, n, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q]
  refine relation_n_extension (n := fun _ v b => ∑ j : {j // homogeneous_eval_membership_relation c j}, if v j (bool_injection b) = 1 then 1 else 0)
    (((subexponential_growth_ultrafilter_limit_independence.prod_finite pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [prop_to_field_indicator_iff (and_iff_right hV), prop_to_field_indicator_iff (invariance_via_pi_restriction hπ y), ← indicator_prod_eq_forall, ← prod_mul_distrib,
      prod_pair (involution_properties_weighted_index_constructions_3 hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : swap_pair c j = j
    · simp [n, involution_fixed_point_nonunit hπ n]
    · obtain ⟨a1, -, a3, -⟩ := involution_nonfixed_value_pattern hπ n j.2
      have e k : y (swap_pair c j) k = y j k ↔ y j k = y (swap_pair c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, prop_to_field_indicator_mul, and_self, mul_assoc]
  · simp only [product_term_definition, positive_eq_one hV, one_mul]
    exact involution_product_reindexing (involution_properties_weighted_index_constructions_3 hπ) (fun (u : _ → _ → F) =>
        of_submodule ((fun b => ∑ j, if u j (bool_injection b) = 1 then 1 else 0) = k))
      fun j v => transform_state A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold product_term_definition at hF
    rw [wt_eq_count_ones, ← sum_subtype (univ.filter (homogeneous_eval_membership_relation c)) (by simp)
      fun j => if v j (bool_injection b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (support_function_set h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases binary_field_element_circuit_complexity_encoding_3 (v j (bool_injection b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases binary_field_element_circuit_complexity_encoding_3 (c j (.inl false)) with r | r <;> simp [e, r, homogeneous_eval_membership_relation, act]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
