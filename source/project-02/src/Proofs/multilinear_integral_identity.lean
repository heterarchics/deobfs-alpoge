module

public import Proofs.dependent_type_abbrevs
public import Proofs.bounded_rank_factorization

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J coproduct_type : Type} [Fintype J] [Fintype coproduct_type] (A : conditional_gate_encoding x w)

def multilinear_identity_predicate (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) : Prop := ∀ (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) t,
  derivation_on_polynomial_ring D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, is_unit_of_is_unit_submodule (boolean_component_spec a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev bool_injection (b : Bool) : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w := .inl (.inl (.inl (.inl b)))
def weighted_summable_submodule (c : J → Bool ⊕ coproduct_type → F) (y : J → index_pair_type_circuit_complexity_encoding x w → F) (t : J → Bool × index_pair_type_circuit_complexity_encoding x w → F) (v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) : nnreal_weighted_index :=
  is_unit_of_is_unit_submodule (mf_truncation c) * (is_unit_of_is_unit_submodule (∀ j, v j = v (swap_pair c j)) *
    ∏ j, jac_times_prod A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma optional_elimination_sum {R : Type} {a : Bool ⊕ R → F} (h : frame_derivative_formula a ≤ 1) (k : Bool → ℕ) :
    ∑ st : optional_bool, is_unit_of_is_unit_submodule ((fun c => if st = some c then 1 else 0) = k) * is_unit_of_is_unit_submodule (boolean_component_spec a st) =
      (is_unit_of_is_unit_submodule ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : nnreal_weighted_index) := by
  obtain ⟨s, hs⟩ : ∃ s : optional_bool, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [frame_derivative_formula, wt_eq_sum_indicator, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, boolean_component_spec a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← prop_to_field_indicator_iff (hs c), indicator_eq_one]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (is_unit_of_is_unit_submodule (_ = s)), sum_ite_eq_right]

lemma bilinear_expansion_identity (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : multilinear_identity_predicate A D i p) (y y' : index_pair_type_circuit_complexity_encoding x w → F) (t t' : Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun _ : Unit => is_unit_of_is_unit_submodule (y = y') * bool_independent_t t * bool_independent_t t')
      (fun _ (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * bool_independent_t t'))
      fun _ v c => if v (bool_injection c) = 1 then 1 else 0 := by
  refine (mul_bound_weighted_index_constructions (m' := 0) (subexponential_growth_ultrafilter_limit_independence.multiset_nil fun _ : Unit => h2 (cond · y' y) t) (fun _ => bool_independent_t t') (fun _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain)
    fun _ => by simpa [bool_independent_t] using weight_valuation_le_one _).congr (fun _ => by simp only [bool_independent_t, ← prop_to_field_indicator_mul, cond]; ring) fun _ k => ?_
  simp only [eval_poly_sum, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset optional_bool))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (optional_elimination_sum (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma vanishing_integral_identity (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun _ : Unit => bool_independent_t t)
    (fun _ (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) => is_unit_of_is_unit_submodule ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * bool_independent_t t)
    fun _ v c => if v (bool_injection c) = 1 then 1 else 0 := by
  refine ((subexponential_growth_ultrafilter_limit_independence.const (f := fun _ : Unit => bool_independent_t t) (m := 0) (fun _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain)
    fun _ => by simpa [bool_independent_t] using weight_valuation_le_one _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (is_unit_of_is_unit_submodule (_ = (0 : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F))), sum_ite_eq_right]
  simp

lemma indexed_multilinear_identity (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : multilinear_identity_predicate A D i p) (c : J → Bool ⊕ coproduct_type → F) (y : J → index_pair_type_circuit_complexity_encoding x w → F)
    (t : J → Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    subexponential_growth_ultrafilter_limit_independence D i p (card J) 0 (fun _ : Unit => is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ i j, compatible_pair_circuit_complexity_encoding c i j → ∀ k, y i k = y j k) * ∏ j, bool_independent_t (t j))
      (fun _ => weighted_summable_submodule A c y t) fun _ v b => wt fun j => v j (bool_injection b) * c j (.inl false) := by
  by_cases frame_derivative_formula : mf_truncation c
  swap
  · exact zero_functions (fun _ => by simp [frame_derivative_formula]) fun _ _ => by simp [weighted_summable_submodule, frame_derivative_formula]
  have h := involution_exists c frame_derivative_formula
  let f := fun j (v : lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) => jac_times_prod A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => is_unit_of_is_unit_submodule (c j (.inl true) = 1 → ∀ k, y j k = y (swap_pair c j) k) * bool_independent_t (t j)
  have one : ∀ j : {j // homogeneous_eval_membership_relation c j}, subexponential_growth_ultrafilter_limit_independence D i p 1 0 (fun _ : Unit => g j * if swap_pair c j = j then 1 else g (swap_pair c j))
      (fun _ v => f j v * if swap_pair c j = j then 1 else f (swap_pair c j) v)
      fun _ v b => if v (bool_injection b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : swap_pair c j = j
    · simpa only [f, g, jac_times_prod, n, fixed_point_not_one h n, ite_true, ite_false, mul_one, false_imp_iff, prop_to_field_indicator_true, one_mul]
        using vanishing_integral_identity (t j)
    · have k := non_fixed_point_values h n a
      refine (bilinear_expansion_identity h0 h1 h2 (y j) (y (swap_pair c j)) (t j) (t (swap_pair c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (swap_pair c j) <;> simp [e]
      · simp only [f, jac_times_prod, n, k, ite_true, ite_false]
  refine n_replace (n := fun _ v b => ∑ j : {j // homogeneous_eval_membership_relation c j}, if v j (bool_injection b) = 1 then 1 else 0)
    (((subexponential_growth_ultrafilter_limit_independence.finprod_2 one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [prop_to_field_indicator_iff (and_iff_right frame_derivative_formula), equivalence_via_pi_map_for_c h, ← prod_ite_eq_ite_all, ← prod_mul_distrib, prod_pair (involution_properties_weighted_index_constructions_2 h)]
  · simp only [weighted_summable_submodule, frame_derivative_formula, prop_to_field_indicator_true, one_mul]
    exact involution_sum_restriction (involution_properties_weighted_index_constructions_2 h) (fun v : {j // homogeneous_eval_membership_relation c j} → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F =>
      is_unit_of_is_unit_submodule ((fun b => ∑ j, if v j (bool_injection b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (support_function_set h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (homogeneous_eval_membership_relation c)) (by simp) fun j => if v j (bool_injection b) = 1 then 1 else 0, sum_filter,
      wt_eq_sum_indicator]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (bool_injection b) = 1
    · have := not_not.1 fun o => not_one_iff_zero.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, homogeneous_eval_membership_relation, this]
    · simp [not_one_iff_zero.1 a]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
