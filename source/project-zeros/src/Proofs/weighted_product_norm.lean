module

public import Proofs.polynomial_sum_product_identities
import Proofs.sum_type_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J coproduct_type T : Type} [Fintype J] [Fintype coproduct_type] [Fintype T]
  (A : conditional_gate_encoding x w) (good_point_analytic_differentiability : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (c : J → Bool ⊕ coproduct_type → F)
  (y : J → index_pair_type_circuit_complexity_encoding x w → F) (t : J → Bool × index_pair_type_circuit_complexity_encoding x w → F)

def product_over_j (u : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) : valuation_and_derivative_properties := ∏ j, transform_state A (c j) (u j) (σ j) (y j) (t j)
def embedding_data_embedding_scheme_construction (u : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) : valuation_and_derivative_properties :=
  product_over_j A c y t u σ * ∏ κ, application good_point_analytic_differentiability c (fun j k => u j (.inl k)) σ κ (Y κ)
def vanishing_condition_conditional_gate_encoding (u : J → lie_ideal_dimension_bounds x w → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) : valuation_and_derivative_properties :=
  (∏ o, well_typed_assignment (extended_field_element cylinder_indicator em c u o)) * ∏ κ, well_typed_assignment (Y κ)
def bounded_complexity_condition_weighted_index_constructions (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F),
  mf_truncation (fun j k => c (j, k)) → subexponential_growth_ultrafilter_limit_independence D i p u m
    (fun z : J × index_pair_type_circuit_complexity_encoding κ w → F =>
      of_submodule (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => good_point_analytic_differentiability κ (Sum.elim (Sum.elim c z) y) * well_typed_assignment y) fun _ y => count_matching_bool_pairs y

variable {A c y t}
lemma nonvanishing_implies_support_constraints (h1 : nonzero_eval_subtype A) {u σ} (h : product_over_j A c y t u σ ≠ 0) (j : J) :
    activation_weight_constraint (c j (.inl true)) (fun k => u j (.inl k)) ∧
    (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  support_function_set h1 fun e => h (prod_eq_zero (mem_univ j) e)

lemma factorization_identity_with_extra_factor (h1 : nonzero_eval_subtype A) (u σ Y) : embedding_data_embedding_scheme_construction A good_point_analytic_differentiability c y t u σ Y * vanishing_condition_conditional_gate_encoding cylinder_indicator em c u Y =
    of_submodule (mf_truncation c ∧ ∀ j, u j = u (swap_pair c j)) * product_over_j A c y t u σ *
      ∏ κ, application good_point_analytic_differentiability c (fun j k => u j (.inl k)) σ κ (Y κ) * well_typed_assignment (Y κ) := by
  by_cases h : product_over_j A c y t u σ = 0
  · simp [embedding_data_embedding_scheme_construction, h]
  rw [embedding_data_embedding_scheme_construction, vanishing_condition_conditional_gate_encoding, product_factorization_identity_weighted_index_constructions cylinder_indicator em fun j => ⟨(nonvanishing_implies_support_constraints h1 h j).1, (nonvanishing_implies_support_constraints h1 h j).2.1⟩,
    prod_mul_distrib]
  ring

lemma norm_mul_indicator_bound_weighted_index_constructions_3 {a : valuation_and_derivative_properties} {r : ℝ} (h : norm_from_origin D a ≤ r) (q : Prop) : norm_from_origin D (a * of_submodule q) ≤ r := by
  rw [mul_comm]
  exact transcendence_height_bounds.indicator_mul_commute.trans h
lemma product_size_bound {I : Type} [Fintype I] {f : I → valuation_and_derivative_properties} {n : ℕ} (h : ∀ j, norm_from_origin D (f j) ≤ 2 ^ n) :
    norm_from_origin D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  transcendence_height_bounds.product_size_bound h

lemma expression_norm_bound (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    support_in_range i (i + 1) (product_over_j A c y t u σ) ∧ norm_from_origin D (product_over_j A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  have h j : support_in_range i (i + 1) (transform_state A (c j) (u j) (σ j) (y j) (t j)) ∧
      norm_from_origin D (transform_state A (c j) (u j) (σ j) (y j) (t j)) ≤ 2 ^ (2 * s) := by
    unfold transform_state bool_independent_t
    split_ifs
    · exact hA _ _
    · exact ⟨(hA _ _).1.mul (is_sign_type_value.of_submodule _).bounded_complexity_in_range, norm_mul_indicator_bound_weighted_index_constructions_3 (hA _ _).2 _⟩
    · rw [prop_to_field_indicator_mul]
      exact ⟨(is_sign_type_value.of_submodule _).bounded_complexity_in_range, (unit_norm_leq_one _).trans (one_le_pow₀ one_le_two)⟩
  exact ⟨support_in_range.prod_finite fun j _ => (h j).1, product_size_bound fun j => (h j).2⟩

lemma inductive_step_bound_with_split (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_complexity_condition_weighted_index_constructions good_point_analytic_differentiability D (i + 1) p u m) (U : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m)
      (fun _ : Unit => of_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ *
        of_submodule (∀ j, σ j = σ (swap_pair c j)))
      (fun _ (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) => of_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ *
        ∏ κ, application good_point_analytic_differentiability c (fun j k => U j (.inl k)) σ κ (Y κ) * well_typed_assignment (Y κ))
      fun _ Y b => ∑ κ, count_matching_bool_pairs (Y κ) b := by
  by_cases h0 : of_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ = 0
  · exact relation_zero_functions (fun _ => by rw [h0, zero_mul]) fun _ _ => by rw [h0, zero_mul]
  have boolean_component_weight := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul h0)
  have hi := involution_from_condition c boolean_component_weight.1
  have z := nonvanishing_implies_support_constraints h1 (right_ne_zero_of_mul h0)
  have e j : (fun k => U j (.inl k)) = fun k => U (swap_pair c j) (.inl k) := by rw [boolean_component_weight.2 j]
  rw [prop_to_field_indicator_iff (sigma_invariance_equivalence hi (fun j => (z j).1) (fun j => (z j).2.2) e), ← indicator_prod_eq_forall]
  exact relation_scalar_multiply (subexponential_growth_ultrafilter_limit_independence.prod_finite fun κ : bool_prod_fin_succ2 x => relation_pointwise_instantiate (h3 κ.2 _ (invariance_with_parameterized_family (L := Unit) hi
      (fun j => (z j).1) e κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)) _
    (fun _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul ((expression_norm_bound hA U σ).1.mono (Nat.zero_le _) le_rfl))
    fun _ => transcendence_height_bounds.indicator_mul_commute.trans (expression_norm_bound hA U σ).2

lemma inductive_step_bound_combined (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_complexity_condition_weighted_index_constructions good_point_analytic_differentiability D (i + 1) p u m) (v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m)
      (fun _ : Unit => product_term_definition A c y t v)
      (fun _ Y => embedding_data_embedding_scheme_construction A good_point_analytic_differentiability c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        vanishing_condition_conditional_gate_encoding cylinder_indicator em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, count_matching_bool_pairs (Y κ) b := by
  refine (inductive_step_bound_with_split good_point_analytic_differentiability h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)).congr
    (fun _ => ?_) fun _ _ => sum_congr rfl fun Y _ => congrArg _ (factorization_identity_with_extra_factor good_point_analytic_differentiability cylinder_indicator em h1 _ _ Y)
  simp only [product_term_definition, product_over_j, ← prop_to_field_indicator_mul, funext_iff, Sum.forall, forall_and]
  ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
