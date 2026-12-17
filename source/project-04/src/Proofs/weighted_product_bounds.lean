module

public import Proofs.multilinear_integral_identity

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
  (A : conditional_gate_encoding x w) (full_reduction_construction : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (c : J → Bool ⊕ coproduct_type → F)
  (y : J → exists_witness_with_approximation x w → F) (t : J → Bool × exists_witness_with_approximation x w → F)

def product_over_j (u : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) : main_structure_valuation_derivation_bounds_2 := ∏ j, jac_times_prod A (c j) (u j) (σ j) (y j) (t j)
def embedding_data_embedding_scheme_construction (u : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) : main_structure_valuation_derivation_bounds_2 :=
  product_over_j A c y t u σ * ∏ κ, trace_and_rank_formula full_reduction_construction c (fun j k => u j (.inl k)) σ κ (Y κ)
def product_weighted_pair (u : J → lie_ideal_dimension_bounds x w → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) : main_structure_valuation_derivation_bounds_2 := (∏ o, valuation_adic_condition (nested_eliminate cylinder_indicator em c u o)) * ∏ κ, valuation_adic_condition (Y κ)
def bounded_extension_property_weighted_index_constructions (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F),
  mf_truncation (fun j k => c (j, k)) → subexponential_growth_ultrafilter_limit_independence D i p u m
    (fun z : J × exists_witness_with_approximation κ w → F => ite_one_zero (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => full_reduction_construction κ (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y) fun _ y => count_matching_pairs_circuit_complexity_encoding y

variable {A c y t}
lemma vanishing_conditions_from_nonzero (h1 : nonzero_eval_subtype A) {u σ} (h : product_over_j A c y t u σ ≠ 0) (j : J) :
    m_weight_conditions (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  support_function_set h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma factorization_of_product_weighted_index_constructions (h1 : nonzero_eval_subtype A) (u σ Y) : embedding_data_embedding_scheme_construction A full_reduction_construction c y t u σ Y * product_weighted_pair cylinder_indicator em c u Y =
    ite_one_zero (mf_truncation c ∧ ∀ j, u j = u (swap_pair c j)) * product_over_j A c y t u σ *
      ∏ κ, trace_and_rank_formula full_reduction_construction c (fun j k => u j (.inl k)) σ κ (Y κ) * valuation_adic_condition (Y κ) := by
  by_cases z : product_over_j A c y t u σ = 0
  · simp [embedding_data_embedding_scheme_construction, z]
  rw [embedding_data_embedding_scheme_construction, product_weighted_pair, product_formula_under_nonvanishing cylinder_indicator em fun j => ⟨(vanishing_conditions_from_nonzero h1 z j).1, (vanishing_conditions_from_nonzero h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma norm_mul_indicator_bound_weighted_index_constructions_2 {a : main_structure_valuation_derivation_bounds_2} {r : ℝ} (h : norm_from_origin D a ≤ r) (q : Prop) : norm_from_origin D (a * ite_one_zero q) ≤ r :=
  weight_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_right (norm_nonneg_normed_cone_structure_2 ..) (weight_valuation_le_one q)).trans h)
lemma norm_product_bound_masking_complexity_framework {I : Type} [Fintype I] {f : I → main_structure_valuation_derivation_bounds_2} {n : ℕ} (h : ∀ j, norm_from_origin D (f j) ≤ 2 ^ n) :
    norm_from_origin D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (weight_finset_prod_le_circuit_complexity_encoding ..).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma norm_bound_weighted_index_constructions (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    support_in_range i (i + 1) (product_over_j A c y t u σ) ∧ norm_from_origin D (product_over_j A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨support_in_range.finset_prod_x fun j _ => ?_, norm_product_bound_masking_complexity_framework fun j => ?_⟩ <;> unfold jac_times_prod bool_independent_t <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (is_sign_type_value.ite_one_zero _).poly_range_in_domain, (is_sign_type_value.ite_one_zero _).poly_range_in_domain.mul (is_sign_type_value.ite_one_zero _).poly_range_in_domain, (hA ..).2,
    norm_mul_indicator_bound_weighted_index_constructions_2 (hA ..).2 _, norm_mul_indicator_bound_weighted_index_constructions_2 ((weight_valuation_le_one _).trans (one_le_pow₀ one_le_two)) _]

lemma inductive_step_bound_weighted_index_constructions (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_extension_property_weighted_index_constructions full_reduction_construction D (i + 1) p u m) (U : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m)
      (fun _ : Unit => ite_one_zero (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ * ite_one_zero (∀ j, σ j = σ (swap_pair c j)))
      (fun _ (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) => ite_one_zero (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ *
        ∏ κ, trace_and_rank_formula full_reduction_construction c (fun j k => U j (.inl k)) σ κ (Y κ) * valuation_adic_condition (Y κ)) fun _ Y b => ∑ κ, count_matching_pairs_circuit_complexity_encoding (Y κ) b := by
  by_cases z : ite_one_zero (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ = 0
  · exact zero_functions (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨fatou_component, e⟩ := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul z)
  have z := vanishing_conditions_from_nonzero h1 (right_ne_zero_of_mul z)
  have h := involution_exists c fatou_component
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (swap_pair c j) (.inl k) := fun j => by rw [← e j]
  have k := subexponential_growth_ultrafilter_limit_independence.finset_prod_x fun κ : bool_prod_fin_succ2 x => elim_pointwise
    (h3 κ.2 _ (equivalence_via_pi_map_for_m (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (mul_bound_weighted_index_constructions k (fun _ => ite_one_zero (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * product_over_j A c y t U σ)
    (fun _ => (is_sign_type_value.ite_one_zero _).poly_range_in_domain.mul ((norm_bound_weighted_index_constructions hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (product_over_j A c y t U σ) _ ▸ norm_mul_indicator_bound_weighted_index_constructions_2 (norm_bound_weighted_index_constructions hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_ite_eq_ite_all, sigma_pi_invariance_equivalence h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma inductive_step_combined_bound (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_extension_property_weighted_index_constructions full_reduction_construction D (i + 1) p u m) (v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m) (fun _ : Unit => weighted_summable_submodule A c y t v)
      (fun _ Y => embedding_data_embedding_scheme_construction A full_reduction_construction c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        product_weighted_pair cylinder_indicator em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, count_matching_pairs_circuit_complexity_encoding (Y κ) b := by
  have e : weighted_summable_submodule A c y t v = ite_one_zero (mf_truncation c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (swap_pair c j) (.inl k)) *
      product_over_j A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      ite_one_zero (∀ j, (fun k => v j (.inr k)) = fun k => v (swap_pair c j) (.inr k)) := by
    rw [mul_right_comm, prop_to_field_indicator_mul, weighted_summable_submodule, ← mul_assoc, prop_to_field_indicator_mul]
    refine congrArg (· * _) (prop_to_field_indicator_iff ?_)
    simp only [funext_iff, Sum.forall (α := lie_ideal_dimension_bounds x w), forall_and, and_assoc]
  simp only [e, factorization_of_product_weighted_index_constructions full_reduction_construction cylinder_indicator em h1]
  exact inductive_step_bound_weighted_index_constructions full_reduction_construction h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
