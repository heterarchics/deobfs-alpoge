module

public import Proofs.multilinear_integral_identity

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {J coproduct_type T : Type} [Fintype J] [Fintype coproduct_type] [Fintype T]
  (A : conditional_gate_encoding x w) (full_reduction_construction : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (c : J → Bool ⊕ coproduct_type → F)
  (y : J → index_pair_type_circuit_complexity_encoding x w → F) (t : J → Bool × index_pair_type_circuit_complexity_encoding x w → F)

def local_height (u : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) : nnreal_weighted_index := ∏ j, jac_times_prod A (c j) (u j) (σ j) (y j) (t j)
def embedding_data_embedding_scheme_construction (u : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) : nnreal_weighted_index :=
  local_height A c y t u σ * ∏ κ, sqrt_eight_lambda_eta full_reduction_construction c (fun j k => u j (.inl k)) σ κ (Y κ)
def product_weighted_pair (u : J → lie_ideal_dimension_bounds x w → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) : nnreal_weighted_index := (∏ o, pair_type_of_A_F (nested_eliminate cylinder_indicator em c u o)) * ∏ κ, pair_type_of_A_F (Y κ)
def bounded_extension_property_weighted_index_constructions (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F),
  mf_truncation (fun j k => c (j, k)) → subexponential_growth_ultrafilter_limit_independence D i p u m
    (fun z : J × index_pair_type_circuit_complexity_encoding κ w → F => is_unit_of_is_unit_submodule (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => full_reduction_construction κ (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y) fun _ y => count_matching_pairs_circuit_complexity_encoding y

variable {A c y t}
lemma vanishing_conditions_from_nonzero (h1 : nonzero_eval_subtype A) {u σ} (h : local_height A c y t u σ ≠ 0) (j : J) :
    m_weight_conditions (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  support_function_set h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma factorization_of_product_weighted_index_constructions (h1 : nonzero_eval_subtype A) (u σ Y) : embedding_data_embedding_scheme_construction A full_reduction_construction c y t u σ Y * product_weighted_pair cylinder_indicator em c u Y =
    is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ j, u j = u (swap_pair c j)) * local_height A c y t u σ *
      ∏ κ, sqrt_eight_lambda_eta full_reduction_construction c (fun j k => u j (.inl k)) σ κ (Y κ) * pair_type_of_A_F (Y κ) := by
  by_cases z : local_height A c y t u σ = 0
  · simp [embedding_data_embedding_scheme_construction, z]
  rw [embedding_data_embedding_scheme_construction, product_weighted_pair, product_formula_under_nonvanishing cylinder_indicator em fun j => ⟨(vanishing_conditions_from_nonzero h1 z j).1, (vanishing_conditions_from_nonzero h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma norm_mul_indicator_bound_weighted_index_constructions_2 {a : nnreal_weighted_index} {r : ℝ} (h : norm_from_origin D a ≤ r) (q : Prop) : norm_from_origin D (a * is_unit_of_is_unit_submodule q) ≤ r :=
  weight_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_right (norm_nonneg_normed_cone_structure_2 ..) (weight_valuation_le_one q)).trans h)
lemma norm_product_bound_masking_complexity_framework {I : Type} [Fintype I] {f : I → nnreal_weighted_index} {n : ℕ} (h : ∀ j, norm_from_origin D (f j) ≤ 2 ^ n) :
    norm_from_origin D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (weight_finset_prod_le_circuit_complexity_encoding ..).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma norm_bound_weighted_index_constructions (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    support_in_range i (i + 1) (local_height A c y t u σ) ∧ norm_from_origin D (local_height A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨support_in_range.finprod_2 fun j _ => ?_, norm_product_bound_masking_complexity_framework fun j => ?_⟩ <;> unfold jac_times_prod bool_independent_t <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain, (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain, (hA ..).2,
    norm_mul_indicator_bound_weighted_index_constructions_2 (hA ..).2 _, norm_mul_indicator_bound_weighted_index_constructions_2 ((weight_valuation_le_one _).trans (one_le_pow₀ one_le_two)) _]

lemma inductive_step_bound_weighted_index_constructions (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_extension_property_weighted_index_constructions full_reduction_construction D (i + 1) p u m) (U : J → lie_ideal_dimension_bounds x w → F) (σ : J → approx_condition_A x w → F) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m)
      (fun _ : Unit => is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * local_height A c y t U σ * is_unit_of_is_unit_submodule (∀ j, σ j = σ (swap_pair c j)))
      (fun _ (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) => is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * local_height A c y t U σ *
        ∏ κ, sqrt_eight_lambda_eta full_reduction_construction c (fun j k => U j (.inl k)) σ κ (Y κ) * pair_type_of_A_F (Y κ)) fun _ Y b => ∑ κ, count_matching_pairs_circuit_complexity_encoding (Y κ) b := by
  by_cases z : is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * local_height A c y t U σ = 0
  · exact zero_functions (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨frame_derivative_formula, e⟩ := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul z)
  have z := vanishing_conditions_from_nonzero h1 (right_ne_zero_of_mul z)
  have h := involution_exists c frame_derivative_formula
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (swap_pair c j) (.inl k) := fun j => by rw [← e j]
  have k := subexponential_growth_ultrafilter_limit_independence.finprod_2 fun κ : bool_prod_fin_succ2 x => elim_pointwise
    (h3 κ.2 _ (equivalence_via_pi_map_for_m (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (mul_bound_weighted_index_constructions k (fun _ => is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ j, U j = U (swap_pair c j)) * local_height A c y t U σ)
    (fun _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul ((norm_bound_weighted_index_constructions hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (local_height A c y t U σ) _ ▸ norm_mul_indicator_bound_weighted_index_constructions_2 (norm_bound_weighted_index_constructions hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_ite_eq_ite_all, sigma_pi_invariance_equivalence h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma inductive_step_combined_bound (h1 : nonzero_eval_subtype A) (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (h3 : bounded_extension_property_weighted_index_constructions full_reduction_construction D (i + 1) p u m) (v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F) :
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (card (bool_prod_fin_succ2 x) * u) (card J * (2 * s) + card (bool_prod_fin_succ2 x) * m) (fun _ : Unit => weighted_summable_submodule A c y t v)
      (fun _ Y => embedding_data_embedding_scheme_construction A full_reduction_construction c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        product_weighted_pair cylinder_indicator em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, count_matching_pairs_circuit_complexity_encoding (Y κ) b := by
  have e : weighted_summable_submodule A c y t v = is_unit_of_is_unit_submodule (mf_truncation c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (swap_pair c j) (.inl k)) *
      local_height A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      is_unit_of_is_unit_submodule (∀ j, (fun k => v j (.inr k)) = fun k => v (swap_pair c j) (.inr k)) := by
    rw [mul_right_comm, prop_to_field_indicator_mul, weighted_summable_submodule, ← mul_assoc, prop_to_field_indicator_mul]
    refine congrArg (· * _) (prop_to_field_indicator_iff ?_)
    simp only [funext_iff, Sum.forall (α := lie_ideal_dimension_bounds x w), forall_and, and_assoc]
  simp only [e, factorization_of_product_weighted_index_constructions full_reduction_construction cylinder_indicator em h1]
  exact inductive_step_bound_weighted_index_constructions full_reduction_construction h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
