module

public import Proofs.tree_index_constructions

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J coproduct_type T T' ι : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} {full_reduction_construction : dependent_function_type J coproduct_type T x w} (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

lemma pair_indexing_bound (r : Bool × index_pair_type_circuit_complexity_encoding x w → ι) : expressible_by_small_circuit (x * w) fun z : ι → F => bool_independent_t fun q => z (r q) := by
  simpa [bool_independent_t] using measurable_forall fun k : index_pair_type_circuit_complexity_encoding x w => measurable_ternary_op (.block_to_move (r (false, k))) (.block_to_move (r (true, k))) (.block_to_move (r (true, k)))
    fun a b _ => a = b

lemma multi_argument_complexity_bound (hA : ∀ b, expressible_by_small_circuit s (A b)) (c : Bool ⊕ coproduct_type → ι) (u : lie_ideal_dimension_bounds x w → ι) (σ : approx_condition_A x w → ι) (y : index_pair_type_circuit_complexity_encoding x w → ι)
    (t : Bool × index_pair_type_circuit_complexity_encoding x w → ι) : expressible_by_small_circuit (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) fun z : ι → F =>
      jac_times_prod A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, expressible_by_small_circuit s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .block_to_move _)
  exact degree_monotone_circuit_complexity_encoding (complexity_if_then_else_circuit_complexity_encoding (.block_to_move _) (complexity_if_then_else_circuit_complexity_encoding (.block_to_move _) (a _) ((a _).mul (pair_indexing_bound t)))
    ((measurable_and (agreement_indicator_degree_bound (fun _ => .block_to_move _) fun _ => .const _) (agreement_indicator_degree_bound (fun _ => .block_to_move _) fun _ => .const _)).mul (pair_indexing_bound t)))
    (by omega)

lemma zero_or_product_bound {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    expressible_by_small_circuit (card Q) fun z => is_unit_of_is_unit_submodule ((fun q => z (f q)) = g z) := by
  refine (measurable_forall (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => prop_to_field_indicator_iff funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [measurable_ternary_op (.block_to_move (f q)) (.block_to_move (f q)) (.block_to_move (f q)) fun a _ _ => a = 0,
    measurable_ternary_op (.block_to_move (f q)) (.block_to_move a) (.block_to_move b) fun a b c => a = b * c]

lemma combined_complexity_bound_weighted_index_constructions (hA : ∀ b, expressible_by_small_circuit s (A b)) (hL : ∀ κ, expressible_by_small_circuit s' (full_reduction_construction κ)) :
    expressible_by_small_circuit (card (Bool × weight_support_and_adic_conditions J x) + (card (Bool × weight_support_and_adic_conditions J x) +
      (card J * (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) + card (bool_prod_fin_succ2 x) * s'))) (bounded_element_submodule A full_reduction_construction) := by
  refine (zero_or_product_bound _ ?_).mul ((zero_or_product_bound (ι := three_way_index_sum_type J coproduct_type T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((measurable_finprod fun j => multi_argument_complexity_bound (ι := three_way_index_sum_type J coproduct_type T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (measurable_finprod fun κ : bool_prod_fin_succ2 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .block_to_move _

lemma degree_and_size_bound_combined (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, support_in_range (i + 1) (i + 1 + 1) (full_reduction_construction κ y) ∧ norm_from_origin D (full_reduction_construction κ y) ≤ 2 ^ s') (z : three_way_index_sum_type J coproduct_type T x w → F) :
    support_in_range i (i + 2) (bounded_element_submodule A full_reduction_construction z) ∧ norm_from_origin D (bounded_element_submodule A full_reduction_construction z) ≤ 2 ^ (card J * (2 * s) + card (bool_prod_fin_succ2 x) * s') := by
  refine ⟨(is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (((norm_bound_weighted_index_constructions hA _ _).1.mono le_rfl (by omega)).mul
    (support_in_range.finprod_2 fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [bounded_element_submodule, mul_comm, commutation_relation_equality_condition, mul_comm (is_unit_of_is_unit_submodule _), pow_add]
  exact norm_mul_indicator_bound_weighted_index_constructions_2 (norm_mul_indicator_bound_weighted_index_constructions_2 (weight_mul_le_circuit_complexity_encoding.trans (mul_le_mul (norm_bound_weighted_index_constructions hA _ _).2 (norm_product_bound_masking_complexity_framework fun κ => (hL ..).2)
    (norm_nonneg_normed_cone_structure_2 ..) (by positivity))) _) _

lemma evaluation_well_defined_pointwise (q : option_product_coproduct_index J x × ((Bool ⊕ T') ⊕ Fin w)) : depends_on_single_coord fun z : three_way_index_sum_type J coproduct_type T x w → F => threshold_count cylinder_indicator em e z q := by
  have : Nonempty (three_way_index_sum_type J coproduct_type T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine extend_weighted_preserves_property e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .block_to_move _
    | exact depends_on_single_coord.depends_on_single_coord_if (fun _ => .block_to_move _) fun _ => .const _

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
