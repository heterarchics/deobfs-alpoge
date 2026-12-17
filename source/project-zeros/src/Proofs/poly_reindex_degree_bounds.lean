module

public import Proofs.tree_index_constructions

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J coproduct_type T T' ι : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} {good_point_analytic_differentiability : dependent_function_type J coproduct_type T x w} (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w)
  (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

lemma poly_reindex_bool_pair (r : Bool × index_pair_type_circuit_complexity_encoding x w → ι) : expressible_by_small_circuit (x * w) fun z : ι → F => bool_independent_t fun q => z (r q) :=
  (universal_quantifier_measure_bound fun k => measurable_ternary_op (depends_on_single_coord.block_to_move (r (false, k))) (depends_on_single_coord.block_to_move (r (true, k))) (depends_on_single_coord.block_to_move (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma poly_multivariate_reindex (hA : ∀ b, expressible_by_small_circuit s (A b)) (c : Bool ⊕ coproduct_type → ι) (u : lie_ideal_dimension_bounds x w → ι) (σ : approx_condition_A x w → ι)
    (y : index_pair_type_circuit_complexity_encoding x w → ι) (t : Bool × index_pair_type_circuit_complexity_encoding x w → ι) :
    expressible_by_small_circuit (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) fun z : ι → F =>
      transform_state A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : expressible_by_small_circuit (card Q) fun z => of_submodule (∀ q, z (f q) = 0) :=
    (universal_quantifier_measure_bound fun q => measurable_ternary_op (depends_on_single_coord.block_to_move (f q)) (depends_on_single_coord.block_to_move (f q)) (depends_on_single_coord.block_to_move (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : expressible_by_small_circuit s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact depends_on_single_coord.block_to_move _)
  refine (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.block_to_move (c (.inl true))) (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.block_to_move (c (.inl false))) (hB false)
    ((hB true).mul (poly_reindex_bool_pair t))) (((h0 u).and_complexity (h0 σ)).mul (poly_reindex_bool_pair t))).mono (by omega) fun z => ?_
  simp only [transform_state, funext_iff, Pi.zero_apply]

lemma poly_linear_or_bilinear_vanishing {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    expressible_by_small_circuit (card Q) fun z => of_submodule ((fun q => z (f q)) = g z) :=
  (universal_quantifier_measure_bound (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (measurable_ternary_op (depends_on_single_coord.block_to_move (f q)) (depends_on_single_coord.block_to_move (f q)) (depends_on_single_coord.block_to_move (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (measurable_ternary_op (depends_on_single_coord.block_to_move (f q)) (depends_on_single_coord.block_to_move a) (depends_on_single_coord.block_to_move b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => prop_to_field_indicator_iff funext_iff.symm

lemma poly_composite_degree_bound (hA : ∀ b, expressible_by_small_circuit s (A b)) (hL : ∀ κ, expressible_by_small_circuit s' (good_point_analytic_differentiability κ)) :
    expressible_by_small_circuit (card (Bool × weight_support_and_adic_conditions J x) + (card (Bool × weight_support_and_adic_conditions J x) +
      (card J * (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) + card (bool_prod_fin_succ2 x) * s')))
      (full_commutation_relation_product A good_point_analytic_differentiability) := by
  refine measurable_congr_circuit_complexity_encoding ((poly_linear_or_bilinear_vanishing (fun q => .inr (.inr q)) ?_).mul
    ((poly_linear_or_bilinear_vanishing (fun q => .inl (.inr (.inr q))) ?_).mul ((product_measure_bound fun j => poly_multivariate_reindex hA _ _ _ _ _).mul
      (product_measure_bound fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact depends_on_single_coord.block_to_move _

lemma poly_composite_2adic_bound (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, support_in_range (i + 1) (i + 1 + 1) (good_point_analytic_differentiability κ y) ∧ norm_from_origin D (good_point_analytic_differentiability κ y) ≤ 2 ^ s')
    (z : three_way_index_sum_type J coproduct_type T x w → F) :
    support_in_range i (i + 2) (full_commutation_relation_product A good_point_analytic_differentiability z) ∧ norm_from_origin D (full_commutation_relation_product A good_point_analytic_differentiability z) ≤ 2 ^ (card J * (2 * s) + card (bool_prod_fin_succ2 x) * s') := by
  have e (p) (a : valuation_and_derivative_properties) : norm_from_origin D (of_submodule p * a) ≤ norm_from_origin D a :=
    norm_mul_le_circuit_complexity_encoding.trans (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 ..) (unit_norm_leq_one p))
  unfold full_commutation_relation_product embedding_data_embedding_scheme_construction commutation_relation_equality_condition
  constructor
  · refine (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul ((is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (support_in_range.mul ?_ ?_))
    · exact (expression_norm_bound hA _ _).1.mono le_rfl (by omega)
    · exact support_in_range.prod_finite fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (norm_mul_le_circuit_complexity_encoding.trans ?_))
    rw [pow_add]
    refine mul_le_mul (expression_norm_bound hA _ _).2 ?_ (norm_nonneg_normed_cone_structure_3 ..) (by positivity)
    exact product_size_bound fun κ => (hL κ.2 _).2

lemma poly_evaluation_at_point (q : option_product_coproduct_index J x × ((Bool ⊕ T') ⊕ Fin w)) :
    depends_on_single_coord fun z : three_way_index_sum_type J coproduct_type T x w → F => eval_S cylinder_indicator em e z q := by
  have : Nonempty (three_way_index_sum_type J coproduct_type T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine multilinear_map_eval_pointwise e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact depends_on_single_coord.block_to_move _ | exact depends_on_single_coord.if_else_measurable (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.const _

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
