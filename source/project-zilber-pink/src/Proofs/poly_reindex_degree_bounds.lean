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

variable {x w D i s s' : ℕ} {J hensel_lift_structure T T' ι : Type} [Fintype J] [Fintype hensel_lift_structure] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} {good_point_structure_analytic_rigidity_jet_transfer : dependent_function_type J hensel_lift_structure T x w} (etale_and_subring : hensel_lift_structure ↪ T) (em : structure_special_element_closure_congruence x ↪ Fin w)
  (e : (Option (is_real_vector x) ⊕ decomposition_data_weight_decomposition_proximity x) ⊕ T ↪ T')

lemma poly_reindex_bool_pair (r : Bool × structure_factorization_bound x w → ι) : expressible_by_small_circuit (x * w) fun z : ι → F => approximation_scheme_axioms fun q => z (r q) :=
  (universal_quantifier_measure_bound fun k => measurable_ternary_op (depends_on_single_coord.projection_2 (r (false, k))) (depends_on_single_coord.projection_2 (r (true, k))) (depends_on_single_coord.projection_2 (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma poly_multivariate_reindex (hA : ∀ b, expressible_by_small_circuit s (A b)) (c : Bool ⊕ hensel_lift_structure → ι) (u : lie_ideal_dimension_bounds x w → ι) (σ : approx_condition_A x w → ι)
    (y : structure_factorization_bound x w → ι) (t : Bool × structure_factorization_bound x w → ι) :
    expressible_by_small_circuit (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) fun z : ι → F =>
      jac_times_prod A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : expressible_by_small_circuit (card Q) fun z => lift_equiv (∀ q, z (f q) = 0) :=
    (universal_quantifier_measure_bound fun q => measurable_ternary_op (depends_on_single_coord.projection_2 (f q)) (depends_on_single_coord.projection_2 (f q)) (depends_on_single_coord.projection_2 (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : expressible_by_small_circuit s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact depends_on_single_coord.projection_2 _)
  refine (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.projection_2 (c (.inl true))) (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.projection_2 (c (.inl false))) (hB false)
    ((hB true).mul (poly_reindex_bool_pair t))) (((h0 u).tower_le_prod (h0 σ)).mul (poly_reindex_bool_pair t))).mono (by omega) fun z => ?_
  simp only [jac_times_prod, funext_iff, Pi.zero_apply]

lemma poly_linear_or_bilinear_vanishing {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    expressible_by_small_circuit (card Q) fun z => lift_equiv ((fun q => z (f q)) = g z) :=
  (universal_quantifier_measure_bound (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (measurable_ternary_op (depends_on_single_coord.projection_2 (f q)) (depends_on_single_coord.projection_2 (f q)) (depends_on_single_coord.projection_2 (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (measurable_ternary_op (depends_on_single_coord.projection_2 (f q)) (depends_on_single_coord.projection_2 a) (depends_on_single_coord.projection_2 b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => prop_to_field_indicator_iff funext_iff.symm

lemma poly_composite_degree_bound (hA : ∀ b, expressible_by_small_circuit s (A b)) (hL : ∀ κ, expressible_by_small_circuit s' (good_point_structure_analytic_rigidity_jet_transfer κ)) :
    expressible_by_small_circuit (card (Bool × filtration_structure_filtration_weight_decomposition J x) + (card (Bool × filtration_structure_filtration_weight_decomposition J x) +
      (card J * (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) + card (decomposition_data_weight_decomposition_proximity x) * s')))
      (bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer) := by
  refine measurable_congr_circuit_complexity_encoding ((poly_linear_or_bilinear_vanishing (fun q => .inr (.inr q)) ?_).mul
    ((poly_linear_or_bilinear_vanishing (fun q => .inl (.inr (.inr q))) ?_).mul ((product_measure_bound fun j => poly_multivariate_reindex hA _ _ _ _ _).mul
      (product_measure_bound fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact depends_on_single_coord.projection_2 _

lemma poly_composite_2adic_bound (hA : ∀ b y, central_idempotent_structure i (i + 1) (A b y) ∧ p_adic_norm_formula D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, central_idempotent_structure (i + 1) (i + 1 + 1) (good_point_structure_analytic_rigidity_jet_transfer κ y) ∧ p_adic_norm_formula D (good_point_structure_analytic_rigidity_jet_transfer κ y) ≤ 2 ^ s')
    (z : three_way_index_sum_type J hensel_lift_structure T x w → F) :
    central_idempotent_structure i (i + 2) (bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z) ∧ p_adic_norm_formula D (bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z) ≤ 2 ^ (card J * (2 * s) + card (decomposition_data_weight_decomposition_proximity x) * s') := by
  have e (p) (a : p_adic_condition) : p_adic_norm_formula D (lift_equiv p * a) ≤ p_adic_norm_formula D a :=
    norm_mul_le_circuit_complexity_encoding.trans (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 ..) (unit_norm_leq_one p))
  unfold bracket_scaled embedding_data_embedding_scheme_construction commutation_relation_equality_condition
  constructor
  · refine (is_sign_type_value.lift_equiv _).term_soudpy.mul ((is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.mul ?_ ?_))
    · exact (expression_norm_bound hA _ _).1.mono le_rfl (by omega)
    · exact central_idempotent_structure.height_prod_le fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (norm_mul_le_circuit_complexity_encoding.trans ?_))
    rw [pow_add]
    refine mul_le_mul (expression_norm_bound hA _ _).2 ?_ (norm_nonneg_normed_cone_structure_3 ..) (by positivity)
    exact product_size_bound fun κ => (hL κ.2 _).2

lemma poly_evaluation_at_point (q : flat_up_to_order J x × ((Bool ⊕ T') ⊕ Fin w)) :
    depends_on_single_coord fun z : three_way_index_sum_type J hensel_lift_structure T x w → F => threshold_count etale_and_subring em e z q := by
  have : Nonempty (three_way_index_sum_type J hensel_lift_structure T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine multilinear_map_eval_pointwise e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact depends_on_single_coord.projection_2 _ | exact depends_on_single_coord.if_else_measurable (fun _ => depends_on_single_coord.projection_2 _) fun _ => depends_on_single_coord.const _

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
