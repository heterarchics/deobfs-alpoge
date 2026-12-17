module

public import Proofs.circuit_complexity_encoding_6
import Proofs.multilinear_complexity_bounds
import Proofs.weight_inequality_bound
import Proofs.cardinality_bound_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev integer_valued_function (J coproduct_type : Type) (x w : ℕ) := J × ((Bool ⊕ coproduct_type) ⊕ index_pair_type_circuit_complexity_encoding x w) ⊕ Bool × J × index_pair_type_circuit_complexity_encoding x w

def recursive_construction_property (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s C : ℕ) : Prop := ∀ (J coproduct_type : Type) [Fintype J] [Fintype coproduct_type] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card coproduct_type ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' weight_support_and_adic_conditions solution_structure_valuation_derivation_core : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype weight_support_and_adic_conditions) (_ : Fintype solution_structure_valuation_derivation_core)
    (F₁ : (integer_valued_function J coproduct_type x w → F) → (A₁ → F) → nnreal_weighted_index) (full_reduction_construction : ((integer_valued_function J coproduct_type x w ⊕ A₁) ⊕ A₂ → F) → nnreal_weighted_index)
    (r : ((integer_valued_function J coproduct_type x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → weight_support_and_adic_conditions → A₁) (f₂ : Bool → weight_support_and_adic_conditions → A₂) (nm : ((integer_valued_function J coproduct_type x w ⊕ A₁) ⊕ A₂ → F) → solution_structure_valuation_derivation_core → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card weight_support_and_adic_conditions ≤ C * N ∧ card solution_structure_valuation_derivation_core ≤ C * N * (τ + 1) ∧
    expressible_by_small_circuit (C * N * (s + w)) full_reduction_construction ∧ (∀ z, support_in_range i (i + 2) (full_reduction_construction z) ∧ norm_from_origin D (full_reduction_construction z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, depends_on_single_coord (r · j)) ∧
    subexponential_growth_ultrafilter_limit_independence D i p N (C * N * w) (fun z : integer_valued_function J coproduct_type x w → F => well_typed_assignment (fun j => z (.inl j)) *
      ite_one_zero (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (integer_valued_function J coproduct_type x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => full_reduction_construction (Sum.elim (Sum.elim z.1 z.2) a) * well_typed_assignment (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, main_sieve_estimate (Sum.elim (fun _ => false) fun q : Bool × J × index_pair_type_circuit_complexity_encoding x w => q.1 == h) (b h)
        fun z : integer_valued_function J coproduct_type x w → F => ∑ a₁, ∑ a₂, ite_one_zero (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (full_reduction_construction (Sum.elim (Sum.elim z a₁) a₂) * well_typed_assignment (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → full_reduction_construction z * well_typed_assignment (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open weighted_index_constructions in
theorem recursive_step_exists_bound (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (w s : ℕ), multilinear_computation_existence D i p x w s →
    (∀ x' ≤ x + 1, lie_algebra_padic_definitions D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → recursive_construction_property D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2, invariant_poly_extension⟩ tr J coproduct_type _ _ N k τ left_kernel_of_one_minus_eps hN hT hk hw => ?_⟩
  have q := x_plus_two_le_square_weighted_index_constructions_2 (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := support_size_decreases (C₁ := C₁) (s := s) (x := x) (w := w) left_kernel_of_one_minus_eps
  have norm_of_two_eq_half := bounded_coefficient_decay_cardinality_bound (C₁ := C₁) (s := s) (x := x) (w := w) left_kernel_of_one_minus_eps
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have period_matrix_col0 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose full_reduction_construction t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J coproduct_type N k τ left_kernel_of_one_minus_eps hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨cylinder_indicator⟩ := Function.Embedding.nonempty_of_card_le (α := coproduct_type) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := nested_sum_type_x x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have matrix_product_identity_implication : core_bound_hypothesis_weighted_index_constructions_2 full_reduction_construction (N * w / (2 * (x + 2))) := fun κ c v α => ((bound_on_bind_one_pow_lie_lattice_entry_bounds κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [defect_term]; push_cast; ring))
  refine ⟨tree_edge J x w, differential_order J (Fin (τ + C₁)) x w, option_product_coproduct_index J x, weight_support_and_adic_conditions J x, solution_structure_valuation_derivation_core J coproduct_type x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ratfunc_over_padic_algcl A, full_commutation_relation_product A full_reduction_construction, threshold_count cylinder_indicator em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (inject_uniform_coefficient_into_indexed_sum q), (combined_index_type_cardinality_bound left_kernel_of_one_minus_eps (by omega) (by omega)).trans (by gcongr), card_pointwise_equivariance_bound left_kernel_of_one_minus_eps,
    (card_vector_space_over_unit_bound left_kernel_of_one_minus_eps).trans (Nat.mul_le_mul_right _ (by omega)), (card_bound_weighted_index_constructions_2 left_kernel_of_one_minus_eps hT).trans (by gcongr),
    degree_monotone_circuit_complexity_encoding (combined_complexity_bound_weighted_index_constructions r1 t1) (n1 (by omega)), fun z => (degree_and_size_bound_combined r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two norm_of_two_eq_half.1), evaluation_well_defined_pointwise cylinder_indicator em e, (bounded_rank_factorization_under_hypotheses real_inequality_convexity zmod4_eval_ring_hom etale_lifting_2).mono left_kernel_of_one_minus_eps (Nat.zero_le _),
    (multilinear_map_extension_bound full_reduction_construction cylinder_indicator em e zmod4_eval_ring_hom r2 fun κ c v => (bound_on_bind_one_pow_lie_lattice_entry_bounds κ c v).1).mono ?_ norm_of_two_eq_half.2, function_agreement_on_components_weighted_index_constructions_2 cylinder_indicator em e, fun ν =>
    ⟨_, bounded_count_of_extensions full_reduction_construction cylinder_indicator em e real_inequality_convexity zmod4_eval_ring_hom invariant_poly_extension matrix_product_identity_implication (fun κ c v => (bound_on_bind_one_pow_lie_lattice_entry_bounds κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_eq_2x_plus_4, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := main_weight_inequality_weighted_index_constructions_2 cylinder_indicator em e zmod4_eval_ring_hom (fun κ c v => (bound_on_bind_one_pow_lie_lattice_entry_bounds κ c v).2.1) left_kernel_of_one_minus_eps h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end entropy_decomposition_determinant.circuit_complexity_encoding
