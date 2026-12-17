module

public import Proofs.circuit_complexity_encoding_5
import Proofs.poly_reindex_degree_bounds
import Proofs.weight_bound_inequalities
import Proofs.weighted_index_cardinality

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev integer_valued_function (J hensel_lift_structure : Type) (x w : ℕ) := J × ((Bool ⊕ hensel_lift_structure) ⊕ structure_factorization_bound x w) ⊕ Bool × J × structure_factorization_bound x w

def recursive_decomposition_property (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s C : ℕ) : Prop :=
  ∀ (J hensel_lift_structure : Type) [Fintype J] [Fintype hensel_lift_structure] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card hensel_lift_structure ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' filtration_structure_filtration_weight_decomposition seminorm_structure : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype filtration_structure_filtration_weight_decomposition)
    (_ : Fintype seminorm_structure)
    (F₁ : (integer_valued_function J hensel_lift_structure x w → F) → (A₁ → F) → p_adic_condition) (good_point_structure_analytic_rigidity_jet_transfer : ((integer_valued_function J hensel_lift_structure x w ⊕ A₁) ⊕ A₂ → F) → p_adic_condition)
    (r : ((integer_valued_function J hensel_lift_structure x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → filtration_structure_filtration_weight_decomposition → A₁) (f₂ : Bool → filtration_structure_filtration_weight_decomposition → A₂) (nm : ((integer_valued_function J hensel_lift_structure x w ⊕ A₁) ⊕ A₂ → F) → seminorm_structure → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧
    card filtration_structure_filtration_weight_decomposition ≤ C * N ∧ card seminorm_structure ≤ C * N * (τ + 1) ∧
    expressible_by_small_circuit (C * N * (s + w)) good_point_structure_analytic_rigidity_jet_transfer ∧ (∀ z, central_idempotent_structure i (i + 2) (good_point_structure_analytic_rigidity_jet_transfer z) ∧ p_adic_norm_formula D (good_point_structure_analytic_rigidity_jet_transfer z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, depends_on_single_coord (r · j)) ∧
    subexponential_growth_ultrafilter_limit_independence D i p N (C * N * w) (fun z : integer_valued_function J hensel_lift_structure x w → F => e7_structure (fun j => z (.inl j)) *
      lift_equiv (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁
      (fun _ a c => wt fun j => a (f₁ c j)) ∧
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (integer_valued_function J hensel_lift_structure x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim z.1 z.2) a) * e7_structure (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧
        z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, involutive_structure (Sum.elim (fun _ => false) fun q : Bool × J × structure_factorization_bound x w => q.1 == h)
        (b h)
        fun z : integer_valued_function J hensel_lift_structure x w → F => ∑ a₁, ∑ a₂, lift_equiv (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim z a₁) a₂) * e7_structure (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → good_point_structure_analytic_rigidity_jet_transfer z * e7_structure (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open weighted_index_constructions in
theorem inductive_step_for_decomposition (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (w s : ℕ), multilinear_computation_existence D i p x w s →
    (∀ x' ≤ x + 1, lie_algebra_padic_definitions D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → recursive_decomposition_property D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s hR hT J hensel_lift_structure _ _ N k τ left_kernel_of_one_minus_eps h_cast_left h_bound_product h_aeval_ne_zero_6 hw => ?_⟩
  have spectrum_map_comp_3 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le (x ^ 2 * C₁), Nat.zero_le (x * C₁)]
  have implication_chain_4 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  set C := 2000 * (x + 2) ^ 2 * (C₁ + 1)
  have valuation_bound_4 : 5 * (x + 2) ≤ C := by nlinarith [x_plus_two_le_square_weighted_index_constructions_3 (x := x)]
  have exists_lift_with_decomposition : C + τ ≤ w := by nlinarith [Nat.le_mul_of_pos_left τ (show 0 < C by omega)]
  have h_fact_dvd : 3 * x + 7 ≤ w := by omega
  obtain ⟨A, h_transpose_commute, hA, h0, h1, h2, h3⟩ := hR
  choose good_point_structure_analytic_rigidity_jet_transfer hpc log_height_upper_bound_height_bounds_and_monotonicity hc using fun κ : Fin (x + 2) => hT κ (Nat.le_of_lt_succ κ.2) J hensel_lift_structure N k τ left_kernel_of_one_minus_eps h_cast_left
    h_bound_product h_aeval_ne_zero_6 ((Nat.mul_le_mul_right (τ + 1) (by omega : C₁ ≤ C)).trans hw)
  have h_zero_locus_line : core_bound_hypothesis_weighted_index_constructions_3 good_point_structure_analytic_rigidity_jet_transfer (N * w / (2 * (x + 2)) : ℝ) := fun κ c v α =>
    ((hc κ c v).2.2.2 α).mono (by push_cast [power_param]; linarith)
  obtain ⟨etale_and_subring⟩ : Nonempty (hensel_lift_structure ↪ Fin (τ + C₁)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨em⟩ : Nonempty (structure_special_element_closure_congruence x ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Option (is_real_vector x) ⊕ decomposition_data_weight_decomposition_proximity x) ⊕ Fin (τ + C₁) ↪ Fin (τ + C)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨tree_edge J x w, differential_order J _ x w, flat_up_to_order J x, filtration_structure_filtration_weight_decomposition J x, seminorm_structure J hensel_lift_structure x, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, combined_map_def A, bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer, threshold_count etale_and_subring em e, (.inr <| Prod.mk · ·),
    (.inr <| Prod.mk · ·), fun z q => z (inject_uniform_coefficient_into_indexed_sum q), (card_bound_two_sets_times_w left_kernel_of_one_minus_eps h_fact_dvd (by omega)).trans (by gcongr),
    card_bound_quadratic_in_x left_kernel_of_one_minus_eps, (card_bound_linear_in_N left_kernel_of_one_minus_eps).trans (by gcongr), (card_bound_of_set_and_transform left_kernel_of_one_minus_eps h_bound_product).trans (by gcongr),
    degree_monotone_circuit_complexity_encoding (poly_composite_degree_bound h_transpose_commute hpc) (combined_card_bound left_kernel_of_one_minus_eps h_fact_dvd), fun z => (poly_composite_2adic_bound hA log_height_upper_bound_height_bounds_and_monotonicity z).imp_right
      (·.trans (pow_le_pow_right₀ one_le_two (conjunction_cardinality_bounds left_kernel_of_one_minus_eps).1)),
    poly_evaluation_at_point etale_and_subring em e, (base_case_weighted_index_constructions h0 h1 h2).mono left_kernel_of_one_minus_eps (Nat.zero_le _), (inductive_step_weighted_index_constructions good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h1 hA
      fun κ c v => (hc κ c v).1).mono (by rw [card_weighted_index_constructions_2]; nlinarith) (conjunction_cardinality_bounds left_kernel_of_one_minus_eps).2,
    function_agreement_on_components_weighted_index_constructions_3 etale_and_subring em e, fun ν => ⟨_,
      fun h => complexity_bound_sum_weighted_index_constructions good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h0 h1 h3 h_zero_locus_line (fun κ c v => (hc κ c v).2.2.1) ν h,
      fun z hz kernel_nonzero => ?_⟩⟩
  subst hz
  have hb := main_weight_inequality_weighted_index_constructions_3 etale_and_subring em e h1 (fun κ c v => (hc κ c v).2.1) left_kernel_of_one_minus_eps kernel_nonzero
  rw [Fintype.sum_bool] at hb
  exact (add_comm _ _).trans_le hb

end
end entropy_decomposition_determinant.circuit_complexity_encoding
