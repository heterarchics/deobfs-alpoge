module

public import Proofs.circuit_complexity_encoding_6
import Proofs.multilinear_complexity_bounds
import Proofs.weight_inequality_bound
import Proofs.cardinality_bound_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev integer_valued_function (J coproduct_type : Type) (x w : ℕ) := J × ((Bool ⊕ coproduct_type) ⊕ fiber_structure x w) ⊕ Bool × J × fiber_structure x w

def recursive_construction_property (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s C : ℕ) : Prop := ∀ (J coproduct_type : Type) [Fintype J] [Fintype coproduct_type] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card coproduct_type ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' bounded_height_hom_structure dimension_parameters : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype bounded_height_hom_structure) (_ : Fintype dimension_parameters)
    (F₁ : (integer_valued_function J coproduct_type x w → F) → (A₁ → F) → weight_data) (continuity_law_structure : ((integer_valued_function J coproduct_type x w ⊕ A₁) ⊕ A₂ → F) → weight_data)
    (r : ((integer_valued_function J coproduct_type x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → bounded_height_hom_structure → A₁) (f₂ : Bool → bounded_height_hom_structure → A₂) (nm : ((integer_valued_function J coproduct_type x w ⊕ A₁) ⊕ A₂ → F) → dimension_parameters → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card bounded_height_hom_structure ≤ C * N ∧ card dimension_parameters ≤ C * N * (τ + 1) ∧
    is_pi_partial_homeomorph (C * N * (s + w)) continuity_law_structure ∧ (∀ z, support_in_range i (i + 2) (continuity_law_structure z) ∧ hermitian_norm D (continuity_law_structure z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, depends_on_single_coord (r · j)) ∧
    subexponential_growth_ultrafilter_limit_independence D i p N (C * N * w) (fun z : integer_valued_function J coproduct_type x w → F => homogeneous_prime_annihilator (fun j => z (.inl j)) *
      is_unit_of_is_unit_submodule (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    subexponential_growth_ultrafilter_limit_independence D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (integer_valued_function J coproduct_type x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => continuity_law_structure (Sum.elim (Sum.elim z.1 z.2) a) * homogeneous_prime_annihilator (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, main_sieve_estimate (Sum.elim (fun _ => false) fun q : Bool × J × fiber_structure x w => q.1 == h) (b h)
        fun z : integer_valued_function J coproduct_type x w → F => ∑ a₁, ∑ a₂, is_unit_of_is_unit_submodule (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (continuity_law_structure (Sum.elim (Sum.elim z a₁) a₂) * homogeneous_prime_annihilator (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → continuity_law_structure z * homogeneous_prime_annihilator (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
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
  have n1 := polynomial_power_inequality_witt_vector_valuation_filtration_3 (C₁ := C₁) (s := s) (x := x) (w := w) left_kernel_of_one_minus_eps
  have real_combined_power_bound := approximation_conjugate_bound (C₁ := C₁) (s := s) (x := x) (w := w) left_kernel_of_one_minus_eps
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have period_matrix_col0 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose continuity_law_structure t1 t2 bound_on_bind_one_pow_height_bound_parameters using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J coproduct_type N k τ left_kernel_of_one_minus_eps hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨cylinder_indicator⟩ := Function.Embedding.nonempty_of_card_le (α := coproduct_type) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := nested_sum_type_x x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (is_real_vector x) ⊕ bool_prod_fin_succ2 x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have matrix_product_identity_with_ratios : core_bound_hypothesis_weighted_index_constructions_2 continuity_law_structure (N * w / (2 * (x + 2))) := fun κ c v α => ((bound_on_bind_one_pow_height_bound_parameters κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [modified_energy_functional]; push_cast; ring))
  refine ⟨index_type_main J x w, index_type_option J (Fin (τ + C₁)) x w, pointwise_equivariance J x, bounded_height_hom_structure J x, dimension_parameters J coproduct_type x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, power_series_fraction_ring A, adjoined_subalgebra A continuity_law_structure, threshold_count cylinder_indicator em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (inject_uniform_coefficient_into_indexed_sum q), (combined_index_type_cardinality_bound left_kernel_of_one_minus_eps (by omega) (by omega)).trans (by gcongr), card_pointwise_equivariance_bound left_kernel_of_one_minus_eps,
    (card_vector_space_over_unit_bound left_kernel_of_one_minus_eps).trans (Nat.mul_le_mul_right _ (by omega)), (card_bound_weighted_index_constructions_2 left_kernel_of_one_minus_eps hT).trans (by gcongr),
    degree_monotone_circuit_complexity_encoding (combined_complexity_bound_weighted_index_constructions r1 t1) (n1 (by omega)), fun z => (degree_and_size_bound_combined r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two real_combined_power_bound.1), evaluation_well_defined_pointwise cylinder_indicator em e, (bounded_rank_factorization_under_hypotheses real_inequality_convexity zmod4_eval_ring_hom etale_lifting_2).mono left_kernel_of_one_minus_eps (Nat.zero_le _),
    (multilinear_map_extension_bound continuity_law_structure cylinder_indicator em e zmod4_eval_ring_hom r2 fun κ c v => (bound_on_bind_one_pow_height_bound_parameters κ c v).1).mono ?_ real_combined_power_bound.2, function_agreement_on_components_weighted_index_constructions_2 cylinder_indicator em e, fun ν =>
    ⟨_, bounded_count_of_extensions continuity_law_structure cylinder_indicator em e real_inequality_convexity zmod4_eval_ring_hom invariant_poly_extension matrix_product_identity_with_ratios (fun κ c v => (bound_on_bind_one_pow_height_bound_parameters κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_eq_2x_plus_4, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := main_weight_inequality_weighted_index_constructions_2 cylinder_indicator em e zmod4_eval_ring_hom (fun κ c v => (bound_on_bind_one_pow_height_bound_parameters κ c v).2.1) left_kernel_of_one_minus_eps h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
