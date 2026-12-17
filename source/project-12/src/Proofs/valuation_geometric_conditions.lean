import Proofs.valuation_dichotomy_expressions
import Proofs.power_sum_valuation_conds

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

def transcendental_ratio_implies_algebraic_independence_valuation_geometric_conditions : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), transcendental_degree_one_with_rational_algebraic ℂ L → kaehler_differential_rank ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  valuation_divisibility_property_valuation_dichotomy_main ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → valuation_derivation_core.eighth_power_decomposition fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : complex_structure_derivation_valuation_complex 2 K F D)
def valuation_admissibility_condition (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := theory_with_continuous_lub K v ∧ (∃ t, valuation_int_part (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, valuation_int_part (S.w d g) = valuation_int_part (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def global_zeta_properties {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, theory_with_continuous_lub K v → (∃ g ∈ B, valuation_int_part (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    valuation_admissibility_condition (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def finite_cover_existence_valuation_geometric_conditions : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : search_tree_structure D B T, global_zeta_properties C
def def_property_L_Theta (L Θ : Γ) : Prop := L ≠ 0 ∧ valuation_int_part L = 0 ∧ Θ ≠ 0 ∧ valuation_int_part Θ = 0 ∧ Θ < 1 ∧ One D S.base_valuation S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def seventh_power_bound (L Θ : Γ) : Prop := min_pair_ratio S.base_valuation u = 1 → S.base_valuation (weight_function_sum_of_ratios D u) ^ 7 ≤ S.base_valuation 2 ^ 7 * Θ ^ 4 * L ^ 7
def def_upper_bound_property (Θ : Γ) : Prop := def_case_split_term D S.base_valuation u ≤ S.base_valuation 2 ^ 4 * Θ ^ 2 ∧ ∀ d, def_case_split_term D (S.w d) u ≤ S.base_valuation 2 ^ 4 * Θ ^ 2
def edge_valuation_bound (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [sorted_index_map (S.w d) u, swap_last_two (sorted_index_map (S.w d) u)],
  valuation_int_part (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.base_valuation 8 ^ 4 * Θ ^ 2
end

def single_element_property_scheme (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    complex_structure_derivation_valuation_complex 2 K F D → Γ → Prop) : Prop :=
  type_c fun {K F} _ _ _ D u => ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) L Θ, def_property_L_Theta u S L Θ → P u S Θ

def degree_seven_to_eight_transfer : Prop := type_c fun {K F} _ _ _ D u => derivation_kernel_condition D → transcendental_degree_one_with_rational_algebraic K F → finite_cover_existence_valuation_geometric_conditions D →
  valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ e = 8
def prime_two_cover_property : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : full_covering_structure l D), A.approximation_conditions_one_point_action_gl_transform → derivation_kernel_condition D → finite_cover_existence_valuation_geometric_conditions D
def p_adic_cover_property : Prop := schanuel_constants fun p _ F _ _ D => p = 2 → derivation_kernel_condition D ∧ transcendental_degree_one_with_rational_algebraic (PadicAlgCl p) F ∧ finite_cover_existence_valuation_geometric_conditions D
def existence_from_valuation_bound : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => ∀ x, valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation u < valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u →
  ∃ L Θ, ∀ y, def_property_L_Theta u (C.S y) L Θ ∧ seventh_power_bound u (C.S y) L Θ
def nondegenerate_case_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ => def_upper_bound_property u S Θ → (row_op_closed_property u S → S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ def_max_delta_term D S.base_valuation S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ valuation_int_part Y = 0 ∧ Y < max (def_max_delta_term D S.base_valuation S.δ0 u) (S.base_valuation 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, swap_last_two u],
    log_cubed_bound (max (def_delta_applied_term D (S.w d) (S.δ d) b) Y) = log_cubed_bound (max (def_delta_applied_term D S.base_valuation S.δ0 b) Y)
def degenerate_valuation_equality_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ => def_upper_bound_property u S Θ → def_lower_bound_property u S Θ → ¬ row_op_closed_property u S → ∀ b ∈ [u, swap_last_two u],
  def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u → ∀ d, def_delta_applied_term D (S.w d) (S.δ d) b = def_max_delta_term D S.base_valuation S.δ0 u
def degenerate_existence_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ => def_upper_bound_property u S Θ → def_lower_bound_property u S Θ → row_op_closed_property u S →
  ∃ b ∈ [u, swap_last_two u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ def_delta_applied_term D (S.w d) (S.δ d) b = def_max_delta_term D S.base_valuation S.δ0 u
def edge_valuation_divisibility_condition : Prop := single_element_property_scheme fun {K _} _ _ _ {D} u S _ => valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  valuation_direction_compatibility S q (def_set_F_extended D (S.δ d) u) d → ∀ b ∈ [sorted_index_map (S.w d) u, swap_last_two (sorted_index_map (S.w d) u)],
    valuation_int_part (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ valuation_int_part (def_delta_weighted_term D (S.w d) (S.δ d) b) ∧
    (8 ∣ valuation_int_part (S.w d (b 0 / b 1)) → 0 ≤ valuation_int_part (S.w d (b 0 / b 1 * ratio_over_lam D b ^ 8)) ∧
      0 ≤ valuation_int_part (S.w d (b 0 / b 1 * delta_ratio_over_lam D (S.δ d) b ^ 8))) ∧ (valuation_int_part (S.w d (b 0 / b 1)) ≠ 0 →
    def_delta_weighted_term D (S.w d) (S.δ d) b ≠ 0 → valuation_int_part (def_delta_weighted_term D (S.w d) (S.δ d) b) = 0 → valuation_int_part (S.w d (b 0 / b 1)) = 8 ∧
      def_delta_weighted_term D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (ratio_over_lam D b * delta_ratio_over_lam D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def family_property_negation : Prop := type_c fun {K _} _ _ _ D u => valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, def_set_F_generators D u ⊆ B →
  ∀ (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) L Θ, ¬ ∀ x, def_property_L_Theta u (C.S x) L Θ ∧ def_upper_bound_property u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ edge_valuation_bound u (C.S x) Θ d
def auxiliary_decomposition_data_height_bound_specialization : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), transcendental_degree_one_with_rational_algebraic K F → derivation_kernel_condition D → (∀ i, u i ≠ 0) → u 0 = 1 →
  valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => 8 ∣ e) → theory_with_continuous_lub K v → (∃ t, valuation_int_part (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), transcendental_degree_one_with_rational_algebraic K L ∧ kaehler_differential_rank K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ upper_range_set K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def implication_chain_p2_cover : Prop := existence_of_tree → prime_two_valuation_decomposition → commutes_with_binary_op → prime_two_cover_property
def implication_chain_p_adic_cover : Prop := padic_logarithm_existence_derivation_valuation_complex_2 → auxiliary_structure_system_frame → cubic_discriminant_nonzero_implies_property → norm_le_one_case → norm_gt_one_case → prime_two_cover_property → p_adic_cover_property
def main_implication_chain_2_valuation_dichotomy_main_3 : Prop := bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → existence_from_valuation_bound
def implication_chain_family_negation : Prop := nondegenerate_case_property → degenerate_valuation_equality_property → degenerate_existence_property → edge_valuation_divisibility_condition → family_property_negation
def implication_chain_degree_transfer : Prop := bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → existence_from_valuation_bound → edge_valuation_divisibility_condition → family_property_negation → degree_seven_to_eight_transfer
def implication_chain_to_transcendental_ratio : Prop := bounded_valuations_implies_structure_valuation_derivation_framework → polynomial_bound_char_zero → p_adic_cover_property → degree_seven_to_eight_transfer → auxiliary_decomposition_data_height_bound_specialization → valuation_derivation_core.eighth_power_sum_condition → transcendental_ratio_implies_algebraic_independence_valuation_geometric_conditions

end bounded_height_framework.valuation_geometric_conditions
