import Proofs.polynomial_valuation_dichotomy

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)
def ratio_over_lam : F := derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / lam D u
def delta_ratio_over_lam : F := delta_symbol_half D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def elliptic_curve_x_map (c : F) : F := ratio_over_lam D u + D (ratio_over_lam D u) / lam D u + c * ratio_over_lam D u ^ 2
def linear_expression (c : F) : F := δ (ratio_over_lam D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (ratio_over_lam D u) / lam D u + c * ratio_over_lam D u * 2 * delta_ratio_over_lam D δ u
def second_order_wronskian : F := three_by_three_determinant_minor D u (fun i => D (D (u i))) 0
def sorted_index_map : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def def_weighted_product_term : Γ := w (u 0 * u 1 * u 3 * elliptic_curve_x_map D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def def_delta_weighted_term : Γ := w (u 0 * u 1 * linear_expression D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / norm_sup w u ^ 2
def def_case_split_term : Γ := if w (u 2) = w (u 3) then def_weighted_product_term D w (sorted_index_map w u) else def_weighted_product_term D w (swap_last_two (sorted_index_map w u))
def def_delta_applied_term : Γ := def_delta_weighted_term D w δ (sorted_index_map w u)
def def_max_delta_term : Γ := max (def_delta_applied_term D w δ u) (def_delta_applied_term D w δ (swap_last_two u))
def single_map_equivalence_data (Θ : Γ) : Prop := w (u 3) = norm_sup w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * ratio_over_lam D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * delta_ratio_over_lam D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * sum_ratio_term D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (sorted_index_map w u)) = L ∧ w (u 0 + u 1) < norm_sup w u ∧
  single_map_equivalence_data D w δ (sorted_index_map w u) Θ ∧ single_map_equivalence_data D w δ (swap_last_two (sorted_index_map w u)) Θ
def def_set_F_generators : Set F := le_base u ∪ {g | (∃ i j, g = derivative_ratio_valuation_dichotomy_main D (u i / u j)) ∨ g = second_order_wronskian D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def def_set_F_extended : Set F := bounded_integer_span_derivation_valuation_complex 100 (test_list D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  delta_ratio_over_lam D δ (u ∘ σ) :: sum_ratio_term D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [elliptic_curve_x_map D (u ∘ σ) c, linear_expression D δ (u ∘ σ) c])
variable (K) in
def def_property_r_valuation (r : ℤ) (v : Valuation F Γ) : Prop := theory_with_continuous_lub K v ∧ (∃ t, valuation_int_part (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : complex_structure_derivation_valuation_complex 2 K F D)
def def_property_L_Theta (L Θ : Γ) : Prop := L ≠ 0 ∧ valuation_int_part L = 0 ∧ Θ ≠ 0 ∧ valuation_int_part Θ = 0 ∧ Θ ≤ S.base_valuation 2 ∧ One D S.base_valuation S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def def_upper_bound_property (Θ : Γ) : Prop := def_case_split_term D S.base_valuation u ≤ S.base_valuation 8 ^ 4 * Θ ^ 2 ∧ ∀ d, def_case_split_term D (S.w d) u ≤ S.base_valuation 8 ^ 4 * Θ ^ 2
def def_lower_bound_property (Θ : Γ) : Prop := S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ def_max_delta_term D S.base_valuation S.δ0 u ∧ ∀ d, def_max_delta_term D (S.w d) (S.δ d) u ≤ def_max_delta_term D S.base_valuation S.δ0 u
end

def search_tree_structure.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : search_tree_structure D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v boolean_component_weight hb => have ⟨x, d, a, b⟩ := C.marks v boolean_component_weight hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def def_main_statement_1 : Prop := type_c fun {K _} _ _ _ D u => derivation_kernel_condition D → search_tree_exists D → valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, def_property_r_valuation K u 1 v → ∀ v', theory_with_continuous_lub K v' → (∃ t, valuation_int_part (v' t) = 1) → ∑ i, to_fin_conversion v' u i ∣ 8 ∨ ∀ i, to_fin_conversion v' u i = 0
def def_main_statement_7 : Prop := type_c fun {K _} _ _ _ D u => search_tree_exists D → valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ def_property_r_valuation K u 7 v

def single_element_property_scheme (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    complex_structure_derivation_valuation_complex 2 K F D → Γ → Prop) : Prop :=
  type_c fun {K F} _ _ _ D u => ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) L Θ, def_property_L_Theta u S L Θ → P u S Θ
def family_property_scheme (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → complex_structure_derivation_valuation_complex 2 K F D) → Γ → Prop) : Prop :=
  type_c fun {K _} _ _ _ D u => valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, def_set_F_generators D u ⊆ B →
    ∀ (C : search_tree_structure D B fun δ _ => def_set_F_extended D δ u) L Θ, (∀ x, def_property_L_Theta u (C.S x) L Θ) → P u C.S Θ

def valuation_bound_property_valuation_dichotomy_main : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => index_set_condition u C ∅ ∧ ∀ x d k,
  normed_field_to_absolute_value_eq_norm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u
def existence_from_valuation_bound : Prop := core_predicate_holds fun {_ _} _ _ _ {_} u {_} C => ∀ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, def_property_L_Theta u (C.S y) L Θ
def uniform_degree_equality_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, log_cubed_bound (max (def_case_split_term D (S.w d) u) (S.base_valuation 8 ^ 4 * Θ ^ 2)) = log_cubed_bound (max (def_case_split_term D S.base_valuation u) (S.base_valuation 8 ^ 4 * Θ ^ 2))) ∧
  (S.base_valuation 8 ^ 4 * Θ ^ 2 < def_case_split_term D S.base_valuation u → (∀ d, def_case_split_term D (S.w d) u ≤ def_case_split_term D S.base_valuation u) → ∀ d, def_case_split_term D (S.w d) u = def_case_split_term D S.base_valuation u)
def nondegenerate_case_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ => def_upper_bound_property u S Θ → (row_op_closed_property u S → S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ def_max_delta_term D S.base_valuation S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ valuation_int_part Y = 0 ∧ Y < max (def_max_delta_term D S.base_valuation S.δ0 u) (S.base_valuation 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, swap_last_two u],
    log_cubed_bound (max (def_delta_applied_term D (S.w d) (S.δ d) b) Y) = log_cubed_bound (max (def_delta_applied_term D S.base_valuation S.δ0 b) Y)
def degenerate_valuation_equality_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ => def_upper_bound_property u S Θ → def_lower_bound_property u S Θ → ¬ row_op_closed_property u S → ∀ b ∈ [u, swap_last_two u],
  def_delta_applied_term D S.base_valuation S.δ0 b = def_max_delta_term D S.base_valuation S.δ0 u → ∀ d, def_delta_applied_term D (S.w d) (S.δ d) b = def_max_delta_term D S.base_valuation S.δ0 u
def degenerate_existence_property : Prop := single_element_property_scheme fun {_ _} _ _ _ {D} u S Θ => def_upper_bound_property u S Θ → def_lower_bound_property u S Θ → row_op_closed_property u S →
  ∃ b ∈ [u, swap_last_two u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ def_delta_applied_term D (S.w d) (S.δ d) b = def_max_delta_term D S.base_valuation S.δ0 u
def arithmetic_valuation_constraints : Prop := single_element_property_scheme fun {K _} _ _ _ {D} u S _ => valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  valuation_direction_compatibility S q (def_set_F_extended D (S.δ d) u) d → 0 ≤ valuation_int_part (def_case_split_term D (S.w d) u) ∧ ∀ b ∈ [sorted_index_map (S.w d) u, swap_last_two (sorted_index_map (S.w d) u)],
    valuation_int_part (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ valuation_int_part (def_delta_weighted_term D (S.w d) (S.δ d) b) ∧
    (8 ∣ valuation_int_part (S.w d (b 0 / b 1)) → 0 ≤ valuation_int_part (S.w d (b 0 / b 1 * ratio_over_lam D b ^ 8)) ∧
      0 ≤ valuation_int_part (S.w d (b 0 / b 1 * delta_ratio_over_lam D (S.δ d) b ^ 8))) ∧ (valuation_int_part (S.w d (b 0 / b 1)) ≠ 0 →
    (def_delta_weighted_term D (S.w d) (S.δ d) b ≠ 0 → valuation_int_part (def_delta_weighted_term D (S.w d) (S.δ d) b) = 0 → valuation_int_part (S.w d (b 0 / b 1)) = 8 ∧
      def_delta_weighted_term D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (ratio_over_lam D b * delta_ratio_over_lam D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      def_case_split_term D (S.w d) u = S.w d (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (def_case_split_term D (S.w d) u ≠ 0 → valuation_int_part (def_case_split_term D (S.w d) u) = 0 → valuation_int_part (S.w d (b 0 / b 1)) = 8 ∧
      def_case_split_term D (S.w d) u = S.w d (b 0 * b 1 * (ratio_over_lam D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def family_property_alternative : Prop := family_property_scheme fun {_ _} _ _ _ {D _} u S Θ => (∀ x, def_upper_bound_property u (S x) Θ) ∨
  (second_order_wronskian D u ≠ 0 ∧ D (second_order_wronskian D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).base_valuation 2 ^ 7 < Θ)
def family_property_negation : Prop := family_property_scheme fun u S Θ => ¬ ∀ x, def_upper_bound_property u (S x) Θ
def noetherian_fiberwise_analysis : Prop := type_c fun {K _} _ _ _ D u => derivation_kernel_condition D → valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → second_order_wronskian D u ≠ 0 →
  D (second_order_wronskian D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, theory_with_continuous_lub K v → (∃ t, valuation_int_part (v t) = 1) →
    ∑ i, to_fin_conversion v u i ∣ 8 ∨ ∀ i, to_fin_conversion v u i = 0

def main_implication_chain_1_valuation_dichotomy_main_3 : Prop := bounded_index_compression → permutation_existence_from_index_set → no_decrease_univ → no_decrease_pair → empty_index_set_no_divisibility → empty_index_set_all_satisfied_no_divisibility → valuation_bound_property_valuation_dichotomy_main
def main_implication_chain_2_valuation_dichotomy_main_3 : Prop := bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → existence_from_valuation_bound
def main_implication_chain_3_valuation_dichotomy_main_3 : Prop := uniform_degree_equality_property → arithmetic_valuation_constraints → family_property_alternative
def implication_chain_family_negation : Prop := nondegenerate_case_property → degenerate_valuation_equality_property → degenerate_existence_property → arithmetic_valuation_constraints → family_property_negation
def conjunction_of_four_hypotheses_def : Prop := existence_from_valuation_bound → family_property_alternative → family_property_negation → noetherian_fiberwise_analysis → def_main_statement_1 ∧ def_main_statement_7

end bounded_height_framework.valuation_dichotomy_main
