import Proofs.valuation_geometric_conditions

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

def def_valuation_geometric_conditions_2 : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ exists_small_pair D (C.S x).base_valuation u) →
  (∀ x d m i, (C.S x).w d (u m) < norm_sup ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = norm_sup ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ valuation_int_part L = 0 ∧ ∀ x, (∀ i, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u) →
    (∀ i j, i ≠ j → (C.S x).base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) = L) ∧ (C.S x).base_valuation (weight_function_sum_of_ratios D u) ≤ (C.S x).base_valuation 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).base_valuation (submodule_x D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def def_valuation_geometric_conditions_3 : Prop := type_c fun {K F} _ _ _ D u => transcendental_degree_one_with_rational_algebraic K F → valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : search_tree_structure D B T) L Θ, def_set_F_generators D u ⊆ B → (∀ δ q, def_set_F_extended D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, def_property_L_Theta u (C.S x) L Θ ∧ seventh_power_bound u (C.S x) L Θ) →
    (∃ x d v, valuation_admissibility_condition (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < norm_sup v u ∧
      (v (u 2) = v (u 3) → v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, valuation_admissibility_condition (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, to_fin_conversion v u i = 0 ∨ to_fin_conversion v u i = 8) ∨
      ∀ x, def_upper_bound_property u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ edge_valuation_bound u (C.S x) Θ d
def condition_valuation_geometric_conditions_2 : Prop := bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → def_valuation_geometric_conditions_2
def condition_valuation_geometric_conditions_3 : Prop := edge_valuation_divisibility_condition → def_valuation_geometric_conditions_3

end bounded_height_framework.valuation_geometric_conditions
