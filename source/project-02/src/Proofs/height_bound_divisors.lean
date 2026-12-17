module
public import Proofs.place_norm_weight_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness
open NumberField Module TopologicalSpace

def height_bound_with_degree_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ) (D : Fin p → V.divisor_data),
    K.weight_function_structure → A.adjoin_is_algebraic_valuation_implication_chain_2 → (∀ i, (D i).stalk_condition_at_closed_points) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (discr_log_bound_height_bound_monomial_system : Fin p → V.real_valued_invariant),
    K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope → (∀ i, (D i).bounded_height_function (discr_log_bound_height_bound_monomial_system i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (j : T → Fin p),
      def_index_map.log_height_with_one P + (∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.cone_height)) / finrank k F ≤ discriminant_ratio_log k F + ε * lambda_slope.log_height_with_one P + C

def height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ) (D : Fin p → V.divisor_data),
    K.weight_function_structure → A.adjoin_is_algebraic_valuation_implication_chain_2 → (∀ i, (D i).stalk_condition_at_closed_points) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (discr_log_bound_height_bound_monomial_system : Fin p → V.real_valued_invariant),
    K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope → (∀ i, (D i).bounded_height_function (discr_log_bound_height_bound_monomial_system i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (j : T → Fin p),
      def_index_map.log_height_with_one P + (∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.cone_height)) / finrank k F ≤
        ε * lambda_slope.log_height_with_one P + C * (1 + Real.log |(discr F : ℝ)|)

def height_bound_with_sum_divisor_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K D A : V.divisor_data),
    K.weight_function_structure → D.stalk_condition_at_closed_points → A.adjoin_is_algebraic_valuation_implication_chain_2 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (valuation_subring_data_reduced_basis_valuation k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
    K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    def_index_map.log_height_with_one P + discr_log_bound_height_bound_monomial_system.normalized_sum_split_places P S ≤ discriminant_ratio_log k F + ε * lambda_slope.log_height_with_one P + C

def height_bound_pair_of_divisors_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K D A : V.divisor_data),
    K.weight_function_structure → D.stalk_condition_at_closed_points → A.adjoin_is_algebraic_valuation_implication_chain_2 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (valuation_subring_data_reduced_basis_valuation k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
    K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    def_index_map.log_height_with_one P + discr_log_bound_height_bound_monomial_system.log_height_with_one P ≤ discr_log_bound_height_bound_monomial_system.normalized_height_sum P S + discriminant_ratio_log k F + ε * lambda_slope.log_height_with_one P + C

def height_bound_universal : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K D A : V.divisor_data),
    K.weight_function_structure → D.stalk_condition_at_closed_points → A.adjoin_is_algebraic_valuation_implication_chain_2 → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (valuation_subring_data_reduced_basis_valuation F))
    (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant), K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope →
  ∃ C : ℝ, ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    def_index_map.log_height_with_one P + (∑ w ∈ S, discr_log_bound_height_bound_monomial_system F P w) / finrank k F ≤ ε * lambda_slope.log_height_with_one P + C

end bounded_height_framework.distance_completeness
