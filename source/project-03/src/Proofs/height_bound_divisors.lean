module
public import Proofs.place_norm_weight_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness
open NumberField Module TopologicalSpace

def height_bound_with_degree_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K A : V.divisor_data) (p : ℕ) (D : Fin p → V.divisor_data),
    K.table_frame_compatibility → A.polynomial_growth_condition_kahler_form_growth_conditions → (∀ i, (D i).stalk_condition_at_closed_points) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (discr_log_bound_height_bound_monomial_system : Fin p → V.real_valued_invariant),
    K.bounded_log_height_condition_divisor_valuation_covering_data def_index_map → A.bounded_log_height_condition_divisor_valuation_covering_data lambda_slope → (∀ i, (D i).bounded_log_height_condition_divisor_valuation_covering_data (discr_log_bound_height_bound_monomial_system i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (theory_with_continuous_lub F)) (j : T → Fin p),
      def_index_map.bounded_level_bound P + (∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.local_height_weight)) / finrank k F ≤ discriminant_ratio_log k F + ε * lambda_slope.bounded_level_bound P + C

def height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K A : V.divisor_data) (p : ℕ) (D : Fin p → V.divisor_data),
    K.table_frame_compatibility → A.polynomial_growth_condition_kahler_form_growth_conditions → (∀ i, (D i).stalk_condition_at_closed_points) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (discr_log_bound_height_bound_monomial_system : Fin p → V.real_valued_invariant),
    K.bounded_log_height_condition_divisor_valuation_covering_data def_index_map → A.bounded_log_height_condition_divisor_valuation_covering_data lambda_slope → (∀ i, (D i).bounded_log_height_condition_divisor_valuation_covering_data (discr_log_bound_height_bound_monomial_system i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (theory_with_continuous_lub F)) (j : T → Fin p),
      def_index_map.bounded_level_bound P + (∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.local_height_weight)) / finrank k F ≤
        ε * lambda_slope.bounded_level_bound P + C * (1 + Real.log |(discr F : ℝ)|)

def height_bound_with_sum_divisor_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K D A : V.divisor_data),
    K.table_frame_compatibility → D.stalk_condition_at_closed_points → A.polynomial_growth_condition_kahler_form_growth_conditions → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (theory_with_continuous_lub k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
    K.bounded_log_height_condition_divisor_valuation_covering_data def_index_map → D.bounded_log_height_condition_divisor_valuation_covering_data discr_log_bound_height_bound_monomial_system → A.bounded_log_height_condition_divisor_valuation_covering_data lambda_slope →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    def_index_map.bounded_level_bound P + discr_log_bound_height_bound_monomial_system.normalized_sum_split_places P S ≤ discriminant_ratio_log k F + ε * lambda_slope.bounded_level_bound P + C

def height_bound_pair_of_divisors_valuation_wronskian_derivation_main_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K D A : V.divisor_data),
    K.table_frame_compatibility → D.stalk_condition_at_closed_points → A.polynomial_growth_condition_kahler_form_growth_conditions → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (theory_with_continuous_lub k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
    K.bounded_log_height_condition_divisor_valuation_covering_data def_index_map → D.bounded_log_height_condition_divisor_valuation_covering_data discr_log_bound_height_bound_monomial_system → A.bounded_log_height_condition_divisor_valuation_covering_data lambda_slope →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    def_index_map.bounded_level_bound P + discr_log_bound_height_bound_monomial_system.bounded_level_bound P ≤ discr_log_bound_height_bound_monomial_system.normalized_height_sum P S + discriminant_ratio_log k F + ε * lambda_slope.bounded_level_bound P + C

def height_bound_universal : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K D A : V.divisor_data),
    K.table_frame_compatibility → D.stalk_condition_at_closed_points → A.polynomial_growth_condition_kahler_form_growth_conditions → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (theory_with_continuous_lub F))
    (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant), K.bounded_log_height_condition_divisor_valuation_covering_data def_index_map → D.bounded_log_height_condition_divisor_valuation_covering_data discr_log_bound_height_bound_monomial_system → A.bounded_log_height_condition_divisor_valuation_covering_data lambda_slope →
  ∃ C : ℝ, ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    def_index_map.bounded_level_bound P + (∑ w ∈ S, discr_log_bound_height_bound_monomial_system F P w) / finrank k F ≤ ε * lambda_slope.bounded_level_bound P + C

end bounded_height_framework.distance_completeness
