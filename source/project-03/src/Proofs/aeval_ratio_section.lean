module
public import Proofs.hyperbolic_graph_cover

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aeval_ratio_derivative_power (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace hyperbolic_graph_data

variable (σ : hyperbolic_graph_data) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.poly_degree_bound_structure → k[X][Y])

abbrev specialized_aeval_ratio (w : ℕ) (u : k[X][Y]) : K := aeval_ratio_derivative_power ξ υ (G σ.base_point_of_sigma) σ.degree_param_map_ring_hom_group w u

abbrev section_aeval_ratio (s : σ.poly_degree_bound_structure) : K := σ.specialized_aeval_ratio ξ υ G (σ.wt s) (N s)

def triple_section_aeval_ratio (c : σ.Γ) (j : Fin 3) : K := σ.specialized_aeval_ratio ξ υ G 4 (N (σ.s c j))

abbrev eval_at_gamma (c : σ.Γ) : K := ratio_first_second (σ.triple_section_aeval_ratio ξ υ G N c)

abbrev eval2_at_gamma (c : σ.Γ) : K := ratio_first_third (σ.triple_section_aeval_ratio ξ υ G N c)

def evaluate_polynomial_at_point (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  aeval_ratio_derivative_power (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) (G c) σ.degree_param_map_ring_hom_group w u *
    dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) ^ w

abbrev is_special_point_at_galois_element (c : σ.Γ) (P : place_type_measure_minkowski_constructions k K) : Prop := valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) (G c) P

structure good_polynomial_conditions_map_ring_hom_group : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.degree_param_map_ring_hom_group
  poly_degree_le_2 : ∀ c, poly_degree_le σ.degree_param_map_ring_hom_group (G c)
  ne_zero : ∀ c, σ.triple_section_aeval_ratio ξ υ G N c 0 ≠ 0
  half_module : ∀ c, transcendental_pair_structure (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) (G c)
  coordinate_field_transcendental_separable : ∀ c, dual_separation_condition k (σ.eval_at_gamma ξ υ G N c)
  eval_at_gamma_eq : σ.eval_at_gamma ξ υ G N σ.base_point_of_sigma = ξ
  eval2_at_gamma_eq : σ.eval2_at_gamma ξ υ G N σ.base_point_of_sigma = υ

variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K]

structure extended_polynomial_valuation_conditions : Prop where
  different_exponent_formula : genus_2 k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.degree_param_map_ring_hom_group
  adjoin_subalgebra : ∀ c, full_triple_polynomial_structure (((4 : ℕ) : ℤ) • finsupp_valuation k ξ) (σ.triple_section_aeval_ratio ξ υ G N c) (G c)
  eval_at_gamma_eq : σ.eval_at_gamma ξ υ G N σ.base_point_of_sigma = ξ
  eval2_at_gamma_eq : σ.eval2_at_gamma ξ υ G N σ.base_point_of_sigma = υ
  mem : ∀ s, σ.section_aeval_ratio ξ υ G N s ∈ def_zsmul_submodule k ξ (σ.wt s)
  cover : ∀ P, σ.is_special_point_at_galois_element ξ υ G N (σ.base 0) P ∨ σ.is_special_point_at_galois_element ξ υ G N (σ.base 1) P
  valuation_extension_implies_opaque_prop : ∀ P : place_type_measure_minkowski_constructions k K, -1 ≤ P.valuation_log_val ξ

variable {σ}

structure evaluation_consistency_structure (x : σ.constraint_type_map_ring_hom_group → k) (ξ υ : K) : Prop extends σ.extended_polynomial_valuation_conditions ξ υ (eqn_poly x) (num_poly_base x) where
  value : ∀ c s, σ.section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) s =
    σ.evaluate_polynomial_at_point ξ υ (eqn_poly x) (num_poly_base x) c (σ.wt s) (num_poly x c s)

end hyperbolic_graph_data

variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K]

structure tower_data_linear_recurrence_and_polynomial_bounds.branch_data_conditions {σ : hyperbolic_graph_data} (β : tower_data_linear_recurrence_and_polynomial_bounds σ) (ξ : K) (h : σ.poly_degree_bound_structure → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  coordinate_field_transcendental_separable : dual_separation_condition k (aeval ξ π)
  valuation_extension_implies_opaque_prop : ∀ P : place_type_measure_minkowski_constructions k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    valuation_via_derivation k (aeval ξ π) P = 0
  over_set_definition : ∀ (P : place_type_measure_minkowski_constructions k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.degree_param_map_ring_hom_group * β.d), P.valuation_log_val (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      valuation_via_derivation k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.valuation_log_val (h β.eta) + σ.wt β.eta * finsupp_valuation k ξ P = 1 ∧
      valuation_exponential_condition ((σ.wt (β.top i e) : ℤ) • finsupp_valuation k ξ) (h (β.top i e)) P ∧
      valuation_exponential_condition ((σ.wt (β.bot i e) : ℤ) • finsupp_valuation k ξ) (h (β.bot i e)) P
  infinity : ∀ P : place_type_measure_minkowski_constructions k K, ¬P.1 ξ ≤ 1 → P.valuation_log_val ξ = -1 ∧ P.valuation_log_val (aeval ξ π) = -β.d

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
