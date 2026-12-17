module
public import Proofs.pair_data_pivot_conditions
public import Proofs.reduction_data_valuation
public import Proofs.charpoly_frame_props

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

def graph_data_with_weight_condition.four_sigma_squared (s : graph_data_with_weight_condition) : ℕ := 4 * s.σ.degree_param_map_ring_hom_group ^ 2

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) (A B : s.σ.Γ)

def ratio_of_coefficients (_C : global_covering_structure la X e) (A B : s.σ.Γ) (j : Fin 3) : X.K :=
  triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la B) j / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la A) 0

def def_witt_vector_element_perturbed_var_map_bounds : X.K := C.ratio_of_coefficients A B 0 ^ s.σ.degree_param_map_ring_hom_group * C.derivative_aeval_at_gamma B

abbrev abbrev_polynomial_in_X : X.F[X] := discriminant_resultant_linear_recurrence_and_polynomial_bounds s.σ.degree_param_map_ring_hom_group (C.G A)

abbrev abbrev_bivariate_polynomial : X.F[X][Y] := (C.build_frame (.inl A)).charpoly_monomial_sum (C.def_witt_vector_element_perturbed_var_map_bounds A B)

abbrev abbrev_inverse_coefficient : X.F := (((C.abbrev_bivariate_polynomial A B).coeff 0).coeff (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group))⁻¹

abbrev abbrev_scaled_polynomial : X.F[X] := Polynomial.C (C.abbrev_inverse_coefficient A B) * (C.abbrev_bivariate_polynomial A B).coeff 0

structure structure_degree_aeval_condition (N : X.F[X][Y]) (u : X.K) : Prop where
  degree_lt : N.degree < s.σ.degree_param_map_ring_hom_group
  eq : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N = u

structure structure_main_properties (P : pair_data_linear_recurrence_and_polynomial_bounds X.F) : Prop where
  num : C.structure_degree_aeval_condition A P.num (C.ratio_of_coefficients A B 1 * C.derivative_aeval_at_gamma A)
  den : C.structure_degree_aeval_condition A P.den (C.ratio_of_coefficients A B 0 * C.derivative_aeval_at_gamma A)
  n_eq : P.n = C.abbrev_polynomial_in_X A ^ s.four_sigma_squared
  nonzero : product_coeff_one P.degree_bound_3 P.term_pdlmzf P.n
  polar : C.structure_degree_aeval_condition A P.poly_ring_2 (aeval (C.eval_at_gamma A) P.n / C.derivative_aeval_at_gamma A ^ s.σ.degree_param_map_ring_hom_group)
  eqn : P.χ = C.abbrev_bivariate_polynomial A B
  lcInv : P.lcInv = C.abbrev_inverse_coefficient A B
  wronskian : C.structure_degree_aeval_condition A P.bivariate_poly (aeval (C.eval_at_gamma A) (P.n * P.def_pushforward_compose_group ^ s.four_sigma_squared) /
    aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) P.den P.num))
  degree_lt : P.a.degree < (P.def_pushforward_compose_group ^ s.four_sigma_squared).degree
  bezout_identity_for_norm_derivative : P.def_pushforward_compose_group ^ s.four_sigma_squared ∣ 1 - P.a * P.n

structure structure_place_reduction_conditions {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : Prop where
  monic : coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) (C.abbrev_scaled_polynomial A B)
  coprime : ∃ m n : (X.place l hl).reduction.base_valuation_subring[X], m.Monic ∧ IsCoprime m n ∧
    m.map (algebraMap _ X.convex_closure) = (C.abbrev_scaled_polynomial A B).map (algebraMap X.F X.convex_closure) ∧
    n.map (algebraMap _ X.convex_closure) = (C.abbrev_polynomial_in_X A).map (algebraMap X.F X.convex_closure)
  frobenius_cancellation_in_valuation_subring : ∀ j, algebraMap X.K X.L (C.ratio_of_coefficients A B j) ∈ (X.place l hl).reduction.W
  h_ratio_2 : (X.place l hl).reduction.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (C.ratio_of_coefficients A B 0)) = 1
  valuation_exponential_formula :
    (X.place l hl).reduction.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap X.K X.L (dual_derivation X.F (C.eval_at_gamma A) (C.eval_at_gamma B))) = 1

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
