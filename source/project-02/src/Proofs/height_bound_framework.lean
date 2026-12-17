module
public import Proofs.poly_height_lower_bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

def q_t_bound (q t : ℕ) : ℕ := 6 * q * (t + 1)
def s_q_t_bound (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def composite_bound_height_bound_framework_4 (s m κ d q t : ℕ) : ℕ := global_bound_constant d q (q_t_bound q t) s (s_q_t_bound s q t) m κ
def height_error_bound (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d + 2 * Q + 1) * cF d q (q_t_bound q t) + J₀ + Q + 1

def piecewise_weight_function (q r : ℕ) (h o A J : ℝ) (w : move_type r → ℝ) (x : move_type r) : ℝ :=
  if x = move_type.index_zero_index_type_constructors_3 ∨ x = move_type.index_one_index_type_constructors_3 then (h + o) / J
  else if x = move_type.beta then (q * h - A + o) / (r * J)
  else if x = move_type.index_type_constructor then (A + o) / J else w x

def scaling_factor_expression (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * bound_q_m q m + 9 * d * q) * h

def main_bound_proposition_zero : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : move_type (q_t_bound q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * bound_q_s_l_m q s (s_q_t_bound s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) 0 ∧
    weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) 0 +
        1 / (composite_bound_height_bound_framework_4 s m κ d q t : ℝ) ≤
      bound_s_l_m_alt s (s_q_t_bound s q t) m *
        (d * (bound_q_m q m * (h - o) + (1 - 2 / (q_t_bound q t : ℝ)) * A - N - o) / scaling_factor_expression d q m h)

def main_bound_proposition_general : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : move_type (q_t_bound q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) j ∧
      weight_function_diophantine_complexity_bounds d q (q_t_bound q t) s (s_q_t_bound s q t) m κ (piecewise_weight_function q (q_t_bound q t) h o A (scaling_factor_expression d q m h) w) j +
          1 / (composite_bound_height_bound_framework_4 s m κ d q t : ℝ) ≤
        power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ j * (d * (h - o) / scaling_factor_expression d q m h)

def power_sum_coefficient_bounds : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, power_sum_coefficient_sequence d q s (s_q_t_bound s q t) m κ j ≤ composite_bound_height_bound_framework_4 s m κ d q t) ∧
    Fintype.card (move_type (q_t_bound q t)) ≤ composite_bound_height_bound_framework_4 s m κ d q t ∧ 5 ≤ composite_bound_height_bound_framework_4 s m κ d q t ∧ d + 1 ≤ composite_bound_height_bound_framework_4 s m κ d q t ∧
    m + 1 ≤ composite_bound_height_bound_framework_4 s m κ d q t ∧ q + (q_t_bound q t) ^ 4 + bound_q_m q m + 1 ≤ composite_bound_height_bound_framework_4 s m κ d q t ∧
    2 ≤ q_t_bound q t ∧ 5 * s + 2 ≤ s_q_t_bound s q t ∧
    10 * d * (2 * bound_q_m q m + 9 * d * q) ≤ composite_bound_height_bound_framework_4 s m κ d q t

def schwartz_lemma_statement : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (constraint_vector R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def log_house_valuation_properties : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, log_house (G.coeff c) ≤ o) → r * negation_vector s₀ ≤ o → negation_vector n₀ ≤ o → negation_vector M ≤ o →
    ∀ i c, log_house ((constraint_vector (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def map_commutes_constructions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : WittVectorDataStructure p K d q),
    (∀ i, L.submodule_2 i = map (σ i) G) → (∀ i, L.witt_vector_data i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* computable_with_exp_bound K (constant_level_map d r m))).comp (σ x.2))
        (fun y => teichm_ller_lift p (constant_level_map d r m) K (y, x.2)) (constraint_vector (𝓞 F) r K' G s₀ n₀ M x.1)) =
      polynomial_evaluation_map_height_bound_framework_4 p K d r m (L.obstruction_set r K')

def existence_of_lifting : Prop :=
  dehomogenize_homogeneous_coefficients → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ h_delta_8 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = eval_two_var_poly G 0 1 * h_delta_8 →
      u * dehomogenize_mvpoly G + w * Polynomial.derivative (dehomogenize_mvpoly G) = Polynomial.C h_delta_8 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : WittVectorDataStructure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d q, (∀ i, L.submodule_2 i = map (σ i) G) ∧
        ∀ i, L.witt_vector_data i = ![(s₀ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), n₀, M]

def nonvanishing_evaluation_height_bound_framework_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (z : move_type r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z move_type.index_zero_index_type_constructors_3) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_level_map d r m) (fun x => σ x.2 (z x.1))
      (map_stab p (constant_level_map d r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, X (move_type.index_zero_index_type_constructors_3, i) ^ e i)) ≠ 0

def approximation_data_dual_basis_matrix_structure : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, number_field_generator_property cF → over_product_case → dehomogenize_homogeneous_coefficients → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    main_existence_property_height_bound_framework_4 q s (s_q_t_bound s q t) m κ →
    number_field_smoothness d (move_type (q_t_bound q t)) (Fin 5) (m + 1) (d + 1) (composite_bound_height_bound_framework_4 s m κ d q t) J₀ Q →
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (height_error_bound cF s m d q t J₀ Q)

def prop_four_hypothesis_chain : Prop :=
  main_bound_proposition_zero → main_bound_proposition_general → power_sum_coefficient_bounds → schwartz_lemma_statement → log_house_valuation_properties → map_commutes_constructions → existence_of_lifting → nonvanishing_evaluation_height_bound_framework_4 → approximation_data_dual_basis_matrix_structure

end bounded_height_framework.height_bound_framework
