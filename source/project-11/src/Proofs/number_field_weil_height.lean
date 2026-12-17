import Proofs.weil_height_norm_bounds
import Proofs.index_type_convenience

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open _root_.NumberField Module
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

structure number_field_structure_weil_height_bounds (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  twisted_action_on_triple : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  nonunit_shift_preserves_nonunit : Fin (r ^ 2 + 1) → 𝓞 F
  le_add_dup : ℤ
  nb : ℤ
  implies_E : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  property_B_monotone_in_R : ℤ
  eval_sum_poly : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  idempotent_commutes_with_a : (le_add_dup : 𝓞 F) * a = (∏ j, twisted_action_on_triple j ^ ex r j) * a₂
  matrix_dim : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  e_map_i_idempotent : (implies_E : 𝓞 F) * c = (∏ j, nonunit_shift_preserves_nonunit j ^ ex r j) * c₂
  eα : ζ * α = property_B_monotone_in_R
  eβ : ξ * β = eval_sum_poly
  derivation_mul_valuation_bound_valuation_quadratic_form_bounds : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : le_add_dup ≠ 0 ∧ nb ≠ 0 ∧ implies_E ≠ 0 ∧ property_B_monotone_in_R ≠ 0 ∧ eval_sum_poly ≠ 0 ∧ M₀ ≠ 0

namespace number_field_structure_weil_height_bounds

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : number_field_structure_weil_height_bounds F r)

def def_product_int : ℤ := R.property_B_monotone_in_R ^ r * R.eval_sum_poly ^ r * R.le_add_dup * R.nb * R.implies_E

def loc_scale : ℤ := R.M₀ * R.def_product_int

def def_prod_product_constructions_2 : 𝓞 F := ∏ j, R.twisted_action_on_triple j ^ ex r j

def def_prod_ub : 𝓞 F := ∏ j, R.ub j ^ ex r j

def def_prod_product_constructions_3 : 𝓞 F := ∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j

def def_zeta_product_a2 : 𝓞 F := R.ζ ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E * R.a₂

def def_xi_product_b2 : 𝓞 F := R.ξ ^ r * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E * R.b₂

def def_product_c2 : 𝓞 F := (R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.nb * R.c₂

def def_s0_plus_t0_times : 𝓞 F := (R.s₀ + R.t₀) * R.def_zeta_product_a2

def def_t0_times : 𝓞 F := R.t₀ * R.def_xi_product_b2

def def_triple_product_minus_one : 𝓞 F :=
  (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))

private theorem int_cast_product_eq :
    (R.def_product_int : 𝓞 F) = (R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.nb * R.implies_E := by
  push_cast [def_product_int]; ring

private theorem alpha_r_times_product_eq :
    R.α ^ r * (R.def_prod_product_constructions_2 * R.def_zeta_product_a2) = R.def_product_int * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.property_B_monotone_in_R : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have idempotent_commutes_with_a : (R.le_add_dup : 𝓞 F) * R.a = R.def_prod_product_constructions_2 * R.a₂ := R.idempotent_commutes_with_a
  rw [int_cast_product_eq, def_zeta_product_a2]
  linear_combination (R.def_prod_product_constructions_2 * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E * R.a₂) * hz -
    ((R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.nb * R.implies_E) * idempotent_commutes_with_a

private theorem beta_times_product_eq_diff :
    R.β ^ r * (R.def_prod_ub * R.def_xi_product_b2) = R.def_product_int * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.eval_sum_poly : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have matrix_dim : (R.nb : 𝓞 F) * (R.c - R.a) = R.def_prod_ub * R.b₂ := R.matrix_dim
  rw [int_cast_product_eq, def_xi_product_b2]
  linear_combination (R.def_prod_ub * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E * R.b₂) * hx -
    ((R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.implies_E) * matrix_dim

private theorem times_eq_c : R.def_prod_product_constructions_3 * R.def_product_c2 = R.def_product_int * R.c := by
  have e_map_i_idempotent : (R.implies_E : 𝓞 F) * R.c = R.def_prod_product_constructions_3 * R.c₂ := R.e_map_i_idempotent
  rw [int_cast_product_eq, def_product_c2]
  linear_combination -((R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.eval_sum_poly : 𝓞 F) ^ r * R.le_add_dup * R.nb) * e_map_i_idempotent

end number_field_structure_weil_height_bounds

def evaluation_vector_weil_height_bounds {F : Type} [Field F] [NumberField F] {r : ℕ} (R : number_field_structure_weil_height_bounds F r) : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.loc_scale : 𝓞 F) * R.def_prod_product_constructions_2 * R.def_zeta_product_a2,
      (R.loc_scale : 𝓞 F) * R.def_prod_ub * R.def_xi_product_b2, (R.loc_scale : 𝓞 F) * R.def_product_int * R.a,
      (R.loc_scale : 𝓞 F) * R.def_product_int * (R.c - R.a), (R.loc_scale : 𝓞 F) * R.def_product_int * R.c,
      (R.loc_scale : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.def_triple_product_minus_one] i
  | Sum.inr (Sum.inl i) => ![R.def_t0_times * R.def_product_c2, R.def_s0_plus_t0_times * R.def_product_c2,
      R.def_t0_times * R.def_zeta_product_a2 - R.def_s0_plus_t0_times * R.def_xi_product_b2] i
  | Sum.inr (Sum.inr vj) => ![R.twisted_action_on_triple, R.ub, R.nonunit_shift_preserves_nonunit] vj.1 vj.2

theorem aeval_relations_vanish {F : Type} [Field F] [NumberField F] {r : ℕ} (R : number_field_structure_weil_height_bounds F r)
    (i : Fin 7) : MvPolynomial.aeval (evaluation_vector_weil_height_bounds R) (bounded_height_framework.height_bound_monomial_system.rel r i) = 0 := by
  have hμ : (R.loc_scale : 𝓞 F) = R.M₀ * R.def_product_int := by push_cast [number_field_structure_weil_height_bounds.loc_scale]; rfl
  have hA := R.alpha_r_times_product_eq
  have hB := R.beta_times_product_eq_diff
  have hC := R.times_eq_c
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.derivation_mul_valuation_bound_valuation_quadratic_form_bounds
  fin_cases i <;>
    simp [bounded_height_framework.height_bound_monomial_system.rel, bounded_height_framework.height_bound_monomial_system.power_2, bounded_height_framework.height_bound_monomial_system.power_param, evaluation_vector_weil_height_bounds, number_field_structure_weil_height_bounds.def_triple_product_minus_one,
        Fin.prod_univ_three,
      number_field_structure_weil_height_bounds.def_s0_plus_t0_times, number_field_structure_weil_height_bounds.def_t0_times, ← number_field_structure_weil_height_bounds.def_prod_product_constructions_2.eq_1,
      ← number_field_structure_weil_height_bounds.def_prod_ub.eq_1, ← number_field_structure_weil_height_bounds.def_prod_product_constructions_3.eq_1]
  · linear_combination (R.def_prod_product_constructions_2 * R.def_zeta_product_a2) * hμ - (R.def_prod_product_constructions_2 * R.def_zeta_product_a2 * R.def_product_int) * hM -
      (R.def_prod_product_constructions_2 * ((R.s₀ + R.t₀) * R.def_zeta_product_a2)) * hC +
      (R.def_prod_product_constructions_2 * ((R.s₀ + R.t₀) * R.def_zeta_product_a2) - R.def_prod_product_constructions_2 * R.t₀ * R.def_zeta_product_a2) * hB
  · linear_combination (R.def_prod_ub * R.def_xi_product_b2) * hμ - (R.def_prod_ub * R.def_xi_product_b2 * R.def_product_int) * hM -
      (R.def_prod_ub * R.t₀ * R.def_xi_product_b2) * hC +
      (R.def_prod_ub * R.t₀ * R.def_xi_product_b2 - R.def_prod_ub * (R.s₀ + R.t₀) * R.def_xi_product_b2) * hA
  · linear_combination -(R.loc_scale : 𝓞 F) * hA
  · linear_combination -(R.loc_scale : 𝓞 F) * hB
  · ring
  · linear_combination (R.loc_scale : 𝓞 F) * hμ - (R.loc_scale * R.def_product_int : 𝓞 F) * hM

def good_tuple_condition_weil_height_bounds {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      bounded_height_framework.height_bound_monomial_system.log_house (∏ j, u j ^ k j) ≤ bounded_height_framework.height_bound_monomial_system.log_house y + (r : ℝ) ^ 4 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ∧
    (1 - 2 / (r : ℝ)) * log_abs_norm_weil_height_bounds y - ideal_log_abs_norm_weil_height_bounds (Ideal.span {y}) ≤
      log_abs_norm_weil_height_bounds (∏ j, u j ^ (ex r j - 1))

def auxiliary_bound_condition_weil_height_bounds {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧ bounded_height_framework.height_bound_monomial_system.log_house (y * ζ ^ r) ≤ log_abs_norm_weil_height_bounds y /
      finrank ℚ F + r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
    bounded_height_framework.height_bound_monomial_system.log_house α ≤ bounded_height_framework.height_bound_monomial_system.log_house y / r + finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F

structure number_field_structure_weil_height_bounds.weak_weight_structure {F : Type} [Field F] [NumberField F] {r : ℕ} (R : number_field_structure_weil_height_bounds F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  span_2 : bounded_height_framework.height_bound_monomial_system.log_house R.c ≤ diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  mul_e2_eq_self : bounded_height_framework.height_bound_monomial_system.log_house R.a ≤ diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1)
  tower_function_growth_tower_construction : bounded_height_framework.height_bound_monomial_system.log_house (R.c - R.a) ≤ diophantine_approximation_height_bounds.ht X + bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1) + 1
  implies_E : finrank ℚ F * (diophantine_approximation_height_bounds.ht X - (3 * finrank ℚ F + 1)) ≤ log_abs_norm_weil_height_bounds R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  max_distance : ideal_log_abs_norm_weil_height_bounds (Ideal.span {R.a}) + ideal_log_abs_norm_weil_height_bounds (Ideal.span {R.c - R.a}) +
               ideal_log_abs_norm_weil_height_bounds (Ideal.span {R.c}) ≤ finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height X + 3 * (finrank ℚ F *
                   bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)
  property_B_monotone_in_R : good_tuple_condition_weil_height_bounds r R.twisted_action_on_triple R.le_add_dup R.a
  eval_sum_poly : good_tuple_condition_weil_height_bounds r R.ub R.nb (R.c - R.a)
  sc : good_tuple_condition_weil_height_bounds r R.nonunit_shift_preserves_nonunit R.implies_E R.c
  aux_bound : auxiliary_bound_condition_weil_height_bounds r R.ζ R.α R.property_B_monotone_in_R R.a
  aux_bound_height_house : auxiliary_bound_condition_weil_height_bounds r R.ξ R.β R.eval_sum_poly (R.c - R.a)
  log_m0_bound : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
               cubic_bound_constant (finrank ℚ F) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  house_bound_2 : bounded_height_framework.height_bound_monomial_system.log_house R.s₀ ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house R.c + cubic_bound_constant (finrank ℚ F) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
                F

end multivariate_polynomial_homogeneous.weil_height_bounds_2
