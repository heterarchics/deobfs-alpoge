import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

structure solution_constraints_structure (F : Type) [Field F] [NumberField F] (r : ℕ) where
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
  block_extract_lower_right : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  idempotent_commutes_with_a : (le_add_dup : 𝓞 F) * a = (∏ j, twisted_action_on_triple j ^ ex r j) * a₂
  prime_bound : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  e_map_i_idempotent : (implies_E : 𝓞 F) * c = (∏ j, nonunit_shift_preserves_nonunit j ^ ex r j) * c₂
  eα : ζ * α = property_B_monotone_in_R
  eβ : ξ * β = block_extract_lower_right
  derivation_mul_valuation_bound_valuation_quadratic_form_bounds : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : le_add_dup ≠ 0 ∧ nb ≠ 0 ∧ implies_E ≠ 0 ∧ property_B_monotone_in_R ≠ 0 ∧ block_extract_lower_right ≠ 0 ∧ M₀ ≠ 0

namespace solution_constraints_structure
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r)
def M₁ : ℤ := R.property_B_monotone_in_R ^ r * R.block_extract_lower_right ^ r * R.le_add_dup * R.nb * R.implies_E
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.twisted_action_on_triple j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.nonunit_shift_preserves_nonunit j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.block_extract_lower_right : 𝓞 F) ^ r * R.nb * R.implies_E * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.property_B_monotone_in_R : 𝓞 F) ^ r * R.le_add_dup * R.implies_E * R.b₂
def c₁ : 𝓞 F := (R.property_B_monotone_in_R : 𝓞 F) ^ r * (R.block_extract_lower_right : 𝓞 F) ^ r * R.le_add_dup * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.twisted_action_on_triple j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.nonunit_shift_preserves_nonunit j ^ (ex r j - 1))
end solution_constraints_structure

def solution_vector {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r) : lie_algebra_basis_structure r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.twisted_action_on_triple, R.ub, R.nonunit_shift_preserves_nonunit] vj.1 vj.2

def height_bound_condition_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → log_house (∏ j, u j ^ k j) ≤ log_house y + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F) ∧
    (1 - 2 / (r : ℝ)) * local_height_weight y - ideal_log_norm_sum (Ideal.span {y}) ≤ local_height_weight (∏ j, u j ^ (ex r j - 1))

def auxiliary_bound_condition_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F ∧ log_house (y * ζ ^ r) ≤ local_height_weight y / finrank ℚ F + r * discr_log_bound_height_bound_monomial_system F ∧
    log_house α ≤ log_house y / r + finrank ℚ F * discr_log_bound_height_bound_monomial_system F

structure good_record_structure {F : Type} [Field F] [NumberField F] {r : ℕ} (R : solution_constraints_structure F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  quarter_min : log_house R.c ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F
  mul_e2_eq_self : log_house R.a ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1)
  sign_form : log_house (R.c - R.a) ≤ diophantine_approximation_height_bounds.ht X + discr_log_bound_height_bound_monomial_system F + (3 * finrank ℚ F + 1) + 1
  implies_E : finrank ℚ F * (diophantine_approximation_height_bounds.ht X - (3 * finrank ℚ F + 1)) ≤ local_height_weight R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  max_distance : ideal_log_norm_sum (Ideal.span {R.a}) + ideal_log_norm_sum (Ideal.span {R.c - R.a}) + ideal_log_norm_sum (Ideal.span {R.c}) ≤
    finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height X + 3 * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F)
  property_B_monotone_in_R : height_bound_condition_algebraic_height_and_house_bound r R.twisted_action_on_triple R.le_add_dup R.a
  block_extract_lower_right : height_bound_condition_algebraic_height_and_house_bound r R.ub R.nb (R.c - R.a)
  sc : height_bound_condition_algebraic_height_and_house_bound r R.nonunit_shift_preserves_nonunit R.implies_E R.c
  aux_bound_2 : auxiliary_bound_condition_algebraic_height_and_house_bound r R.ζ R.α R.property_B_monotone_in_R R.a
  aux_bound_height_house : auxiliary_bound_condition_algebraic_height_and_house_bound r R.ξ R.β R.block_extract_lower_right (R.c - R.a)
  log_m0_bound : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F
  house_bound_2 : log_house R.s₀ ≤ finrank ℚ F * log_house R.c + base_degree_bound_algebraic_height_and_house_bound (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F

def existence_of_good_record : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : solution_constraints_structure F r, good_record_structure R X

def polynomial_relations_hold : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : solution_constraints_structure F r) (i : Fin 7),
  aeval (solution_vector R) (rel r i) = 0

def height_lower_bound_conclusion : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : solution_constraints_structure F r),
  good_record_structure R X → δ * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤ diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X →
  (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X →
  solution_constraints (finrank ℚ F) r δ (diophantine_approximation_height_bounds.ht X) (extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F) (solution_vector R)

def component_height_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : solution_constraints_structure F r),
  good_record_structure R X → (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X →
  (∀ x, log_house (solution_vector R x) ≤ 10 * finrank ℚ F * diophantine_approximation_height_bounds.ht X) ∧
  (∀ x ∈ ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.a, lie_algebra_basis_structure.b, lie_algebra_basis_structure.c} : Set (lie_algebra_basis_structure r)), log_house (solution_vector R x) ≤ diophantine_approximation_height_bounds.ht X + extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F) ∧
  (log_house (solution_vector R lie_algebra_basis_structure.property_z_monotone_in_R) ≤ diophantine_approximation_height_bounds.ht X / r + extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F ∧
    log_house (solution_vector R lie_algebra_basis_structure.restrict_last_coords) ≤ diophantine_approximation_height_bounds.ht X / r + extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F) ∧
  log_house (solution_vector R lie_algebra_basis_structure.m) ≤ extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F

def main_height_bound_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : solution_constraints_structure F r),
  good_record_structure R X → δ * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤ diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X →
  (extended_degree_bound (finrank ℚ F) r : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X →
  solution_vector R lie_algebra_basis_structure.c ≠ 0 ∧ solution_vector R lie_algebra_basis_structure.m ≠ 0 ∧
  finrank ℚ F * (diophantine_approximation_height_bounds.ht X - extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F) ≤ one_le_pow_2 (Algebra.norm ℤ (solution_vector R lie_algebra_basis_structure.c)) ∧
  finrank ℚ F * (log_house (solution_vector R lie_algebra_basis_structure.coefficient_zero_on_inr) + log_house (solution_vector R lie_algebra_basis_structure.index_three) + diophantine_approximation_height_bounds.ht X * (δ - 6 / r) - extended_degree_bound (finrank ℚ F) r * discr_log_bound_height_bound_monomial_system F) ≤
    one_le_pow_2 (Algebra.norm ℤ (solution_vector R lie_algebra_basis_structure.min_gap_nnreal)) ∧
  one_le_pow_2 (Algebra.norm ℤ (solution_vector R lie_algebra_basis_structure.min_gap_nnreal)) ≤ 10 * finrank ℚ F * diophantine_approximation_height_bounds.ht X

def diophantine_implication_chain_algebraic_height_and_house_bound : Prop := diophantine_approximation_existence_algebraic_height_and_house_bound → three_ideal_height_bound → matrix_split_data → unit_multiple_existence → bezout_coefficient_bound_algebraic_height_and_house_bound → existence_of_good_record
def hypothesis_implies_single_implication : Prop := height_axiom_system_algebraic_height_and_house_bound → component_height_bounds
def hypothesis_implies_main_height_bound : Prop := height_axiom_system_algebraic_height_and_house_bound → main_height_bound_prop

end bounded_height_framework.F
