import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E

open MvPolynomial elliptic_torsion_conjecture.G

noncomputable section

def congr_ae_exp {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def fin_ge_suffix {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def fin_lt_prefix_10 (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def fin_lt_set_10 (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def t_pow_r_eq (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def mf_from_embedding_finsupp (δ : ℕ) : ℕ := δ ^ 20000

def delta_pow_28 (δ : ℕ) : ℕ := δ ^ 28

def degree_bound_exponent_field_extension_existence_3 (δ : ℕ) : ℕ := δ ^ 27

def height_bound_definition (δ : ℕ) : ℕ := 11 ^ 10 * t_pow_r_eq δ

def leading_var_condition {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ congr_ae_exp j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def lead_condition {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  leading_var_condition j m ∧ 0 < m.totalDegree

def apply_equiv_x {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def minus_endomorphism {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def append_five {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def principal_element_conditions (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → lead_condition j (m j) ∧ (m j).totalDegree ≤ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ (δ ^ 2)

def inverse_polynomial_pair (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def full_solution_conditions {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ inverse_polynomial_pair δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ principal_element_conditions z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def good_hypothesis {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ fin_lt_prefix_10 z → bound_predicate G (mf_from_embedding_finsupp δ) → aeval ξ G ≠ 0

section filtration_transfer_main

variable {cyclotomic_field_class : Type*} [Field cyclotomic_field_class] [CharZero cyclotomic_field_class]

def adjoin_subalgebra_field_extension_existence_3 (z : ℕ) (η : Fin 10 → cyclotomic_field_class) : Subalgebra ℚ cyclotomic_field_class := Algebra.adjoin ℚ (η '' fin_lt_set_10 z)

def adjoin_intermediate_field_field_extension_existence_3 (z : ℕ) (η : Fin 10 → cyclotomic_field_class) : IntermediateField ℚ cyclotomic_field_class :=
  IntermediateField.adjoin ℚ (η '' fin_lt_set_10 z)

def adjoin_intermediate_field_strict (z : ℕ) (η : Fin 10 → cyclotomic_field_class) : IntermediateField ℚ cyclotomic_field_class :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def evaluate_lam_first_half (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) : Fin 5 → cyclotomic_field_class :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def evaluate_lam_second_half (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) : Fin 5 → cyclotomic_field_class :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def difference_of_lam_evaluations (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) : cyclotomic_field_class :=
  evaluate_lam_second_half lam η 0 - evaluate_lam_first_half lam η 0

def global_witt_condition {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (adjoin_subalgebra_field_extension_existence_3 z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (adjoin_intermediate_field_field_extension_existence_3 z η) cyclotomic_field_class ∧ Module.finrank (adjoin_intermediate_field_field_extension_existence_3 z η) cyclotomic_field_class ≤ t_pow_r_eq δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def dual_basis_derivation (z : ℕ) (η : Fin 10 → cyclotomic_field_class) (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def distance_approximation_bounds (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ fin_ge_suffix z, pderiv j (m j)

def psi_alpha (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) : cyclotomic_field_class :=
  aeval η (distance_approximation_bounds z m) * aeval (evaluate_lam_first_half lam η) (poly_g ℤ) * aeval (evaluate_lam_second_half lam η) (poly_g ℤ)

def period_domain_seminorm_axiom_bundle (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) (k : ℕ) : Set cyclotomic_field_class :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / psi_alpha z lam m η ^ k}

end filtration_transfer_main

def first_half_variable (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def second_half_variable (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def weighted_mv_polynomial (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * second_half_variable i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ first_half_variable ((D ℤ)^[j] (X i)) * (second_half_variable 0 - first_half_variable 0) ^ j

def finite_rational_points_property : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ congr_ae_exp j →
    ∀ (L : Type) [Field L] [CharZero L] (p_adic_prime_nonzero : L) (l1 : Fin n → L),
      (p_adic_prime_nonzero ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          p_adic_prime_nonzero + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          leading_var_condition j (bind₁ (apply_equiv_x j c) G)

def substitution_degree_bounds : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (apply_equiv_x j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (minus_endomorphism j c) H).totalDegree = H.totalDegree ∧
    mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ (apply_equiv_x j c) H) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations H * (b + 1) ^ H.totalDegree ∧
    mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ (minus_endomorphism j c) H) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations H * (b + 1) ^ H.totalDegree ∧
    bind₁ (apply_equiv_x j c) (bind₁ (minus_endomorphism j c) H) = H ∧
    bind₁ (minus_endomorphism j c) (bind₁ (apply_equiv_x j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (leading_var_condition j' H → leading_var_condition j' (bind₁ (apply_equiv_x j c) H)) ∧
        pderiv j' (bind₁ (apply_equiv_x j c) H) = bind₁ (apply_equiv_x j c) (pderiv j' H)

def grid_pair : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        full_solution_conditions x z δ ξ lam mu m ∧ good_hypothesis z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) ∧
          ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ

def existence_of_field_extension_field_extension_existence_3 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → full_solution_conditions x z δ ξ lam mu m →
      ∃ (cyclotomic_field_class : Type) (_ : Field cyclotomic_field_class) (_ : CharZero cyclotomic_field_class) (η : Fin 10 → cyclotomic_field_class), global_witt_condition z δ ξ m η

def stability_under_substitution_field_extension_existence_3_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → global_witt_condition z δ ξ m η →
      global_witt_condition z δ (fun i => aeval ξ (minus_endomorphism j c i)) (fun i => bind₁ (apply_equiv_x j c) (m i))
        (fun i => aeval η (minus_endomorphism j c i))

def rational_linear_dependence_field_extension_existence_3 : Prop :=
  ∀ (n z0 T' ω zero_pos_def : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → lead_condition j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ zero_pos_def) →
    T' * (∏ j ∈ fin_ge_suffix (n := n) z0, ((Rel j).coeff 0).totalDegree) * (zero_pos_def + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ zero_pos_def + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ fin_ge_suffix (n := n) z0, A j * Rel j).coeff i = 0

def integer_linear_dependence : Prop :=
  ∀ (n z0 T' ω zero_pos_def h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → lead_condition j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ zero_pos_def) →
    (∀ ι, mv_polynomial_l1_norm_height_bounds_and_derivations (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mv_polynomial_l1_norm_height_bounds_and_derivations ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ fin_ge_suffix (n := n) z0, ((Rel j).coeff 0).totalDegree) * (zero_pos_def + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let structure_admissible_data := Fintype.card I + n * T' * (zero_pos_def + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (structure_admissible_data * (2 * h + structure_admissible_data))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ zero_pos_def + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (structure_admissible_data * (2 * h + structure_admissible_data))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ fin_ge_suffix (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def auxiliary_nat_expression_field_extension_existence_3 (z δ γ : ℕ) : ℕ := (height_bound_definition δ * γ + 1) ^ z * (height_bound_definition δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def coefficient_bound_power (z δ γ β : ℕ) : ℕ := 2 ^ (auxiliary_nat_expression_field_extension_existence_3 z δ γ * (2 * (β * height_bound_definition δ) + auxiliary_nat_expression_field_extension_existence_3 z δ γ))

def polynomial_decomposition_existence_field_extension_existence_3 : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → principal_element_conditions z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → mv_polynomial_l1_norm_height_bounds_and_derivations u ≤ 2 ^ β → mv_polynomial_l1_norm_height_bounds_and_derivations v ≤ 2 ^ β →
      ∃ b : Fin (height_bound_definition δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ fin_lt_prefix_10 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (coefficient_bound_power z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (height_bound_definition δ + 1), b i * u ^ (height_bound_definition δ - i.val) * v ^ i.val = ∑ j ∈ fin_ge_suffix z, A j * m j

def algebraic_dependence_existence : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → principal_element_conditions z δ m → global_witt_condition z δ ξ m η →
    v.totalDegree ≤ γ → mv_polynomial_l1_norm_height_bounds_and_derivations v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (height_bound_definition δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ fin_lt_prefix_10 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (coefficient_bound_power z δ γ β : ℤ)) ∧
        ∑ i : Fin (height_bound_definition δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def valuation_bound_on_evaluation_field_extension_existence_3 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → principal_element_conditions z δ m → global_witt_condition z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def valuation_bound_transcendental_field_extension_existence_3 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), valuation_admissibility_height_bounds_and_derivations (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def nonvanishing_construction : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), good_function_structure_probabilistic_independence_bounds y → good_function_structure_probabilistic_independence_bounds q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m → good_hypothesis z δ ξ →
    ∀ (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (η : Fin 10 → cyclotomic_field_class), global_witt_condition z δ ξ m η →
      aeval (evaluate_lam_first_half lam η) (height_zero_real ℤ) = 0 ∧ aeval (evaluate_lam_second_half lam η) (height_zero_real ℤ) = 0 ∧ difference_of_lam_evaluations lam η ≠ 0 ∧
        aeval (evaluate_lam_first_half lam η) (poly_g ℤ) ≠ 0 ∧ aeval (evaluate_lam_second_half lam η) (poly_g ℤ) ≠ 0 ∧ aeval η (distance_approximation_bounds z m) ≠ 0

def unique_derivation_existence_field_extension_existence_3_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class),
    global_witt_condition z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class, dual_basis_derivation z η d i

def derivation_represented_by_polynomial_field_extension_existence_3_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class)
    (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (i : Fin 10),
    1 ≤ δ → principal_element_conditions z δ m → global_witt_condition z δ ξ m η → aeval η (distance_approximation_bounds z m) ≠ 0 → i.val < z → dual_basis_derivation z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (distance_approximation_bounds z m) * d (η j) = aeval η G

def filtered_ideal_structure_field_extension_existence_3_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class),
    1 ≤ δ → inverse_polynomial_pair δ lam mu → principal_element_conditions z δ m → global_witt_condition z δ ξ m η → psi_alpha z lam m η ≠ 0 →
      (∀ k, (0 : cyclotomic_field_class) ∈ period_domain_seminorm_axiom_bundle z δ lam m η k ∧
        ∀ φ ψ, φ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k → ψ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k →
          φ + ψ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k ∧ -φ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k → ψ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k' → φ * ψ ∈ period_domain_seminorm_axiom_bundle z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → period_domain_seminorm_axiom_bundle z δ lam m η k ⊆ period_domain_seminorm_axiom_bundle z δ lam m η k') ∧
      (∀ (d : Derivation ℚ cyclotomic_field_class cyclotomic_field_class) (i : Fin 10), i.val < z → dual_basis_derivation z η d i →
        ∀ k φ, φ ∈ period_domain_seminorm_axiom_bundle z δ lam m η k → d φ ∈ period_domain_seminorm_axiom_bundle z δ lam m η (k + 2))

def valuation_bound_on_filtered_level_field_extension_existence_3_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → cyclotomic_field_class) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → inverse_polynomial_pair δ lam mu → principal_element_conditions z δ m → global_witt_condition z δ ξ m η →
    psi_alpha z lam m η ≠ 0 →
    ∀ (nu : AddValuation cyclotomic_field_class (WithTop ℤ)) (π : cyclotomic_field_class), valuation_admissibility_height_bounds_and_derivations (κ := adjoin_intermediate_field_strict z η) (η w) nu π →
      ∀ φ ∈ period_domain_seminorm_axiom_bundle z δ lam m η 20, φ ≠ 0 →
        ((-(degree_bound_exponent_field_extension_existence_3 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((degree_bound_exponent_field_extension_existence_3 δ : ℕ) : ℤ) : WithTop ℤ)

def height_bound_main_field_extension_existence_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (cyclotomic_field_class : Type) [Field cyclotomic_field_class] [CharZero cyclotomic_field_class]
    (η : Fin 10 → cyclotomic_field_class) (d : Fin 10 → Derivation ℚ cyclotomic_field_class cyclotomic_field_class),
    1024 ≤ δ → full_solution_conditions (append_five y q) z δ ξ lam mu m → global_witt_condition z δ ξ m η →
    (∀ i : Fin 10, i.val < z → dual_basis_derivation z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (evaluate_lam_first_half lam η 0) = 0) →
      weighted_sum_sieve_parameters_and_approximation (y 0) ≤ (mf_from_embedding_finsupp δ : ℝ)

end

end elliptic_torsion_conjecture.E
