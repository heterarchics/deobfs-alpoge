module
public import Proofs.diophantine_approx_bound_3
public import Proofs.power_sum_injectivity
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField Height IsDedekindDomain Real Module MvPolynomial diophantine_approximation_height_bounds

namespace hensel_lift_transcendence

def nonvanishing_partial_sums_height_bound_conjecture_chain_2 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, x i ≠ 0

def log_height_with_unit {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  logHeight (Fin.cons (α := fun _ => F) 1 x) / finrank ℚ F

def arithmetic_height_sum {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i, v.valuation F (x i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def height_bound_property_height_bound_conjecture_chain_2 (n d : ℕ) (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ∑ i, x i = 1 →
    nonvanishing_partial_sums_height_bound_conjecture_chain_2 x → log_height_with_unit x ≤ κ * arithmetic_height_sum x + A * (1 + log |(discr F : ℝ)|)

def general_position_lines {q : ℕ} (l : Fin q → Fin 3 → ℤ) : Prop :=
  (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) ∧
    ∀ s : Finset (Fin q), s.card = 4 → ∀ y : Fin 3 → ℤ, (∀ i ∈ s, l i ⬝ᵥ y = 0) → y = 0

end hensel_lift_transcendence

open hensel_lift_transcendence

def height_bound_conjecture_valuation_height_bounds_5_2 : Prop := ∀ n d : ℕ, ∃ κ A : ℝ, height_bound_property_height_bound_conjecture_chain_2 n d κ A

def vanishing_on_linear_forms : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 7 ≤ q → general_position_lines l →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, squarefree_2 (l i ⬝ᵥ x)) → eval x G = 0

def square_sum_polynomial : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, IsSquare (a ^ 2 + b ^ 2) → IsSquare (b ^ 2 + c ^ 2) → IsSquare (a ^ 2 + c ^ 2) →
      IsSquare (a ^ 2 + b ^ 2 + c ^ 2) → eval ![a ^ 2, b ^ 2, c ^ 2] G = 0

def nonvanishing_homogeneous_polynomial_conjecture : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, (∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → IsSquare (c + i * a + j * b)) → eval ![a, b, c] G = 0

def uniform_growth_implies_height_bound : Prop := uniform_linear_growth_bound → height_bound_conjecture_valuation_height_bounds_5_2

def uniform_growth_implies_vanishing_forms : Prop := uniform_linear_growth_bound → vanishing_on_linear_forms

def uniform_growth_implies_square_sum_polynomial : Prop := uniform_linear_growth_bound → square_sum_polynomial

def implication_to_square_vanishing_polynomial : Prop := uniform_linear_growth_bound → nonvanishing_homogeneous_polynomial_conjecture

namespace hensel_lift_transcendence

def prime_ideal_with_sum_condition {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  P.IsPrime ∧ (∑ i, X i - 1) ∈ P ∧ ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, X i ∉ P

def ideal_vanishes_at_point_height_bound_conjecture_chain_2 {K : Type} [Field K] [CharZero K] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ))
    (x : Fin n → K) : Prop :=
  ∀ p ∈ P, aeval x p = 0

def height_bound_with_discriminant_height_bound_conjecture_chain_2 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (H : MvPolynomial (Fin n) ℚ) (d : ℕ)
    (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ideal_vanishes_at_point_height_bound_conjecture_chain_2 P x →
    nonvanishing_partial_sums_height_bound_conjecture_chain_2 x → aeval x H ≠ 0 → log_height_with_unit x ≤ κ * arithmetic_height_sum x + A * (1 + log |(discr F : ℝ)|)

def wronskian_determinant_diophantine_approximation_framework_2_2 {K : Type} [Field K] [CharZero K] {r : ℕ} (shift_deriv : Basis (Fin r) K (Derivation ℚ K K))
    (u : Fin r → K) : K :=
  (Matrix.of fun i j => shift_deriv j (u i) / u i).det

def pair_encoding_ideal_data {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n) :
    Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = Fin.cons (α := fun _ => Q.K) 1 E ∧
    RingHom.ker (aeval E : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Q.K) = P ∧ ∀ j, Q.g j = ∏ i, X i

def pair_existence_for_special_ideals : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), prime_ideal_with_sum_condition P →
    ∃ (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n), pair_encoding_ideal_data P Q E hM

def pair_wronskian_nonvanishing_height_bound_conjecture_chain_2 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    prime_ideal_with_sum_condition P → pair_encoding_ideal_data P Q E hM → ∀ I : Fin Q.n → Fin n, Q.decomposition_property 1 0 (Q.determinant_ratio (E ∘ I))

def pair_height_compatibility : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    pair_encoding_ideal_data P Q E hM → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), (∀ i, x i ≠ 0) →
      Q.defect_sum (Fin.cons (α := fun _ => F) 1 x ∘ Fin.cast (congrArg (· + 1) hM)) = arithmetic_height_sum x

def pair_embedding_extension : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    pair_encoding_ideal_data P Q E hM → ∀ (N : ℕ) (f : Fin N → Q.K) (U : Q.FinitelyGeneratedSubalgebra f),
      ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
        ideal_vanishes_at_point_height_bound_conjecture_chain_2 P x → aeval x H ≠ 0 → ∃ φ : U.A →ₐ[ℚ] F,
          ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.x_map_in_span_singleton _⟩ = Fin.cons (α := fun _ => F) 1 x i

def log_height_inequality_with_error : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    prime_ideal_with_sum_condition P → pair_encoding_ideal_data P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (intermediate_field_existence_bounded_degree_family_properties : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (intermediate_field_existence_bounded_degree_family_properties I) = Q.determinant_ratio (E ∘ I) * aeval E G ^ e) →
      ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ (H : MvPolynomial (Fin n) ℚ) (C : ℝ), H ∉ P ∧
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ideal_vanishes_at_point_height_bound_conjecture_chain_2 P x →
          nonvanishing_partial_sums_height_bound_conjecture_chain_2 x → aeval x H ≠ 0 →
            logHeight (fun I => aeval x (intermediate_field_existence_bounded_degree_family_properties I)) / d ≤
              arithmetic_height_sum x + ε * log_height_with_unit x + C * (1 + log |(discr F : ℝ)|)

def main_chain_implication_height_bound_conjecture_chain_2 : Prop :=
  uniform_linear_growth_bound → pair_wronskian_nonvanishing_height_bound_conjecture_chain_2 → pair_height_compatibility → pair_embedding_extension → log_height_inequality_with_error

def nonalgebraic_extension_has_nonvanishing_derivation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Set K), s.Finite → IntermediateField.adjoin ℚ s = ⊤ →
    ∀ E : IntermediateField ℚ K, ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ y ∈ E, D y = 0

def vanishing_power_sums_implies_indicator_sum : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (w x : Fin n → K), (∀ m : ℕ, 1 ≤ m → ∑ j, w j ^ m * x j = 0) →
    ∀ c : K, c ≠ 0 → ∑ j, Set.indicator {j | w j = c} x j = 0

def derivation_ratio_field_is_algebraic : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (x : Fin n → K) (shift_deriv : Basis (Fin r) K (Derivation ℚ K K)),
    ∑ i, x i = 1 → nonvanishing_partial_sums_height_bound_conjecture_chain_2 x → IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ
        {y | ∃ I J : Fin r → Fin n, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (x ∘ J) ≠ 0 ∧ y = wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (x ∘ I) / wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (x ∘ J)}) K

def main_implication_chain_1_height_bound_conjecture_chain_2 : Prop := nonalgebraic_extension_has_nonvanishing_derivation → vanishing_power_sums_implies_indicator_sum → derivation_ratio_field_is_algebraic

def existence_of_nonzero_polynomial_relation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (E : Fin n → K) (ι : Type) [Fintype ι] (f : ι → K),
    IntermediateField.adjoin ℚ (Set.range E) = ⊤ → ∃ (G : MvPolynomial (Fin n) ℚ) (intermediate_field_existence_bounded_degree_family_properties : ι → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 ∧ ∀ i, aeval E (intermediate_field_existence_bounded_degree_family_properties i) = f i * aeval E G

def homogeneous_relation_from_derivation_ratios : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    pair_encoding_ideal_data P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (intermediate_field_existence_bounded_degree_family_properties : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (intermediate_field_existence_bounded_degree_family_properties I) = Q.determinant_ratio (E ∘ I) * aeval E G ^ e) →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {y | ∃ I J : Fin Q.n → Fin n,
        Q.determinant_ratio (E ∘ J) ≠ 0 ∧ y = Q.determinant_ratio (E ∘ I) / Q.determinant_ratio (E ∘ J)}) Q.K →
      ∀ j, ∃ (m w : ℕ) (A : Fin (m + 1) → MvPolynomial (Fin Q.n → Fin n) ℤ), (∀ t, (A t).IsHomogeneous w) ∧
        aeval (fun I => aeval E (intermediate_field_existence_bounded_degree_family_properties I)) (A (Fin.last m)) ≠ 0 ∧
        ∑ t, aeval (fun I => aeval E (intermediate_field_existence_bounded_degree_family_properties I)) (A t) * E j ^ (t : ℕ) = 0

def root_height_bound_height_bound_conjecture_chain_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ℕ) (a : Fin (e + 1) → F) (y : F), a (Fin.last e) ≠ 0 →
    ∑ t, a t * y ^ (t : ℕ) = 0 → logHeight₁ y ≤ logHeight a + finrank ℚ F * log 2

def homogeneous_polynomial_height_bound_height_bound_conjecture_chain_2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : ℕ) (A : κ → MvPolynomial ι ℤ), (∀ t, (A t).IsHomogeneous w) →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : ι → F),
      logHeight (fun t => aeval z (A t)) ≤ w * logHeight z + finrank ℚ F * C

def cons_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : Fin n → F),
    logHeight (Fin.cons (α := fun _ => F) 1 x) ≤ ∑ j, logHeight₁ (x j)

def height_lower_bound : Prop :=
  ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), prime_ideal_with_sum_condition P →
    ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∃ κ A : ℝ, height_bound_with_discriminant_height_bound_conjecture_chain_2 P H d κ A

def main_implication_chain_2_height_bound_conjecture_chain_2 : Prop :=
  pair_existence_for_special_ideals → log_height_inequality_with_error → derivation_ratio_field_is_algebraic → existence_of_nonzero_polynomial_relation → homogeneous_relation_from_derivation_ratios →
    root_height_bound_height_bound_conjecture_chain_2 → homogeneous_polynomial_height_bound_height_bound_conjecture_chain_2 → cons_height_bound → height_lower_bound

def unit_height_bound_from_prime_ideal : Prop :=
  height_lower_bound → ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), prime_ideal_with_sum_condition P →
    ∃ κ A : ℝ, height_bound_with_discriminant_height_bound_conjecture_chain_2 P 1 d κ A

def unit_bound_implies_height_conjecture : Prop :=
  (∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), prime_ideal_with_sum_condition P → ∃ κ A : ℝ, height_bound_with_discriminant_height_bound_conjecture_chain_2 P 1 d κ A) →
    height_bound_conjecture_valuation_height_bounds_5_2

def height_conjecture_implies_bounded_coefficient : Prop := height_bound_conjecture_valuation_height_bounds_5_2 → exists_bounded_coefficient_valuation_height_bounds_5

def det_dot_product_term {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) (t : Fin q × Fin q × Fin q) : ℤ :=
  (Matrix.of ![l t.1, l t.2.1, l t.2.2]).det * ∏ m ∈ Finset.univ \ {t.1, t.2.1, t.2.2}, l m ⬝ᵥ x

def log_height_of_det_dot_terms {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) : ℝ :=
  logHeight (fun t => (det_dot_product_term l x t : ℚ))

def max_abs_log {ι : Type} [Fintype ι] (x : ι → ℤ) : ℝ := log (Finset.univ.sup fun k => (x k).natAbs : ℕ)

def main_bound_conjecture : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), (∀ i, l i ≠ 0) → (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → eval x G ≠ 0 →
        log_height_of_det_dot_terms l x ≤ log (radical_diophantine_approximation_height_bounds (∏ i, l i ⬝ᵥ x).natAbs) + ε * max_abs_log x + C

def hypothesis_implies_main_bound : Prop := uniform_linear_growth_bound → main_bound_conjecture

def log_height_formula_height_bound_conjecture_chain_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℤ), v ≠ 0 →
    logHeight (fun t => (v t : ℚ)) = max_abs_log v - log ((Finset.univ.gcd v : ℤ) : ℝ)

def product_gcd_bound : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → general_position_lines l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → (∀ i, squarefree_2 (l i ⬝ᵥ x)) →
      log (radical_diophantine_approximation_height_bounds (∏ i, l i ⬝ᵥ x).natAbs) + log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| - log ((Finset.univ.gcd (det_dot_product_term l x) : ℤ) : ℝ)

def height_product_bound_height_bound_conjecture_chain_2 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → general_position_lines l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) →
      ((q : ℝ) / 2 - 3) * max_abs_log x - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        max_abs_log (det_dot_product_term l x) - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)|

def four_hypotheses_imply_target : Prop :=
  main_bound_conjecture → log_height_formula_height_bound_conjecture_chain_2 → product_gcd_bound → height_product_bound_height_bound_conjecture_chain_2 → vanishing_on_linear_forms

def target_implies_vanishing_conclusion : Prop := vanishing_on_linear_forms → square_sum_polynomial

def target_implies_nonvanishing_conclusion : Prop := vanishing_on_linear_forms → nonvanishing_homogeneous_polynomial_conjecture

end hensel_lift_transcendence

end valuation_height_bounds_4
