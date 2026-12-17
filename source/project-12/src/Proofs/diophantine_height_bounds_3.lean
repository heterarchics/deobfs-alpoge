import Proofs.power_form_finiteness

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField NumberField Height Module

section jacobian_height_bound
def main_estimates_and_descent (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def auxiliary_integer_sum_zero_bound (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ main_estimates_and_descent (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (radical_of_natural_number (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def polynomial_root_bound_property (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (radical_of_natural_number (b * homogenized_polynomial_value f a b).natAbs : ℝ)
def basis_structure (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def common_zero_of_set {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def number_field_degree_discriminant_bound (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def height_aeval_bounds (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, basis_structure g h f) → (∃ u : σ → AlgebraicClosure ℚ, common_zero_of_set I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), number_field_degree_discriminant_bound (G g) (G g * (1 + h)) F ∧ common_zero_of_set I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end jacobian_height_bound

def radical_of_product (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def quadratic_growth_bound_diophantine_approximation_framework_3 (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def polynomial_seventh_power_bound (n : ℕ) : ℕ := (9 * n) ^ 7
def param_b_n_k_exp (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def g_of_n_fourth_power_product (G : ℕ → ℕ) (n : ℕ) : ℕ := G (polynomial_seventh_power_bound n ^ 4) * (1 + polynomial_seventh_power_bound n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) ^ (4 * quadratic_growth_bound_diophantine_approximation_framework_3 n) * 2 ^ (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 7
def bounded_model_framework (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, good_four_tuple s → Finset.univ.gcd s = 1 →
  Odd (radical_of_product s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * radical_of_product s ^ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((e 3 + 3) ^ 3))

def odd_power_bound (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → good_four_tuple (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((e 3 + 3) ^ 3) + 1)
def bound_implication : Prop := ∀ e K G ρ, bounded_model_framework e K G ρ → odd_power_bound e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def linear_2 {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : main_estimates_and_descent n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  irreducible_of_monic_mod_maximal : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (linear_2 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  surjective_cover : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 c z x y
  point : good_four_tuple s ∧ Finset.univ.gcd s = 1 ∧ s = linear_2 c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def singular_point_implication : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ param_b_n_k_exp n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, linear_2 c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def modular_axioms_implications (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := transcendental_degree_one_with_rational_algebraic ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ upper_range_set ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def index_divisor (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def bounded_family_operations {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ theory_with_continuous_lub ℚ v ∧ (∃ t, valuation_int_part (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ valuation_int_part (v (linear_2 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / index_divisor (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def valid_encoding_structure_conditional_midpoint_protocol (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ polynomial_seventh_power_bound n ∧ ∀ m, Q (P.coeff m)
def divisibility_with_remainder (P : MvPolynomial (Fin 2) k) : Prop := valid_encoding_structure_conditional_midpoint_protocol n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, valid_encoding_structure_conditional_midpoint_protocol n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def witt_approximation_core : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], divisibility_with_remainder n Ψ f k Q P) ∧ (∀ i a j, divisibility_with_remainder n Ψ f k Q (E i a j)) ∧ valid_encoding_structure_conditional_midpoint_protocol n k Q A ∧ valid_encoding_structure_conditional_midpoint_protocol n k Q U ∧
  A.totalDegree + 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n < quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree ∧ r.Monic ∧ valid_encoding_structure_conditional_midpoint_protocol n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * linear_2 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (linear_2 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * E i a 6) * φ ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a) - π ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a) * E i a 5)
end

def root_implies_frame : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → main_estimates_and_descent m H →
  eval (Fin.init s) H = 0 → good_four_tuple s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def existence_of_solution_field_height_bounds : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, singular_point_implication n Ψ c f
def frame_coefficient_field_solution : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → singular_point_implication n Ψ c f → homogenized_polynomial_value f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), modular_axioms_implications Ψ a b d L x y
def cubic_polynomial_nonvanishing_diophantine_approximation_framework_3 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (radical_of_product s) → modular_axioms_implications Ψ a b d L x y → Squarefree p → p.natDegree = 3 → symmetry_extension p t z →
  ¬ bounded_support_step (linear_2 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def noetherian_fiberwise_analysis : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (radical_of_product s) → singular_point_implication n Ψ c f → modular_axioms_implications Ψ a b d L x y → bounded_family_operations Ψ c f x y
def analytic_inequality_bounds : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  singular_point_implication n Ψ c f → modular_axioms_implications Ψ a b d L x y → bounded_family_operations Ψ c f x y → witt_approximation_core n Ψ c f ℚ fun _ => True
def descent_to_number_field : Prop := ∀ G n Ψ c f s a b d, height_aeval_bounds G → Frame n Ψ c s a b d → singular_point_implication n Ψ c f →
  (witt_approximation_core n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    number_field_degree_discriminant_bound (g_of_n_fourth_power_product G n) (g_of_n_fourth_power_product G n) F ∧ witt_approximation_core n Ψ c f F fun q => logHeight₁ q ≤ g_of_n_fourth_power_product G n
def height_bound_from_system : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → singular_point_implication n Ψ c f → number_field_degree_discriminant_bound J J F → (witt_approximation_core n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → homogenized_polynomial_value f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + polynomial_seventh_power_bound n) ^ 3 ∨
    radical_of_natural_number (homogenized_polynomial_value f a' b').natAbs ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * max a'.natAbs b'.natAbs ^ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n + 1) ≤
      radical_of_product s ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * 2 ^ (J + polynomial_seventh_power_bound n) ^ 6 * max a'.natAbs b'.natAbs ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree)
def simultaneous_height_bounds : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def implication_chain_cubic : Prop := main_conjunction_prop_valuation_dichotomy_main → no_valuation_approximation → def_main_statement_7 → cubic_polynomial_nonvanishing_diophantine_approximation_framework_3
def universal_sum_bound : Prop := polynomial_bound_char_zero → bounded_valuations_implies_structure_valuation_derivation_framework → cubic_polynomial_nonvanishing_diophantine_approximation_framework_3 → noetherian_fiberwise_analysis
def field_long_implication : Prop := ∀ e K G ρ, auxiliary_integer_sum_zero_bound e K → polynomial_root_bound_property ρ → height_aeval_bounds G → root_implies_frame → existence_of_solution_field_height_bounds → frame_coefficient_field_solution →
  noetherian_fiberwise_analysis → analytic_inequality_bounds → descent_to_number_field → height_bound_from_system → simultaneous_height_bounds → bounded_model_framework e K G ρ

end bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
