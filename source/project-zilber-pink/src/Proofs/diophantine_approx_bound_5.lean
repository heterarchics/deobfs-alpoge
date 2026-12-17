module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace diophantine_approximation_height_bounds

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def diophantine_approximation_bound_diophantine_approximation_height_bounds : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def nondivisible_polynomial_existence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_eq_top_2 : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  shift_deriv : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def p_adic_lift_bound (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def not_in_prime_condition (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.p_adic_lift_bound b)) (y : P.K) : Prop :=
  ∃ s : P.p_adic_lift_bound b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.p_adic_lift_bound b

def unit_condition (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.p_adic_lift_bound b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.not_in_prime_condition b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.not_in_prime_condition b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def determinant_ratio (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.shift_deriv j (u i) / u i).det

def decomposition_property (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.not_in_prime_condition b q (c a)) ∧ (∀ a e i, P.unit_condition b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.determinant_ratio (u a e)

noncomputable def height_from_valuations {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure FinitelyGeneratedSubalgebra {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  coordinate_function_in_set : ∀ i, P.x i ∈ A
  curve_coeff_in_ring : ∀ i, f i ∈ A

def height_bound_property (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.FinitelyGeneratedSubalgebra f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.curve_coeff_in_ring i⟩) / d ≤ m * P.height_from_valuations (fun i => φ ⟨P.x i, U.coordinate_function_in_set i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.coordinate_function_in_set i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def uniform_linear_growth_bound : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.FinitelyGeneratedSubalgebra f) (C : ℝ), P.height_bound_property m k U d ε fun L => C * (1 + L)

def pointwise_linear_growth_bound : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ ε > 0, ∃ U : P.FinitelyGeneratedSubalgebra f, ∀ d, ∃ C : ℝ, P.height_bound_property m k U d ε fun L => C * (1 + L)

def affine_slope_growth_bound_diophantine_approximation_height_bounds : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.FinitelyGeneratedSubalgebra f) (C : ℝ), P.height_bound_property m k U d ε fun L => m * (L / d) + C

def algebraic_independent_lower_bound : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.decomposition_property m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.FinitelyGeneratedSubalgebra f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.height_from_valuations fun i => φ ⟨P.x i, U.coordinate_function_in_set i⟩

end diophantine_approximation_height_bounds
