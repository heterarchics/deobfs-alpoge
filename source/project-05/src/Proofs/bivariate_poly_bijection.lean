module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

def no_bivariate_bijection : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def injective_odd_power_sum (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev lie_adjoint_and_bilinear_forms : Type := ℚ[X][X]

def ev (f : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure integral_data (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  instance_construction_discriminant_height_main : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def integral_data.wronskian_bracket (P : integral_data K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def integral_data.over_of_apply (P : integral_data K) (g : lie_adjoint_and_bilinear_forms) : K := aevalAeval P.x P.y g

def independent_pair_structure (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def height_bound_valuation_framework (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, independent_pair_structure O z

def integral_data.algebraic_dependence_pair (P : integral_data K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.wronskian_bracket u v ^ m

def integral_data.bracket_ratio_sum_representation (P : integral_data K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.wronskian_bracket (u i) (v i) / (u i * v i))
end Defs

def polynomial_derivative (G : lie_adjoint_and_bilinear_forms) : lie_adjoint_and_bilinear_forms := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def bezout_condition (G : lie_adjoint_and_bilinear_forms) : Prop := ∃ p q r : lie_adjoint_and_bilinear_forms, p * polynomial_derivative G + q * derivative G + r * G = 1

def valuation_ratio_condition_bivariate_transcendence_valuation (G A : lie_adjoint_and_bilinear_forms) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def good_function_structure_probabilistic_independence_bounds (f : lie_adjoint_and_bilinear_forms) (a : ℚ) : Prop := bezout_condition (f - C (C a)) ∧ ∃ A₁ A₂ : lie_adjoint_and_bilinear_forms, valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C a)) A₁ ∧
  valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing lie_adjoint_and_bilinear_forms

def ι (g : lie_adjoint_and_bilinear_forms) : E := algebraMap lie_adjoint_and_bilinear_forms E g

def ring_like_structure_on_relation (f : lie_adjoint_and_bilinear_forms) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def valuation_ring_contains_adjoin (f : lie_adjoint_and_bilinear_forms) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def basis_valuation_condition_bivariate_transcendence_valuation (f : lie_adjoint_and_bilinear_forms) (φ : Fin f.natDegree → lie_adjoint_and_bilinear_forms) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, valuation_ring_contains_adjoin f O → ι (φ i) / ι (C X) ∈ O

def derivative_valuation_bound_bivariate_transcendence_valuation (f A : lie_adjoint_and_bilinear_forms) : Prop := ∀ O, valuation_ring_contains_adjoin f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def fiber_finiteness_condition (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (H : lie_adjoint_and_bilinear_forms) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def main_transcendence_statement_bivariate_transcendence_valuation_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : integral_data K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, height_bound_valuation_framework O → P.algebraic_dependence_pair O m (φ i)) → ∃ H : lie_adjoint_and_bilinear_forms, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def derivation_valuation_preservation_bivariate_transcendence_valuation_2 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def transcendental_integral_basis_or_valuation_bivariate_transcendence_valuation_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def sum_zero_integer_bound (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def diophantine_implies_main_bivariate_transcendence_valuation : Prop := ∀ A : ℕ, sum_zero_integer_bound A → injective_odd_power_sum (24 + 2 * A)

def valuation_pullback_relations : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : lie_adjoint_and_bilinear_forms, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def puiseux_root_approximation : Prop := ∀ R : lie_adjoint_and_bilinear_forms, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def algebraic_cocycle_data : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def infinite_nonvanishing_rational_set : Prop := ∀ R : lie_adjoint_and_bilinear_forms, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def monic_poly_specialization : Prop := puiseux_root_approximation → algebraic_cocycle_data → infinite_nonvanishing_rational_set

def aeval_embedding_properties : Prop := infinite_nonvanishing_rational_set → ∀ f : lie_adjoint_and_bilinear_forms, Function.Surjective (ev f) → ring_like_structure_on_relation f

def main_alternative : Prop := ∀ f : lie_adjoint_and_bilinear_forms, f.Monic → 1 ≤ f.natDegree → ring_like_structure_on_relation f → (∃ φ, basis_valuation_condition_bivariate_transcendence_valuation f φ) ∨
  ∃ A : Fin 2 → lie_adjoint_and_bilinear_forms, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, derivative_valuation_bound_bivariate_transcendence_valuation f (A i)

def prop_lift_preservation_f : Prop := transcendental_integral_basis_or_valuation_bivariate_transcendence_valuation_2 → main_alternative

def wronskian_linear_combination : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def formal_derivations_on_power_series : Prop := ∀ f : lie_adjoint_and_bilinear_forms, 1 ≤ f.natDegree → ring_like_structure_on_relation f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (polynomial_derivative g * derivative f - derivative g * polynomial_derivative f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def derivation_linear_independence_extension : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def iterated_derivative_pairing : Prop := wronskian_linear_combination → derivation_linear_independence_extension

def transcendental_evaluation_and_approximation : Prop := ∀ (f φ : lie_adjoint_and_bilinear_forms), f.Monic → 1 ≤ f.natDegree → (∀ O, valuation_ring_contains_adjoin f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def norm_and_module_rank : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def graded_valuation_witt_vectors : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def polynomial_shift_divisibility : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def evaluation_map_not_injective : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (φ : Fin f.natDegree → lie_adjoint_and_bilinear_forms), f.Monic → ring_like_structure_on_relation f → basis_valuation_condition_bivariate_transcendence_valuation f φ →
  ¬ Function.Injective (ev f)

def ring_hom_extension_valuation : Prop := formal_derivations_on_power_series → derivation_linear_independence_extension → transcendental_evaluation_and_approximation → norm_and_module_rank → graded_valuation_witt_vectors → polynomial_shift_divisibility → evaluation_map_not_injective

def finite_bad_shifts : Prop := ∀ f : lie_adjoint_and_bilinear_forms, {a : ℚ | ¬ bezout_condition (f - C (C a))}.Finite

def finite_dg_structure : Prop := ∀ G : lie_adjoint_and_bilinear_forms, G.Monic → bezout_condition G → ∃ (w : ℚ[X]) (p q : lie_adjoint_and_bilinear_forms), w ≠ 0 ∧ p * G + q * derivative G = C w

def bivariate_eval_subalgebra : Prop := ∀ f A : lie_adjoint_and_bilinear_forms, f.Monic → 1 ≤ f.natDegree → derivative_valuation_bound_bivariate_transcendence_valuation f A →
  {a : ℚ | ¬ valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def finite_bad_shifts_linear_independent : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (A : Fin 2 → lie_adjoint_and_bilinear_forms), f.Monic → 1 ≤ f.natDegree → ring_like_structure_on_relation f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, derivative_valuation_bound_bivariate_transcendence_valuation f (A i)) → {a : ℚ | ¬ good_function_structure_probabilistic_independence_bounds f a}.Finite

def finite_shifts_chain : Prop := formal_derivations_on_power_series → finite_bad_shifts → finite_dg_structure → bivariate_eval_subalgebra → finite_bad_shifts_linear_independent

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : integral_data K) (O : ValuationSubring K),
  ∃ (P' : integral_data (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def uniformizer_existence_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : integral_data K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → independent_pair_structure O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : integral_data K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → height_bound_valuation_framework O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : integral_data (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.bracket_ratio_sum_representation O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.wronskian_bracket u v

def valuation_derivation_jacobian : Prop := derivation_valuation_preservation_bivariate_transcendence_valuation_2 → Lift → uniformizer_existence_2 → Frame

def pair_relation_alg_closed : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : integral_data M) (O : ValuationSubring M)
  (G A : lie_adjoint_and_bilinear_forms), G.Monic → bezout_condition G → valuation_ratio_condition_bivariate_transcendence_valuation G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ independent_pair_structure O P.x → P.bracket_ratio_sum_representation O (P.over_of_apply A / P.over_of_apply G)

def bezout_implies_alg_closed_relation : Prop := finite_dg_structure → pair_relation_alg_closed

def pair_relation_nontrivial_valuation : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : integral_data M) (O : ValuationSubring M) (G A : lie_adjoint_and_bilinear_forms),
  G.Monic → bezout_condition G → valuation_ratio_condition_bivariate_transcendence_valuation G A → O ≠ ⊤ → independent_pair_structure O P.x → 1 ≤ O.valuation (P.over_of_apply G) → P.bracket_ratio_sum_representation O (P.over_of_apply A / P.over_of_apply G)

def valuation_ring_eval_bounds : Prop := finite_dg_structure → pair_relation_nontrivial_valuation

def valuation_divisibility_cubic : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : integral_data K) (s : K) (f A₁ A₂ B : lie_adjoint_and_bilinear_forms) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.over_of_apply f - b) = P.over_of_apply f - a → bezout_condition (f - C (C a)) →
  bezout_condition (f - C (C b)) → valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C a)) A₁ → valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C a)) A₂ → valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C b)) B →
  ∀ O, height_bound_valuation_framework O → P.algebraic_dependence_pair O 3 (P.over_of_apply (A₁ * A₂ * B) / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b)))

def valuation_ring_and_hensel : Prop := finite_dg_structure → Frame → pair_relation_alg_closed → pair_relation_nontrivial_valuation → valuation_divisibility_cubic

def abelian_data : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → bezout_condition (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : integral_data K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.over_of_apply f - b) = P.over_of_apply f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def homogeneous_form_evaluation : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : integral_data K) (x ρ : Ω)
  (U V W : lie_adjoint_and_bilinear_forms), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.over_of_apply U / P.over_of_apply W, P.over_of_apply V / P.over_of_apply W]

def existence_of_helper_polynomial : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → good_function_structure_probabilistic_independence_bounds f a → good_function_structure_probabilistic_independence_bounds f b →
  ∃ H : lie_adjoint_and_bilinear_forms, H ≠ 0 ∧ fiber_finiteness_condition f a b H

def rational_pair_aeval : Prop := main_transcendence_statement_bivariate_transcendence_valuation_2 → valuation_divisibility_cubic → abelian_data → homogeneous_form_evaluation → existence_of_helper_polynomial

def integral_unital_tuple : Prop := ∀ (f G : lie_adjoint_and_bilinear_forms) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : lie_adjoint_and_bilinear_forms, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def cubic_scaling_ratio : Prop := ∀ (R : lie_adjoint_and_bilinear_forms) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def descent_data_frobenius_lifting : Prop := ∀ (f H : lie_adjoint_and_bilinear_forms) (a b : ℚ), a ≠ b → H ≠ 0 → fiber_finiteness_condition f a b H → ¬ Function.Bijective (ev f)

def cubic_substitution_nonvanishing : Prop := infinite_nonvanishing_rational_set → integral_unital_tuple → cubic_scaling_ratio → descent_data_frobenius_lifting

structure composite_hypothesis_structure_bivariate_transcendence_valuation : Prop where
  eval_succ_poly : valuation_pullback_relations
  instance_weighted_homogeneous_ideal_bound : puiseux_root_approximation
  min_formula : algebraic_cocycle_data
  puiseux_to_infinite_nonvanishing_bivariate_transcendence_valuation_3 : monic_poly_specialization
  main_result_23 : aeval_embedding_properties
  integral_construction_package : prop_lift_preservation_f
  derivation_wronskian_nonsingularity_result : wronskian_linear_combination
  special_derivation_existence_result : formal_derivations_on_power_series
  wronskian_to_derivation_independence_instance : iterated_derivative_pairing
  algHom_aeval_bundle : transcendental_evaluation_and_approximation
  valuation_ideal_codimension_result : norm_and_module_rank
  taylor : graded_valuation_witt_vectors
  trunc_divisibility_corollary : polynomial_shift_divisibility
  main_theorem_instance_bivariate_transcendence_valuation : ring_hom_extension_valuation
  main_theorem_bivariate_transcendence_valuation : finite_bad_shifts
  simple : finite_dg_structure
  main_theorem_41 : bivariate_eval_subalgebra
  aeval_mod_eq_aeval_when_root_bundle : finite_shifts_chain
  lift : Lift
  uniformizer_existence_main_result : uniformizer_existence_2
  main_theorem_27 : valuation_derivation_jacobian
  bezout_alg_closed_key_lemma : bezout_implies_alg_closed_relation
  bezout_implies_valuation_relation_bivariate_transcendence_valuation_3 : valuation_ring_eval_bounds
  namespace_instance_bivariate_transcendence_valuation : valuation_ring_and_hensel
  cover : abelian_data
  independent : homogeneous_form_evaluation
  second_hypotheses_bundle : rational_pair_aeval
  primitive_element_existence_statement : integral_unital_tuple
  cubic_scaling_ratio_is_cube : cubic_scaling_ratio
  main_result_129 : cubic_substitution_nonvanishing

theorem composite_hypothesis_structure_bivariate_transcendence_valuation.top (h : composite_hypothesis_structure_bivariate_transcendence_valuation) (L : main_transcendence_statement_bivariate_transcendence_valuation_2) (I : derivation_valuation_preservation_bivariate_transcendence_valuation_2) (R : transcendental_integral_basis_or_valuation_bivariate_transcendence_valuation_2) : no_bivariate_bijection := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.eval_succ_poly f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.puiseux_to_infinite_nonvanishing_bivariate_transcendence_valuation_3 h.instance_weighted_homogeneous_ideal_bound h.min_formula
  have hc := h.main_result_23 hH g hb.2
  rcases h.integral_construction_package R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.main_theorem_instance_bivariate_transcendence_valuation h.special_derivation_existence_result (h.wronskian_to_derivation_independence_instance h.derivation_wronskian_nonsingularity_result) h.algHom_aeval_bundle h.valuation_ideal_codimension_result h.taylor h.trunc_divisibility_corollary
      g φ hm hc hφ hb.1
  · have hfin := h.aeval_mod_eq_aeval_when_root_bundle h.special_derivation_existence_result h.main_theorem_bivariate_transcendence_valuation h.simple h.main_theorem_41 g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, h_apply_4⟩ := h.second_hypotheses_bundle L (h.namespace_instance_bivariate_transcendence_valuation h.simple (h.main_theorem_27 I h.lift h.uniformizer_existence_main_result)
      (h.bezout_alg_closed_key_lemma h.simple) (h.bezout_implies_valuation_relation_bivariate_transcendence_valuation_3 h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.main_result_129 hH h.primitive_element_existence_statement h.cubic_scaling_ratio_is_cube g H a b (Ne.symm hb'.1) h0 h_apply_4 hb

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
