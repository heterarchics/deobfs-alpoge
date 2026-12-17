import Proofs.padic_derivative_nondegeneracy
import Proofs.successor_growth_iterate
import Proofs.transcendence_basis_derivations

section

noncomputable section
namespace bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open NumberField MvPolynomial TrivSqZeroExt bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

def fst_divisor_height {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def dual_product_coeff {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def global_map {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure chain_and_tails_property {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def nonarchimedean_abs_bounds : Prop := ∀ B : ℕ, 0 < B → chain_and_tails_property (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → chain_and_tails_property w B (w B.factorial)

def multivariate_product_lift : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), main_estimates_and_descent g H →
  ∃ R : MvPolynomial τ ℤ, main_estimates_and_descent ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = fst_divisor_height z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def aeval_perturbation_formulas : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (global_map y v) f = inl (aeval y f) + inr (edge_point y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), fst_divisor_height (global_map z β) = global_map (fst_divisor_height z) (dual_product_coeff z β)

def monomial_product_dual_number : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), chain_and_tails_property w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (global_map (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (global_map (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def telescoping_theta_bound : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), chain_and_tails_property w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def integer_combination_bound : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), chain_and_tails_property w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def nonarchimedean_beta_bound : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (dual_product_coeff z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def lagrange_interpolation_degree : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (dual_product_coeff z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def algebraic_integer_number_field_embedding : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def multivariate_symmetric_product_lift : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  main_estimates_and_descent g H → ∃ R : MvPolynomial τ ℤ, main_estimates_and_descent (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = fst_divisor_height z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def coefficient_extraction_lift : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, main_estimates_and_descent g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, main_estimates_and_descent (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (fst_divisor_height z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def dual_value_absolute_bound : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → main_estimates_and_descent g x → chain_and_tails_property w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, main_estimates_and_descent (G g) f → w (edge_point (fst_divisor_height z) (dual_product_coeff z β) f) ≤ Λ * w (aeval (fst_divisor_height z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * edge_point z β x) ≤ Λ

def integrality_transfer_condition : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  multivariate_polynomial_homogeneous.valuation_radical_condition.radical_condition m (τ (z a)) → (fst_divisor_height z = fun i => (e i : F)) →
  ((dual_product_coeff z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, main_estimates_and_descent (G g) f → padic_derivative_bound (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def roots_implies_dual : Prop := polynomial_l1_norm_height → multivariate_product_lift
def maps_condition : Prop := polynomial_l1_norm_height → multivariate_product_lift → ∀ G G', level_relation 1 G G' → multivariate_symmetric_product_lift G'
def lift_transfer_condition : Prop := polynomial_l1_norm_height → ∀ G G', Lift G G' → multivariate_symmetric_product_lift G → coefficient_extraction_lift G'
def speed_condition : Prop := polynomial_l1_norm_height → aeval_perturbation_formulas → monomial_product_dual_number → telescoping_theta_bound → integer_combination_bound → ∀ G G', Lift G G' →
  coefficient_extraction_lift G → dual_value_absolute_bound G'
def resultant_height_bounds : Prop := polynomial_l1_norm_height → multivariate_polynomial_homogeneous.seminorm_approximation_pairings.weighted_family.finite_place_evaluation → multivariate_polynomial_homogeneous.valuation_radical_condition.bounded_aeval_valuation_prop → nonarchimedean_abs_bounds → nonarchimedean_beta_bound →
  ∀ G G', Lift G G' → dual_value_absolute_bound G → integrality_transfer_condition G'
def final_transfer_condition : Prop := polynomial_l1_norm_height → nonarchimedean_abs_bounds → lagrange_interpolation_degree → algebraic_integer_number_field_embedding → ∀ G G', Lift G G' →
  dual_value_absolute_bound G → integrality_transfer_condition G → vandermonde_nondegeneracy_statement G'

structure hypotheses_bundle_dual_number_product_coefficients : Prop where
  chain_from_atTop_convergence : nonarchimedean_abs_bounds
  roots : roots_implies_dual
  dual : aeval_perturbation_formulas
  product : monomial_product_dual_number
  separation : telescoping_theta_bound
  vector : integer_combination_bound
  strict : nonarchimedean_beta_bound
  dual_product_coeff : lagrange_interpolation_degree
  split : algebraic_integer_number_field_embedding
  maps : maps_condition
  cone_zero_set_characterization : lift_transfer_condition
  speed : speed_condition
  integral : resultant_height_bounds
  span_equality_bound_via_cubic_exp : final_transfer_condition

end bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
