import Proofs.bounded_system_height
import Proofs.field_extension_specialization
import Proofs.jacobian_height_bound_system
import Proofs.auxiliary_height_bound

noncomputable section

namespace multivariate_polynomial_homogeneous.height_bound_main

open _root_.diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.height_bound_with_derivatives : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (ρ i)) →
    (∀ k, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (p k) ∧ bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant u v' (a w) ≠ 0) → (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant u v' (b w) ≠ 0) →
        bounded_height_framework.V.weighted_log_height (bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.height_bound_for_system_height_bound_main_2 : Prop :=
  ∀ (S : height_bound_system.System) (lead : S.B → S.σ), S.lead_is_section lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.system_jacobian_condition x v → S.normalized_point_condition lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.system_wronskian_determinant lead x v (a w) ≠ 0) ∧
        (∀ w, S.system_wronskian_determinant lead x v (b w) ≠ 0) ∧
        logHeight (S.tangent_determinant v) ≤
          bounded_height_framework.V.weighted_log_height (S.system_wronskian_determinant lead x v) (S.frame_element_value lead x) a b +
          ∑ s, elimination_height_bounds.log_height_by_label S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.iterated_homogenization : Prop :=
  ∀ (S : height_bound_system.System) (lead : S.B → S.σ) (g : ℕ), S.lead_is_section lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.normalized_point_condition lead x →
      (bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence g fun t : S.independent_pair_structure lead => x (.inl t)) → S.bounded_algebraic_dependence (G g) x

def height_bound_inductive_statement : Prop :=
  ∀ (S : height_bound_system.System) (lead : S.B → S.σ) (n : ℕ), S.lead_is_section lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, elimination_height_bounds.size_constraints S.β n (S.ρ i)) → S.system_property_with_lead lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.coefficient_norm_nullstellensatz : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.height_growth_inequalities : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.is_standard_selection (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.shift_deriv j (P.x (T i)) = if i = j then 1 else 0

def _root_.bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.valuation_derivation_height_inequality : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T → bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.is_standard_selection P T →
    card B ≤ g → (∀ β i, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression g P.x (u β i)) → (∀ β, P.determinant_ratio (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.ring_hom_extension_data P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          bounded_height_framework.V.weighted_log_height (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_construction_statement : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : bounded_height_framework.V.height_bound_specialization.pair_expansion_data P m k f), f ≠ 0 → bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T →
    bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.is_standard_selection P T → bounded_height_framework.V.algebraic_independence_bounding.construction_good_condition g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression g P.x (u a i)) ∧
      (∀ a, P.determinant_ratio (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.ring_hom_extension_data P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.determinant_ratio (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (indicator_threshold_function : Fin m → InfinitePlace F → Fin n) (hb_result : Fin m → FinitePlace F → Fin n),
          bounded_height_framework.V.height_bound_specialization.bounded_height_condition_height_bound_existence k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.determinant_ratio (u a))) (fun a i => z.val (u a i))
            (bounded_height_framework.V.height_bound_specialization.pair_violation_place P fun b => z.val (P.x b)) indicator_threshold_function hb_result

def polynomial_height_bound_statement : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : bounded_height_framework.V.height_bound_specialization.pair_expansion_data P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.is_standard_selection P T → bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T → bounded_height_framework.V.algebraic_independence_bounding.construction_good_condition g 𝒞 →
    (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map P.x y →
      bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.height_from_valuations y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.log_height_bounds_2 : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.algebraic_independence_height_statement : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map P.x y →
        bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.parametric_height_bound_statement_height_bound_main_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : bounded_height_framework.V.height_bound_specialization.pair_expansion_data P m 0 f), bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T → bounded_height_framework.V.algebraic_independence_bounding.construction_good_condition g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map P.x y →
      bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.height_from_valuations y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.parametric_height_bound_alt_statement (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : bounded_height_framework.V.height_bound_specialization.pair_expansion_data P m 0 f), bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T → bounded_height_framework.V.algebraic_independence_bounding.construction_good_condition g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map P.x y →
      bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.height_from_valuations y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end multivariate_polynomial_homogeneous.height_bound_main
