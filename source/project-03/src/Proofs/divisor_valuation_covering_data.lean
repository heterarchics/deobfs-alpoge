module
public import Proofs.height_bound_divisors
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness
def iterated_composite_one : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[2] V.height_bound_framework_2.iterated_ackermann_composition
def ackermann_based_bound : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[2] V.height_bound_framework_2.ackermann_based_bound
def computable_factorial_computable_function_closure_5 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end bounded_height_framework.distance_completeness

noncomputable section
namespace bounded_height_framework.distance_completeness
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

namespace smooth_proper_scheme_over_field
variable {k : Type} [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure extended_polynomial_valuation_conditions (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  variable_inclusion_map_substitution_polynomial_construction : ∀ i, ideal_vanishing_condition (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  unit_ratio_nonvanishing : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def extended_polynomial_valuation_conditions.τ (𝒜 : V.extended_polynomial_valuation_conditions q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def extended_polynomial_valuation_conditions.size_bound_class (𝒜 : V.extended_polynomial_valuation_conditions q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, bounded_dependence_with_constant g 𝒜.τ (𝒜.t i j)

def extended_polynomial_valuation_conditions.pole_order_condition (𝒜 : V.extended_polynomial_valuation_conditions q s) (g : ℕ) (D : V.divisor_data) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.ratio_regular_on_affine (𝒜.U i) f ∧ bounded_dependence_with_constant g 𝒜.τ f

def extended_polynomial_valuation_conditions.norm_dominance (𝒜 : V.extended_polynomial_valuation_conditions q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.branch_scalar (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.branch_scalar (𝒜.t i j)) ≤ B

def divisor_data.auxiliary_sequence_condition (A : V.divisor_data) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.periodic_eigenform_structure m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end smooth_proper_scheme_over_field

def main_estimate_valuation_wronskian_derivation_main (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.extended_polynomial_valuation_conditions q s) (K A : V.divisor_data)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.size_bound_class g →
    K.good_kahler_form (φ • smooth_proper_scheme_over_field.max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.pole_order_condition g K i (κ i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.pole_order_condition g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    has_small_degree_annihilator (e g (finrank ℚ F)) (P.branch_scalar ∘ 𝒜.τ) ∨
    ∀ (c : theory_with_continuous_lub F → Fin (q + 1)) (T : Finset (theory_with_continuous_lub F)) (D : T → V.divisor_data) (h : T → V.K),
      (∀ w, 𝒜.norm_dominance P w (c w)) → (∀ w, (D w).stalk_condition_at_closed_points ∧ 𝒜.pole_order_condition g (D w) (c w) (h w)) →
      (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.branch_scalar (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.branch_scalar (h w))) - w.1.local_height_weight) ≤
        1 / (g + 1) * (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.branch_scalar (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def estimate_with_error_G : Prop := main_estimate_valuation_wronskian_derivation_main (shifted_bound_function_algebraic_independence_bounding G) fun g d L => L + G (g + d)
def estimate_multiplicative_error : Prop := main_estimate_valuation_wronskian_derivation_main (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def simplified_dichotomy : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.extended_polynomial_valuation_conditions q s), 𝒜.size_bound_class g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    has_small_degree_annihilator (G g) (P.branch_scalar ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.norm_dominance P w i → ∀ j, w.norm (P.branch_scalar (𝒜.t i j)) ≤ w.bound (computable_factorial_computable_function_closure_5 (G g))

def equal_sums_powers_main : Prop := (Computable iterated_composite_one ∧ estimate_with_error_G iterated_composite_one) ∧
  Computable ackermann_based_bound ∧ estimate_multiplicative_error ackermann_based_bound ∧ simplified_dichotomy ackermann_based_bound

end bounded_height_framework.distance_completeness
