module
public import Proofs.height_bound_divisors
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness
def iterated_triple_composition_b : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[2] V.height_bound_framework_2.iterated_ackermann_composition
def iterated_triple_composition_a : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[2] V.height_bound_framework_2.iterated_triple_composition_a
def factorial_as_positive_nat_valuation_wronskian_derivation_main (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end bounded_height_framework.distance_completeness

noncomputable section
namespace bounded_height_framework.distance_completeness
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

namespace smooth_proper_scheme_over_field
variable {k : Type} [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure covering_data_divisor_valuation_covering_data (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  variable_inclusion_map_substitution_polynomial_construction : ∀ i, affine_open_spanning (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  unit_ratio_nonvanishing : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def covering_data_divisor_valuation_covering_data.τ (𝒜 : V.covering_data_divisor_valuation_covering_data q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def covering_data_divisor_valuation_covering_data.size_bound_class (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, bounded_dependence_with_constant g 𝒜.τ (𝒜.t i j)

def covering_data_divisor_valuation_covering_data.divisor_condition_divisor_valuation_covering_data (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (g : ℕ) (D : V.divisor_data) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.ratio_regular_on_affine (𝒜.U i) f ∧ bounded_dependence_with_constant g 𝒜.τ f

def covering_data_divisor_valuation_covering_data.norm_dominance (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.extend_eval_to_K (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.extend_eval_to_K (𝒜.t i j)) ≤ B

def divisor_data.auxiliary_sequence_condition (A : V.divisor_data) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.pole_bounded_by_m m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end smooth_proper_scheme_over_field

def generalized_height_inequality_with_error (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (K A : V.divisor_data)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.size_bound_class g →
    K.good_kahler_form (φ • smooth_proper_scheme_over_field.max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g K i (κ i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    has_small_degree_annihilator (e g (finrank ℚ F)) (P.extend_eval_to_K ∘ 𝒜.τ) ∨
    ∀ (c : theory_with_continuous_lub F → Fin (q + 1)) (T : Finset (theory_with_continuous_lub F)) (D : T → V.divisor_data) (h : T → V.K),
      (∀ w, 𝒜.norm_dominance P w (c w)) → (∀ w, (D w).stalk_condition_at_closed_points ∧ 𝒜.divisor_condition_divisor_valuation_covering_data g (D w) (c w) (h w)) →
      (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.extend_eval_to_K (h w))) - w.1.local_height_weight) ≤
        1 / (g + 1) * (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def estimate_with_error_G : Prop := generalized_height_inequality_with_error (shifted_bound_function_algebraic_independence_bounding G) fun g d L => L + G (g + d)
def estimate_multiplicative_error : Prop := generalized_height_inequality_with_error (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def simplified_dichotomy : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s), 𝒜.size_bound_class g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    has_small_degree_annihilator (G g) (P.extend_eval_to_K ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.norm_dominance P w i → ∀ j, w.norm (P.extend_eval_to_K (𝒜.t i j)) ≤ w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g))

def equal_sums_powers_main : Prop := (Computable iterated_triple_composition_b ∧ estimate_with_error_G iterated_triple_composition_b) ∧
  Computable iterated_triple_composition_a ∧ estimate_multiplicative_error iterated_triple_composition_a ∧ simplified_dichotomy iterated_triple_composition_a

end bounded_height_framework.distance_completeness
