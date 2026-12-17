module
public import Proofs.height_bound_divisors
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness
def iterated_triple_composition_b : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[2] V.height_bound_framework_2.iterated_ackermann_composition
def iterated_triple_composition_a : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[2] V.height_bound_framework_2.iterated_triple_composition_a
def nat_factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end bounded_height_framework.distance_completeness

noncomputable section
namespace bounded_height_framework.distance_completeness
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

namespace proper_integral_group_object_etale_derivations_galois_spectrum
variable {k : Type} [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure extended_polynomial_valuation_conditions (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  psi_eval_dense_set_cover_map : ∀ i, affine_open_spanning (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  unit_ratio_nonvanishing : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def extended_polynomial_valuation_conditions.τ (𝒜 : V.extended_polynomial_valuation_conditions q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def extended_polynomial_valuation_conditions.has_nat_size (𝒜 : V.extended_polynomial_valuation_conditions q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, bounded_dependence_with_constant g 𝒜.τ (𝒜.t i j)

def extended_polynomial_valuation_conditions.dominates_at_j (𝒜 : V.extended_polynomial_valuation_conditions q s) (g : ℕ) (D : V.divisor_data) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.ratio_regular_on_affine (𝒜.U i) f ∧ bounded_dependence_with_constant g 𝒜.τ f

def extended_polynomial_valuation_conditions.norm_dominance (𝒜 : V.extended_polynomial_valuation_conditions q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) ≤ B

def divisor_data.auxiliary_sequence_condition (A : V.divisor_data) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.periodic_function_structure m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end proper_integral_group_object_etale_derivations_galois_spectrum

def generalized_height_inequality_with_error (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (q s : ℕ) (𝒜 : V.extended_polynomial_valuation_conditions q s) (K A : V.divisor_data)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.has_nat_size g →
    K.good_kahler_form (φ • proper_integral_group_object_etale_derivations_galois_spectrum.max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.dominates_at_j g K i (κ i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.dominates_at_j g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    bounded_algebraic_dependence (e g (finrank ℚ F)) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) ∨
    ∀ (c : valuation_subring_data_reduced_basis_valuation F → Fin (q + 1)) (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (D : T → V.divisor_data) (h : T → V.K),
      (∀ w, 𝒜.norm_dominance P w (c w)) → (∀ w, (D w).stalk_condition_at_closed_points ∧ 𝒜.dominates_at_j g (D w) (c w) (h w)) →
      (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.gen_element_of_index_schanuel_main_existence (h w))) - w.1.cone_height) ≤
        1 / (g + 1) * (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def estimate_with_error_G : Prop := generalized_height_inequality_with_error (shifted_bound_function_algebraic_independence_bounding G) fun g d L => L + G (g + d)
def estimate_multiplicative_error : Prop := generalized_height_inequality_with_error (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def simplified_dichotomy : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (q s : ℕ) (𝒜 : V.extended_polynomial_valuation_conditions q s), 𝒜.has_nat_size g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    bounded_algebraic_dependence (G g) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.norm_dominance P w i → ∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) ≤ w.bound (nat_factorial (G g))

def equal_sums_powers_main : Prop := (Computable iterated_triple_composition_b ∧ estimate_with_error_G iterated_triple_composition_b) ∧
  Computable iterated_triple_composition_a ∧ estimate_multiplicative_error iterated_triple_composition_a ∧ simplified_dichotomy iterated_triple_composition_a

end bounded_height_framework.distance_completeness
