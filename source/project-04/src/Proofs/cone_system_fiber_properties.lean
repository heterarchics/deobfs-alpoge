import Proofs.discriminant_conductor_bound
import Proofs.algebraic_independence_bounding

noncomputable section

open MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  discriminant_bound_polynomial_coefficient_height_bounds : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  constrained_kernel_image_submodule : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def size_bound_class (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, main_estimates_and_descent s (Q.eqn i) ∧ ∀ S, main_estimates_and_descent s (Q.constrained_kernel_image_submodule S i) ∧ main_estimates_and_descent s (Q.δ S i)

def loc_scale (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def is_cone_point (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def valid_transition (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop := ∀ i, aeval (Sum.elim x b) (Q.constrained_kernel_image_submodule S i) = 0

def triple_from_pair (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.valid_transition x z.1 (Sum.elim z.2 b)}

def is_local_section_tuple (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.triple_from_pair (ρ ∘ x),
  ∃ z' ∈ Q.triple_from_pair x, z = (z'.1, ρ ∘ z'.2)

def good_function_structure_probabilistic_independence_bounds (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.triple_from_pair x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def equiv_structure (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.triple_from_pair x, ∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def rational_pair_above_threshold (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.triple_from_pair x, ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, v (z.2 p) ≤ v (a ^ Q.wt p)

structure entropy_admissibility : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.is_cone_point x → (Q.base, x) ∈ Q.triple_from_pair x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.triple_from_pair x, ∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.is_cone_point (Q.loc_scale μ x) ∧ ∀ z ∈ Q.triple_from_pair x, (z.1, Q.loc_scale μ z.2) ∈ Q.triple_from_pair (Q.loc_scale μ x)
  nsmul_kernel_card_eq : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.is_cone_point x → Q.valid_transition x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.constrained_kernel_image_submodule S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.is_cone_point x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.triple_from_pair x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.loc_scale η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.is_cone_point x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.good_function_structure_probabilistic_independence_bounds x O → Q.equiv_structure x O 1

def step_three (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def differential_operator_structure : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.is_cone_point x → gen x = ⊤ → Q.is_local_section_tuple (algebraMap K L ∘ x) →
  (Q.triple_from_pair (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.good_function_structure_probabilistic_independence_bounds (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.equiv_structure (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.step_three c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (multiplicity_limsup D u)) ^ (j * Q.step_three c + k * Q.E + 1)

def cone_system_local_condition {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.is_local_section_tuple (algebraMap F E ∘ x) →
    ∀ v ∉ adelic_structure.gen_set_at_j E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F), ∃ z ∈ Q.triple_from_pair (algebraMap F E ∘ Q.loc_scale μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def cone_system_height_sum_bound (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.is_cone_point x → S.Finite → Q.cone_system_local_condition x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.rational_pair_above_threshold (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.rational_pair_above_threshold (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (sum_log_abs_norm_places S + Real.log |(discr F : ℝ)|) + B)

end System

def cone_system_growth_condition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.size_bound_class g → Q.entropy_admissibility → Q.differential_operator_structure → Q.cone_system_height_sum_bound g (1 / (g + 1)) (G g)

end bounded_height_framework.height_bound_conjectures_2.Cone
