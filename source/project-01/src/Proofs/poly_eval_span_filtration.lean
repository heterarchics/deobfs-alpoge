import Proofs.bivariate_poly_degree
import Proofs.place_ratio_pair_determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev algebraic_closure_Q_galois_stabilizer_arithmetic : Type := AlgebraicClosure ℚ

section heights_valuations_kahler
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def span_evals_box (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def rank_in_subset {valuation_ring_structure : Type} (V : Submodule L (valuation_ring_structure → L)) (Z : Finset valuation_ring_structure) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → valuation_ring_structure)))

def ef (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def matrix_factorization_consequence (G : L[X][X]) (x : L) : Finset L := (ef G x).roots.toFinset

def matrix_reduction_relation (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ matrix_factorization_consequence O₁ x, x' ∈ matrix_factorization_consequence (swap O₂) y

def normalization_structure (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (matrix_factorization_consequence O₁ x).card = bivariate_nat_degree O₁ ∧ ∀ y ∈ matrix_factorization_consequence O₁ x, (matrix_factorization_consequence (swap O₂) y).card = bivariate_swap_nat_degree O₂

def weighted_root_sum (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((bivariate_nat_degree O₁ * bivariate_swap_nat_degree O₂ : ℕ) : L) * x - ∑ y ∈ matrix_factorization_consequence O₁ x, ∑ x' ∈ matrix_factorization_consequence (swap O₂) y, x'

def fundamental_strip (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (ef G v).Splits ∧ (ef (swap G) v).Splits ∧ (∀ r ∈ matrix_factorization_consequence G v, ih r) ∧ ∀ r ∈ matrix_factorization_consequence (swap G) v, ih r) n

theorem iterated_splitting_base (G : L[X][X]) (v : L) : fundamental_strip G 0 v := trivial

theorem iterated_splitting_succ (G : L[X][X]) (n : ℕ) (v : L) : fundamental_strip G (n + 1) v ↔ (ef G v).Splits ∧ (ef (swap G) v).Splits ∧
    (∀ r ∈ matrix_factorization_consequence G v, fundamental_strip G n r) ∧ ∀ r ∈ matrix_factorization_consequence (swap G) v, fundamental_strip G n r := Iff.rfl

def codimension_irreducible_component_dimension_3 {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end heights_valuations_kahler

section valuation_transfer_main
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure shift_invariant_data (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  sigma_tendsto_at_top : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def shift_invariant_data.fst_2 (Λ : shift_invariant_data s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def shift_invariant_data.wt (Λ : shift_invariant_data s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.fst_2 w

def shift_invariant_data.global_pairing (Λ : shift_invariant_data s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, place_log_bound D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure mobius_data (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def mobius_data.u (τ : mobius_data K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def section_data (σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : shift_invariant_data s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def parameterized_hypothesis_scheme (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end valuation_transfer_main

structure sieve_parameter_conditions where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  m_ge_three : 3 ≤ m
  sieve_bound : 8 * j₀ * D ≤ m + 1
  h_sieve_bound_3 : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  h_sieve_bound_2 : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace sieve_parameter_conditions
variable (P : sieve_parameter_conditions)
def galois_module_structure_galois_lattice_decomposition : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def aux_expression : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.aux_expression
def sigma_fst_U : ℝ := P.M / (P.M - 1)
end sieve_parameter_conditions

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure auxiliary_height_data (L : Type) [Field L] [NumberField L] (P : sieve_parameter_conditions) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  neg_step_approximation_integrability : B₀.natDegree ≤ P.E
  neg_log_V1_weight : B₁.natDegree ≤ P.E
  nonzero_condition : B₁ ≠ 0
  b0_minus_c_mul_b1_ne_zero : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  param_hyp_scheme_2 : parameterized_hypothesis_scheme U P.s₀ {x | P.s₀ * hh x ≤ U}
  param_hyp_scheme : parameterized_hypothesis_scheme U P.s₁ {x | P.s₁ * hh x ≤ U}

def auxiliary_height_data.tendsto_cubic_bound {P : sieve_parameter_conditions} {U : ℝ} (A : auxiliary_height_data L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure mirror_pair_structure (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : sieve_parameter_conditions
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : shift_invariant_data s s' P.p₀
  A : auxiliary_height_data L P U
  A' : auxiliary_height_data L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  structure_property_gamma : A.tendsto_cubic_bound s X t
  fits' : A'.tendsto_cubic_bound s' X t

namespace mirror_pair_structure
variable (S : mirror_pair_structure K L)

def bound_sum_involving_T6 (x : K) : L × L := (S.s x, S.s' x)

def weight_of_pair (τ : mobius_data K L) (z : L × L) : ℝ := S.Λ.global_pairing S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def weight_same_embedding (τ : mobius_data K L) (x x' : L) : ℝ := S.Λ.global_pairing S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.bound_sum_involving_T6 x) = 0

open Classical in
def good_subset_condition (τ : mobius_data K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => negation_equiv w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def bounded_finite_set_condition_embedding_pair_weight_conditions (τ : mobius_data K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.global_pairing S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def witt_vanishing_criterion (relation_data_fast_growing_bounds_algebraic : L[X][X]) : Prop :=
  relation_data_fast_growing_bounds_algebraic ≠ 0 ∧ relation_data_fast_growing_bounds_algebraic ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev relation_data_fast_growing_bounds_algebraic (S.bound_sum_involving_T6 x) = 0 ∧ ev relation_data_fast_growing_bounds_algebraic (S.bound_sum_involving_T6 (S.t x)) = 0

def exact_normal_structure (relation_data_fast_growing_bounds_algebraic : L[X][X]) : Prop :=
  S.witt_vanishing_criterion relation_data_fast_growing_bounds_algebraic ∧ ∀ x ∈ S.X, fundamental_strip relation_data_fast_growing_bounds_algebraic (2 * S.P.m + 2) (S.s x) ∧ fundamental_strip relation_data_fast_growing_bounds_algebraic (2 * S.P.m + 2) (S.s' x)

def factor_with_large_zero_set (relation_data_fast_growing_bounds_algebraic product_finite_type : L[X][X]) : Prop := transcendental_extension_class_derivation_conductor_valuation S.P.m product_finite_type ∧ product_finite_type ∣ relation_data_fast_growing_bounds_algebraic ∧ S.P.N < (S.on product_finite_type).card

def ultraproduct_valuation_hierarchy (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.sigma_fst_U * (S.P.E * S.A.hh z.1) + 2 * S.P.galois_module_structure_galois_lattice_decomposition * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.sigma_fst_U * (S.P.E * S.A'.hh z.2) + 2 * S.P.galois_module_structure_galois_lattice_decomposition * S.U

def most_zeros_in_height_bound (product_finite_type : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ bounded_poly_property : Finset (L × L), bounded_poly_property.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev product_finite_type z = 0 → z ∉ bounded_poly_property → S.ultraproduct_valuation_hierarchy ρ z

def conjugate_pair (relation_data_fast_growing_bounds_algebraic O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.exact_normal_structure relation_data_fast_growing_bounds_algebraic ∧ S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic O₁ ∧ S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic O₂ ∧ S.most_zeros_in_height_bound O₁ ρ₁ ∧ S.most_zeros_in_height_bound O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    bivariate_swap_nat_degree O₁ * bivariate_nat_degree O₂ ≤ bivariate_nat_degree O₁ * bivariate_swap_nat_degree O₂ ∧ ¬ (bivariate_swap_nat_degree O₂ = 1 ∧ Associated O₁ O₂)

def simultaneous_height_weight_bound (τ₁ τ₂ : mobius_data K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.ultraproduct_valuation_hierarchy ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.weight_of_pair τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.weight_of_pair τ₂ z ≤ S.Λ.wt)

def matches_bool_top (O₁ O₂ : L[X][X]) (τ : mobius_data K L) (x : L) (approx_def : Finset L) : Prop :=
  (∀ v, v ∈ approx_def ↔ Relation.ReflTransGen (matrix_reduction_relation O₁ O₂) x v) ∧ approx_def.card ≤ S.P.m ∧
    ∀ v ∈ approx_def, normalization_structure O₁ O₂ v ∧ (∃ v', matrix_reduction_relation O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.weight_same_embedding τ x v ≤ 2 * S.P.m * S.Λ.wt

end mirror_pair_structure
end Setup
end height_comparison_framework
