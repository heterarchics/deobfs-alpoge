import Proofs.sieve_embedding_construction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

structure auxiliary_structure_sieve_bilinear_intersection_axioms (A : masking_structure) (n : ℕ) where
  S : algebraic_cocycle_data A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace auxiliary_structure_sieve_bilinear_intersection_axioms
variable {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, realizes_L Z z 0 → ∃ y, A.equivariant_module L.ρ (D + c * L.h) y ∧
      L.S.multiplicative_homomorphism_structure Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure valid_encoding_structure_conditional_midpoint_protocol (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  lam_ge_100 : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  complexity_card_filter : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → integer_valued_function), realizes_L Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.equivariant_module R (L.h / 2) y ∧ L.S.multiplicative_homomorphism_structure Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def summand_weight (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def recursive_finset (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in recursive_finset x p (z / 2 + 3 * x) ∪ recursive_finset x p (z - Real.log (summand_weight z))
end auxiliary_structure_sieve_bilinear_intersection_axioms

def sum_elim_weight {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def sum_type_weight {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def weight_complement {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def coprime_weight_combination : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → integer_valued_function) (Z' : 𝒜' → integer_valued_function)
  (w : σ → 𝒜 → A.computable_with_exp_bound) (w' : σ' → 𝒜' → A.computable_with_exp_bound) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.approximation_property_sieve_approximation_properties_3 P Z w a y e p → S.approximation_property_sieve_approximation_properties_3 P Z' w' a' y' e' p →
      dist (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') ≤ t →
  S.approximation_property_sieve_approximation_properties_3 P (Sum.elim Z Z') (sum_elim_weight w w') (sum_type_weight a a') (y ⊞₂ y') (e + e' + t) p
def katet_midpoint_distance_bound : Prop := ∀ {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (y z : X) (r e : ℝ),
    norm_from_origin z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - norm_from_origin y / 2 + e ^ 2 / r

def recursive_finset_cardinality_interval_bound : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
