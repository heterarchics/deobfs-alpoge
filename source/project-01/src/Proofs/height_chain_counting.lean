import Proofs.injective_polynomial_tuple
import Proofs.height_chain_conjecture
import Proofs.torsion_height_bounds_3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures
open MvPolynomial Module E291425 Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def rigid_polynomial_system.up (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (y : finsupp_zmod_p dual_algebraic_closure_Q 2) : finsupp_zmod_p dual_algebraic_closure_Q 2 := fun i => eval₂ σ y (f.F i)
def finite_preimage_x (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (b : ℕ) (x : finsupp_zmod_p dual_algebraic_closure_Q 2) : Prop :=
  ¬ field_data b {y : finsupp_zmod_p dual_algebraic_closure_Q 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : dual_algebraic_closure_Q), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (g : GL (Fin 3) dual_algebraic_closure_Q) (U : ℝ) : Prop := ∀ y : finsupp_zmod_p dual_algebraic_closure_Q 2,
  (∃ (m n : ℕ) (c : dual_algebraic_closure_Q), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → reduction_valuation_roth.weighted_sum_sieve_parameters_and_approximation (g.1 *ᵥ y) ≤ U
structure sieve_parameter_conditions (σ : K →+* dual_algebraic_closure_Q) (m : ℕ) where
  ι : Fin 3 → embedding_data_multivariate_system_framework K 1
  q : embedding_data_multivariate_system_framework K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  lie_module_property : ∀ t : finsupp_zmod_p dual_algebraic_closure_Q 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def sieve_parameter_conditions.scaled_y0 {σ : K →+* dual_algebraic_closure_Q} {m : ℕ} (C : sieve_parameter_conditions σ m) (t : finsupp_zmod_p dual_algebraic_closure_Q 1) : finsupp_zmod_p dual_algebraic_closure_Q 2 := fun i => eval₂ σ t (C.ι i)
structure tower_data_height_chain_conjectures (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, sieve_parameter_conditions σ (m j)
  φ : ∀ j, homogeneous_injective_system K 1 (e j)
  X : ℕ → Set (finsupp_zmod_p K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).rational_point_structure (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, field_data n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.exterior_clifford_module_structure fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → finite_preimage_x f σ b ((C j).scaled_y0 t) → finite_preimage_x f σ b ((C j).scaled_y0 t') → ∃ c : dual_algebraic_closure_Q, t' = c • t

def main_counting_bound_statement_height_chain_conjectures : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ field_data D {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x} → (∀ P ∈ S, f.exterior_clifford_module_structure P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : chain_of_boxes K q n T, ∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν)) ∨ Nonempty (tower_data_height_chain_conjectures f σ b D n J)
def main_statement_under_hypothesis : Prop := diophantine_height_inequalities.special_torsion_cardinality → main_counting_bound_statement_height_chain_conjectures
def conjecture_hypothesis_coercions : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* dual_algebraic_closure_Q) (m : ℕ) (C : sieve_parameter_conditions σ m) (X : Set (finsupp_zmod_p K 1))
  (g : GL (Fin 3) dual_algebraic_closure_Q) (U : ℝ), 1 ≤ U → field_data (c * m ^ c) X → (∀ t ∈ X, reduction_valuation_roth.weighted_sum_sieve_parameters_and_approximation (g.1 *ᵥ C.scaled_y0 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def master_hypotheses_imply_linear_form_bound : Prop := height_bound_main_conjecture_height_chain_conjectures → conjecture_hypothesis_coercions
def flatness_transfer_statement : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (D J : ℕ)
  (C : tower_data_height_chain_conjectures f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) dual_algebraic_closure_Q) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, main_arithmetic_geometry_results τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def flatness_transfer_under_hypotheses : Prop := height_bound_main_conjecture_height_chain_conjectures → diophantine_height_inequalities.special_torsion_cardinality → flatness_transfer_statement
def final_assembly_height_chain_conjectures : Prop := bounded_degree_vanishing_polynomial_conjecture → main_counting_bound_statement_height_chain_conjectures → conjecture_hypothesis_coercions → shrinking_height_conjecture → flatness_transfer_statement → cross_ratio_and_torsion_bounds

end
end height_chain_conjectures
