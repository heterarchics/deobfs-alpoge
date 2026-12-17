import Proofs.periodic_points_conjecture
import Proofs.homogeneous_system_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures
open MvPolynomial Module E291425
noncomputable section

abbrev finsupp_zmod_p (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev embedding_data_multivariate_system_framework (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure homogeneous_injective_system (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → embedding_data_multivariate_system_framework K N
  hom : ∀ i, (F i).IsHomogeneous e
  lie_module_property : ∀ x : finsupp_zmod_p (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def homogeneous_injective_system.H_det_one (f : homogeneous_injective_system K N e) (x : finsupp_zmod_p K N) : finsupp_zmod_p K N := fun i => eval x (f.F i)
def rigid_polynomial_system.additive_spec_hom_left_component {δ : ℕ} (f : rigid_polynomial_system K δ) : homogeneous_injective_system K 2 δ := ⟨f.F, f.hom, f.lie_module_property⟩
def homogeneous_injective_system.rational_point_structure (f : homogeneous_injective_system K N e) (X Y : Set (finsupp_zmod_p K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.H_det_one x ∈ Y
def exists_nonvanishing_homogeneous (k : ℕ) (X : Set (finsupp_zmod_p K N)) (p : finsupp_zmod_p K N → Prop) : Prop :=
  ∃ (G : embedding_data_multivariate_system_framework K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def field_data (k : ℕ) (X : Set (finsupp_zmod_p K N)) : Prop := ¬ exists_nonvanishing_homogeneous k X fun _ => False
def ht [NumberField K] (x : finsupp_zmod_p K N) : ℝ := Height.logHeight x / finrank ℚ K
def main_arithmetic_geometry_results [NumberField K] (U : ℝ) (X : Set (finsupp_zmod_p K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def psi_conditions (k : ℕ) (γ : Fin (N + 1) → embedding_data_multivariate_system_framework K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → embedding_data_multivariate_system_framework K N) (M : embedding_data_multivariate_system_framework K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def linear_constraints (γ : Fin (N + 1) → embedding_data_multivariate_system_framework K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : embedding_data_multivariate_system_framework K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def log_discriminant_height_chain_conjectures (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def main_height_bound_statement_height_chain_conjectures : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : homogeneous_injective_system K N s) (X Y : Set (finsupp_zmod_p K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y → ¬ field_data (c * s ^ c) X
def iterated_height_bound_statement (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, homogeneous_injective_system K N (e j)) (X : ℕ → Set (finsupp_zmod_p K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).rational_point_structure (X j) (X (j + 1))) → (∀ j ≤ L, main_arithmetic_geometry_results U (X j)) →
  ∃ relation_data_fast_growing_bounds_algebraic : (K →+* dual_algebraic_closure_Q) → (K →+* dual_algebraic_closure_Q) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', relation_data_fast_growing_bounds_algebraic σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      log_discriminant_height_chain_conjectures K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', relation_data_fast_growing_bounds_algebraic σ σ' → ∃ γ : Fin (N + 1) → embedding_data_multivariate_system_framework dual_algebraic_closure_Q N, psi_conditions (W ^ k) γ ∧
      exists_nonvanishing_homogeneous (W ^ k) (X 0) fun x => ∃ a : dual_algebraic_closure_Q, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def resultant_implies_linear_change : Prop := ∀ (k : ℕ) (γ : Fin 2 → embedding_data_multivariate_system_framework dual_algebraic_closure_Q 1), psi_conditions k γ → linear_constraints γ
def matrix_extension_degree_bound : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ),
  ¬ field_data (c * finrank ℚ K ^ κ) {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x} ∨ ∀ (σ σ' : K →+* dual_algebraic_closure_Q) (k : ℕ) (γ : Fin 3 → embedding_data_multivariate_system_framework dual_algebraic_closure_Q 2), psi_conditions k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → linear_constraints γ
def omitted_set_continuity : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : homogeneous_injective_system K 2 s)
  (X Y : Set (finsupp_zmod_p K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + log_discriminant_height_chain_conjectures K) ≤ U → Φ.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y →
    ∃ u : GL (Fin 3) K, exists_nonvanishing_homogeneous b X fun x => ht (u.1.mulVec x) ≤ η * U
structure chain_of_boxes (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, homogeneous_injective_system K 1 (e ν)
  Y : ℕ → Set (finsupp_zmod_p K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).rational_point_structure (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, field_data n (Y ν)
def shrinking_height_conjecture : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : chain_of_boxes K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def non_density_implies_height_chain : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ field_data D {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x} → (∀ P ∈ S, f.equivariant_projection P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : chain_of_boxes K q n T, ∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν)

def main_implication_chain_1_height_chain_conjectures : Prop := main_height_bound_statement_height_chain_conjectures → iterated_height_bound_statement 2 → matrix_extension_degree_bound → omitted_set_continuity → bounded_degree_vanishing_polynomial_conjecture
def main_implication_chain_2_height_chain_conjectures : Prop := bounded_degree_vanishing_polynomial_conjecture → non_density_implies_height_chain → shrinking_height_conjecture → cardinality_bound_small_values

end
end height_chain_conjectures
