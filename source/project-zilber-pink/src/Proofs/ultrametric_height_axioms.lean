import Proofs.height_theta_series_approximation
import Proofs.symplectic_block_matrix_3

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (exp_decay_factor alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure hermitian_complex_structure Std four_theta_identity_degree_g unit_factor_two IsRat map_int_to_rat map_to_real_x commutant_of_J choice_admissibility)

def rule_entry {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def trace_JAJA {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def vanishing_ideal_cone_geometry {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, rule_entry ν t → trace_JAJA ν x ≤ t ^ e * trace_JAJA ν y
def triangular_group_structure {κ : Type} (k : vector_field_and_frame_conditions) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def symplectic_structure (k : vector_field_and_frame_conditions) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def main_conjugation_result : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (vanishing_ideal_cone_geometry y → vanishing_ideal_cone_geometry x) ∧ (polynomial_data_structure y → x ≠ 0 → polynomial_data_structure x ∧ minimal_height_height_bounds_and_theta_series_approximation x ≤ minimal_height_height_bounds_and_theta_series_approximation y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), polynomial_data_structure x → (∀ s : ℂ, s ≠ 0 → polynomial_data_structure (s • x) ∧ minimal_height_height_bounds_and_theta_series_approximation (s • x) = minimal_height_height_bounds_and_theta_series_approximation x) ∧
    ∀ n : ℕ, polynomial_data_structure (x ^ n) ∧ minimal_height_height_bounds_and_theta_series_approximation (x ^ n) = n * minimal_height_height_bounds_and_theta_series_approximation x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), polynomial_data_structure x → polynomial_data_structure y →
    polynomial_data_structure (fun p : κ × κ' => x p.1 * y p.2) ∧ minimal_height_height_bounds_and_theta_series_approximation (fun p : κ × κ' => x p.1 * y p.2) = minimal_height_height_bounds_and_theta_series_approximation x + minimal_height_height_bounds_and_theta_series_approximation y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def nonvanishing_on_set_homogeneous_polynomial_nonvanishing (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + unit_factor_two c) ≠ 0
def U_linearity {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  structure_morphism_data E (apply_group_element_at_index N a.1) θ (v *ᵥ evaluate_over_D a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def reduced_theta_data : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ → 0 < H → 0 < n → definable_x E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, rule_entry ν t →
    let ψ := fun a => trace_JAJA ν fun c : ι → Fin (4 * H) =>
      U_linearity E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / definable_x E θ (4 * H) 0 c₀
    bounded_by_s_class (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * trace_JAJA ν ![1, 1 / 2] ^ g)
      (trace_JAJA ν (scaling_factor_existence (definable_x E θ (4 * H) 0))) (fun a => ν (U_linearity E θ (4 * H * n) v S a / definable_x E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def hypothesis_bundle_lie_algebra_height_and_submodule : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ
def final_implication_lie_algebra_height_and_submodule : Prop := quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → lie_algebra_padic_definitions → reduced_theta_data → hypothesis_bundle_lie_algebra_height_and_submodule → height_bound_implications

def bad_prime_condition : Prop := ∀ (K : vector_field_and_frame_conditions) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, minimal_height_height_bounds_and_theta_series_approximation (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def matrix_auxiliary_linear_relation_existence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : vector_field_and_frame_conditions) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), section_retraction_structure E J θ → 0 < N' → 1 ≤ η → 60 * R * norm_sq_of_bounded_degree E J w ≤ 1 →
  (∀ σ, symplectic_structure k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → polynomial_data_structure (definable_x E θ N ((t : ℝ) • w)) ∧ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖structure_morphism_data E (apply_group_element_at_index N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * structure_morphism_data E (apply_group_element_at_index N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + evaluate_over_D (N' • a)) = 0
def bounded_rational_combination : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, section_retraction_structure E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u ((q : ℝ) • w + evaluate_over_D l) (q • c + (u *ᵥ l - l))) ∧
  (nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * structure_morphism_data E (apply_group_element_at_index (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (bilinear_form_shift_operator.extremal_vector_structure J w) W
def galois_solvability_via_matrix {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : vector_field_and_frame_conditions) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, symplectic_structure k σ → ∀ N, 0 < N → ∀ n, ∃ u c, equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u (v *ᵥ evaluate_over_D n) c
def projection_pair_data {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def basis_diagonalization : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : vector_field_and_frame_conditions) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → polynomial_data_structure (definable_x E θ M 0) → minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) ≤ X →
  (∀ j, polynomial_data_structure (definable_x E θ M (vᵀ j)) ∧ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖definable_x E θ M P a‖) → galois_solvability_via_matrix E θ k v → projection_pair_data v ((X + 2) ^ c)
def replicate_row_bounded_scaling : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, matrix_quadratic_form_bounds.ex (z j) ∈ k ∧ minimal_height_height_bounds_and_theta_series_approximation ![1, matrix_quadratic_form_bounds.ex (z j)] ≤ X) → projection_pair_data (replicateRow Unit z) ((X + 2) ^ c)

def extract_witness_from_existential_bounded_field_degree_framework (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def matroid_isomorphism {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * extract_witness_from_existential_bounded_field_degree_framework κ E * A = ((D : ℤ) ^ 2) • extract_witness_from_existential_bounded_field_degree_framework κ E ∧ map_int_to_rat A ∈ commutant_of_J (extract_witness_from_existential_bounded_field_degree_framework κ J)
def good_data_structure_graded_complex_eigenspace (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), matroid_isomorphism E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, structure_morphism_data E (apply_group_element_at_index M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • map_to_real_x (map_int_to_rat A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, structure_morphism_data E (apply_group_element_at_index (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def universal_product_expansion_holds : Prop := projective_three_points ∧ ∀ g, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, good_data_structure_graded_complex_eigenspace (-J (Fin g) ℤ) (-matrix_quadratic_form_bounds.cast_to_complex τ) (matrix_quadratic_form_bounds.gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ)
def extract_off_diagonal_block_lie_algebra_height_and_submodule {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def product_structure_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), hermitian_complex_structure E J → Std E →
  0 ≤ X → choice_admissibility (commutant_of_J J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, matroid_isomorphism E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ map_int_to_rat (extract_off_diagonal_block_lie_algebra_height_and_submodule (A l)) ∈ commutant_of_J J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      commutant_of_J J ⊆ Submodule.span ℚ (Set.range fun l => map_int_to_rat (extract_off_diagonal_block_lie_algebra_height_and_submodule (A l)))
def embedding_existence_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : vector_field_and_frame_conditions),
  section_retraction_structure E J θ → nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ → good_data_structure_graded_complex_eigenspace E J θ → matroid_isomorphism E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • map_to_real_x (map_int_to_rat (extract_off_diagonal_block_lie_algebra_height_and_submodule A)) *ᵥ p
  (polynomial_data_structure (definable_x E θ N p) → polynomial_data_structure (definable_x E θ N 0) → polynomial_data_structure (definable_x E θ M p') ∧
    minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M p') ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N p) + minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (matrix_quadratic_form_bounds.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → triangular_group_structure k (definable_x E θ N p) → triangular_group_structure k (definable_x E θ N 0) → triangular_group_structure k (definable_x E θ M p'))
def height_transfer_under_map : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : vector_field_and_frame_conditions) [NumberField k]
  (w : ι → ℝ) (N : ℕ), section_retraction_structure E J θ → 0 < N → (∀ σ, symplectic_structure k σ → ∃ u b, equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w b) → ∃ k' : vector_field_and_frame_conditions,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ triangular_group_structure k' (definable_x E θ N w)
def submodule_matrix_factorization : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), hermitian_complex_structure E J → Std E →
  bounded_rational_submodule U X → (∀ w ∈ U, J * theta_series_lie_algebra.map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * map_int_to_rat E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, matroid_isomorphism E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U,
    (D : ℝ)⁻¹ • map_to_real_x (map_int_to_rat A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def matrix_lattice_approximation_existence : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    bounded_rational_submodule U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ extend_scalars_submodule_theta_series_lie_algebra K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end theta_series_lie_algebra.lie_algebra_height_and_submodule
