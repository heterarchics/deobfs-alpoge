import Proofs.period_matrix_transforms

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def p_adic_condition {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def int_matrix_to_real_matrix_quadratic_form_bounds {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def sum_of_diagonal_imaginary_parts (τ : triplet_structure g) : ℝ := ∑ i, (τ i i).im
def orbit_intersect_set (X Y : Set (triplet_structure g)) : Set (Set (triplet_structure g)) :=
  {Z | (∃ γ : multiplicative_submultiplicative g, Z = multiplicative_action_instance γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def zero_block_matrix : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), p_adic_condition c Q χ → Q.PosDef ∧ p_adic_condition c' Q⁻¹ fun i => (χ i)⁻¹
def extended_structure_polynomial_ring_hom_triangulation : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), p_adic_condition c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def sl2_triple_structure_matrix_determinant_diophantine_approximation : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → p_adic_condition c Q χ → (∀ c', 0 < c' → c' ≤ c → p_adic_condition c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), p_adic_condition c Q' χ' →
    p_adic_condition (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    p_adic_condition c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def group_element_matrix_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : triplet_structure g, hermite_reduction_conditions c τ →
  p_adic_condition c' (neg_j_times_tau τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im)) i j| ≤ 1
def ring_hom_row_transfer : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), p_adic_condition c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def main_theorem_hypotheses_matrix_quadratic_form_bounds : Prop := inverse_sq_list → pade_approximation_main → gram_matrix_determinant → zero_block_matrix → sl2_triple_structure_matrix_determinant_diophantine_approximation → group_element_matrix_bound → ring_hom_row_transfer → def_integral_approximation_bound
def ackermann_dominating_class : Prop := ∀ g (c : ℝ), 0 < c → {γ : multiplicative_submultiplicative g | ∃ τ, hermite_reduction_conditions c τ ∧ hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)}.Finite
def integral_closure_valuation_2 : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : multiplicative_submultiplicative g, ∀ τ,
    multiplicative_action_instance γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : triplet_structure g), 0 < c' → c' ≤ c → hermite_reduction_conditions c τ → hermite_reduction_conditions c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : triplet_structure g | hermite_reduction_conditions c τ ∧ sum_of_diagonal_imaginary_parts τ ≤ R}) ∧
  (∀ K ⊆ symm_implies g, IsCompact K → ∃ (c : ℝ) (G : Finset (multiplicative_submultiplicative g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) ∧
  ∀ τ ∈ symm_implies g, ∃ O K : Set (triplet_structure g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ symm_implies g ∧ O ∩ symm_implies g ⊆ K
def axiom_finite_centers_finite : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N ∧ ∃ τ, hermite_reduction_conditions c τ ∧ compatible_tau_lie 𝔩 τ}.Finite
def valuation_subring_integrality_5 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : matrix_over g ℝ), compatible_tau_lie 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (neg_j_times_tau τ₀)⁻¹ * zᵀ * neg_j_times_tau τ₀ * toR A = toR A * ((neg_j_times_tau τ₀)⁻¹ * zᵀ * neg_j_times_tau τ₀)) ∧
  ∀ τ ∈ shifted_set 𝔩 τ₀, (neg_j_times_tau τ)⁻¹ * zᵀ * neg_j_times_tau τ = (neg_j_times_tau τ₀)⁻¹ * zᵀ * neg_j_times_tau τ₀
def axiom_finite_level_set : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → compatible_tau_lie 𝔩 τ₀ → (orbit_intersect_set (shifted_set 𝔩 τ₀) {τ | hermite_reduction_conditions c τ}).Finite
def axiom_compact_finiteness : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ →
  (∀ K ⊆ symm_implies g, IsCompact K → (orbit_intersect_set (shifted_set 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (multiplicative_submultiplicative g),
  (∀ τ ∈ symm_implies g, τ ∈ closure (jet_universe_contains_special_set Γ (shifted_set 𝔩 τ₀)) → τ ∈ jet_universe_contains_special_set Γ (shifted_set 𝔩 τ₀)) ∧
  (∀ coset_elem τ', compatible_tau_lie coset_elem τ' → shifted_set coset_elem τ' ⊆ jet_universe_contains_special_set Γ (shifted_set 𝔩 τ₀) → ∃ γ ∈ Γ, shifted_set coset_elem τ' ⊆ multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀)
def local_orbit_stability : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (triplet_structure g)), compatible_tau_lie 𝔩 τ₀ → IsOpen O → (O ∩ shifted_set 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ shifted_set 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ shifted_set 𝔩 τ₀, ∀ γ : multiplicative_submultiplicative g,
    multiplicative_action_instance γ.1 τ ∈ shifted_set 𝔩 τ₀ → multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = shifted_set 𝔩 τ₀

end matrix_quadratic_form_bounds
