import Proofs.period_matrix_transforms

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def weight_data {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def int_matrix_to_real_matrix_quadratic_form_bounds {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def sum_of_diagonal_imaginary_parts (τ : valuation_ring_structure g) : ℝ := ∑ i, (τ i i).im
def orbit_intersect_set (X Y : Set (valuation_ring_structure g)) : Set (Set (valuation_ring_structure g)) :=
  {Z | (∃ γ : multiplicative_submultiplicative g, Z = H_det_one γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def valuation_matrix_bounds : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), weight_data c Q χ → Q.PosDef ∧ weight_data c' Q⁻¹ fun i => (χ i)⁻¹
def kth_power_subalgebra_galois_action : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), weight_data c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def monotone_and_tensor : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → weight_data c Q χ → (∀ c', 0 < c' → c' ≤ c → weight_data c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), weight_data c Q' χ' →
    weight_data (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    weight_data c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def root_counting_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : valuation_ring_structure g, hermite_reduction_conditions c τ →
  weight_data c' (neg_j_times_tau τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(cast_to_complex τ + nil_list (τ.map im)) i j| ≤ 1
def ring_hom_row_transfer : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), weight_data c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def main_theorem_hypotheses_matrix_quadratic_form_bounds : Prop := inverse_sq_list → pade_approximation_main → gram_matrix_determinant → valuation_matrix_bounds → monotone_and_tensor → root_counting_bound → ring_hom_row_transfer → def_integral_approximation_bound
def finite_orbit_finiteness : Prop := ∀ g (c : ℝ), 0 < c → {γ : multiplicative_submultiplicative g | ∃ τ, hermite_reduction_conditions c τ ∧ hermite_reduction_conditions c (H_det_one γ.1 τ)}.Finite
def pair_data_approximation_germ_main : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : multiplicative_submultiplicative g, ∀ τ,
    H_det_one γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : valuation_ring_structure g), 0 < c' → c' ≤ c → hermite_reduction_conditions c τ → hermite_reduction_conditions c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : valuation_ring_structure g | hermite_reduction_conditions c τ ∧ sum_of_diagonal_imaginary_parts τ ≤ R}) ∧
  (∀ K ⊆ symm_implies g, IsCompact K → ∃ (c : ℝ) (G : Finset (multiplicative_submultiplicative g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, hermite_reduction_conditions c (H_det_one γ.1 τ)) ∧
  ∀ τ ∈ symm_implies g, ∃ O K : Set (valuation_ring_structure g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ symm_implies g ∧ O ∩ symm_implies g ⊆ K
def axiom_finite_centers_finite : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N ∧ ∃ τ, hermite_reduction_conditions c τ ∧ compatible_tau_lie 𝔩 τ}.Finite
def valuation_subring_integrality_5 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : real_matrix g ℝ), compatible_tau_lie 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (neg_j_times_tau τ₀)⁻¹ * zᵀ * neg_j_times_tau τ₀ * toR A = toR A * ((neg_j_times_tau τ₀)⁻¹ * zᵀ * neg_j_times_tau τ₀)) ∧
  ∀ τ ∈ shifted_set 𝔩 τ₀, (neg_j_times_tau τ)⁻¹ * zᵀ * neg_j_times_tau τ = (neg_j_times_tau τ₀)⁻¹ * zᵀ * neg_j_times_tau τ₀
def axiom_finite_level_set : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → compatible_tau_lie 𝔩 τ₀ → (orbit_intersect_set (shifted_set 𝔩 τ₀) {τ | hermite_reduction_conditions c τ}).Finite
def axiom_compact_finiteness : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ →
  (∀ K ⊆ symm_implies g, IsCompact K → (orbit_intersect_set (shifted_set 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (multiplicative_submultiplicative g),
  (∀ τ ∈ symm_implies g, τ ∈ closure (orbit_action Γ (shifted_set 𝔩 τ₀)) → τ ∈ orbit_action Γ (shifted_set 𝔩 τ₀)) ∧
  (∀ coset_elem τ', compatible_tau_lie coset_elem τ' → shifted_set coset_elem τ' ⊆ orbit_action Γ (shifted_set 𝔩 τ₀) → ∃ γ ∈ Γ, shifted_set coset_elem τ' ⊆ H_det_one γ.1 '' shifted_set 𝔩 τ₀)
def local_orbit_stability : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (valuation_ring_structure g)), compatible_tau_lie 𝔩 τ₀ → IsOpen O → (O ∩ shifted_set 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ shifted_set 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ shifted_set 𝔩 τ₀, ∀ γ : multiplicative_submultiplicative g,
    H_det_one γ.1 τ ∈ shifted_set 𝔩 τ₀ → H_det_one γ.1 '' shifted_set 𝔩 τ₀ = shifted_set 𝔩 τ₀

end matrix_quadratic_form_bounds
