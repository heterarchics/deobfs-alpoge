import Proofs.nilpotent_exponential_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic

def cast_vec_to_field {n : ℕ} (F : Type) [Field F] [CharZero F] (a : vec_2 n ℚ) : vec_2 n F := fun i => (a i : F)
def weighted_l1_ball {n : ℕ} (F : Type) [Field F] [CharZero F] (U : nat_le_mul_class n) : Submodule F (vec_2 n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (vec_2 n ℚ)))
def galois_fixing_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], matrix_degree_bounded.multiplier_structure D D d δ → matrix_degree_bounded.transpose_2 δ y = y →
  nilpotent_exponential_membership D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, is_maximal_toroidal_subalgebra D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def centralizer_is_torus_property : Prop := ∀ n l (H : frobenius_lift_framework.graded_structure n l), algebraic_group_decomposition.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ algebraic_group_decomposition.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ algebraic_group_decomposition.T H ⊤
def lie_element_in_adjoin_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 x, is_maximal_toroidal_subalgebra D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : sq_matrix D.n F), Lie.is_good_transform D.L g →
  (∀ a ∈ 𝔱, g *ᵥ cast_vec_to_field F a = cast_vec_to_field F a) → g ∈ Algebra.adjoin F {ad D.L F (cast_vec_to_field F t)}
def submodule_stability_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y 𝔱 x ρ, D.good_sequence_properties U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → is_maximal_toroidal_subalgebra D 𝔱 x → is_toroidal_homomorphism D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : sq_matrix D.n F), Lie.is_good_transform D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ cast_vec_to_field F z ∈ weighted_l1_ball F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ cast_vec_to_field F z ∈ weighted_l1_ball F U
def annihilator_pairing_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (F : Type) [Field F] [CharZero F] (g A : sq_matrix D.n F) (h : vec_2 D.n F), nilpotent_exponential_membership D.L g → separable_element (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def p_adic_torus_element_property_p_adic_valuation_galois_2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (g : sq_matrix D.n ℚ_[l]), 2 < l → Lie.is_good_transform D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def closure_under_operation_property_p_adic_valuation_galois_2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y u U, C.is_Galois_equivariant_pair σ y y u → D.good_sequence_properties U y → perm_agreeing_below u U U

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
