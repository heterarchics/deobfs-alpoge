import Proofs.almost_complex_lattice_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def structure_good_function {n : ℕ} (u : ℕ → sq_matrix n ℤ) (g : sq_matrix n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def data_bundle_almost_complex_lattice_automorphic.galois_descent_data_approximation_admissibility.t_pow_r_eq {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (s : Finset ℂ) (y : vec_2 D.n ℝ) : Set (sq_matrix D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.is_Galois_equivariant_pair σ y y u ∧ structure_good_function ℓ u g}

def filter_structure_shift_lift_convexity {n : ℕ} {K : Type} [Field K] (H : Set (sq_matrix n K)) (W : Submodule K (vec_2 n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def uniform_annihilator_intertwining_subgroup : Prop := Nonempty zeta_measure_structure ∧ ∀ (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).is_Galois_equivariant_pair σ y y u ∧ structure_good_function ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).t_pow_r_eq ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : vec_2 D.n ℚ | ad D.L ℝ y *ᵥ int_to_rat_coe b = 0})) ∧
    ∀ W, filter_structure_shift_lift_convexity ((S.C D).t_pow_r_eq ℓ s y) W → ∃ W', IsCompl W W' ∧ filter_structure_shift_lift_convexity ((S.C D).t_pow_r_eq ℓ s y) W'

end almost_complex_lattice_automorphic
