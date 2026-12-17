import Proofs.special_eigenspace_defect

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework

variable {n : ℕ}

def rational_bounded_by (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def choice_admissibility (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ rational_bounded_by s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | rational_bounded_by s x}

def witt_eval2_map_commute (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, automorphic_transfer_framework.preserves_structure D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, automorphic_transfer_framework.preserves_structure D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def approximation_class_diophantine_approximation_bounds_8 (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀ → ℂ),
    (∀ χ ∈ s, rational_bounded_by δ χ ∧ automorphic_transfer_framework.modular_form_structure D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, automorphic_transfer_framework.matrix_factorization_of_submodule D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def involutive_structure (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := theta_series_lie_algebra.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ) V

def good_pair_relation (V W : Set (Fin n → ℂ)) : Prop := theta_series_lie_algebra.is_maximal_irreducible_in (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) (automorphic_transfer_framework.schneider_transcendence_height D μ₀ Γ) V W

def supported_on_finset (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => theta_series_lie_algebra.is_irreducible_component_irreducible_component_dimension_3 (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) Y ∧ Y ⊆ Z) W

def bounded_finiteness_of_irreducible_components (C : ℕ → ℕ) : Prop := ∀ V, theta_series_lie_algebra.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) V → (∃ δ, involutive_structure D μ₀ Γ δ V) ∧
  ∀ δ, involutive_structure D μ₀ Γ δ V → {W | good_pair_relation D μ₀ Γ V W}.Finite ∧ {W | good_pair_relation D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, good_pair_relation D μ₀ Γ V W → ∃ Z, involutive_structure D μ₀ Γ (C δ) Z ∧ supported_on_finset D μ₀ Γ W Z

def uniform_bounded_finiteness : Prop := ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ automorphic_transfer_framework.special_mu_set D → choice_admissibility D s → witt_eval2_map_commute D μ₀ Γ s → bounded_finiteness_of_irreducible_components D μ₀ Γ fun δ => ack 26 (δ + s + 1)

def ackermann_bound_with_non_degeneracy_diophantine_approximation_bounds_8 : Prop := ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ automorphic_transfer_framework.special_mu_set D → choice_admissibility D s → witt_eval2_map_commute D μ₀ Γ s →
    (∀ x ∈ to_onnf_abbrev D.L D.w ℚ 0, (∀ v ∈ to_onnf_abbrev D.L D.w ℚ 1 ∪ to_onnf_abbrev D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
      bounded_finiteness_of_irreducible_components D μ₀ Γ fun δ => ack 14 (δ + s + 1)

def existence_of_some_bound : Prop := ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
  μ₀ ∈ automorphic_transfer_framework.special_mu_set D → automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ → ∃ C, bounded_finiteness_of_irreducible_components D μ₀ Γ C

end diophantine_approximation_bounds_7
