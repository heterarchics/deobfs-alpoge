import Proofs.minkowski_lattice_construction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

def dual_basis_property_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), good_basis F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * house_bound_algebraic_number_theory_minkowski F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def polynomial_relation_property_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  polynomial_truncation_agreement 2 (polynomial_evaluation_shift s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def norm_bound_closure_properties : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  bounded_degree_coeff_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, bounded_degree_coeff_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k Q B' →
    bounded_degree_coeff_condition ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), bounded_degree_coeff_condition ℓ k P B →
    bounded_degree_coeff_condition ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k' P B'

def main_implication_chain_algebraic_number_theory_minkowski_4 : Prop :=
  dual_basis_property_algebraic_number_theory_minkowski_3 → polynomial_relation_property_algebraic_number_theory_minkowski → norm_bound_closure_properties → poly_bounds_and_frame_surj_impl_diff_ideal_rep

end bounded_height_framework.algebraic_number_theory_minkowski
