import Proofs.adic_lift_axioms
import Proofs.padic_coprime_lift
import Proofs.frobenius_height_conjecture_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix
open Lie (is_good_transform)

def hensel_lifting_etale : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p_adic_complete_regular p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def finite_class_number_property : Prop := ∀ n l (H : frobenius_lift_framework.graded_structure n l), algebraic_group_decomposition.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : sq_matrix n ℂ, is_good_transform H.L g → g ^ N ∈ algebraic_group_decomposition.G H ⊤ ⊤ ∧
  ∀ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ algebraic_group_decomposition.G H ⊤ ⊤) ∧
  ∃ cl : sq_matrix n ℂ → Fin N, ∀ g g', is_good_transform H.L g → is_good_transform H.L g' → cl g = cl g' → g * g'⁻¹ ∈ algebraic_group_decomposition.G H ⊤ ⊤
def unit_congruence_implies_property : Prop := ∀ n (L : structure_alt_jac n) (α : sq_matrix n ℚ) (N : ℕ), (transpose_relation L ℚ).det ≠ 0 → is_good_transform L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : sq_matrix n ℂ, is_good_transform L s ∧ is_good_transform L u ∧ matrix_degree_bounded.le_pow_base_bound α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (vec_2 n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, matrix_degree_bounded.le_pow_base_bound α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def combined_implications : Prop := ∀ n (L : structure_alt_jac n), (transpose_relation L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : vec_2 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : vec_2 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def vanishing_order_growth : Prop := strong_induction_scheme fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : matrix_inverse_data _ m' R') (η : R' →+* R) Γ,
  a'.base_change_data p H μ Λ → weight_condition_and_lattice_diff H Λ Γ → strict_weight_vanishing H μ Γ → (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) (x.comp η) y → ∃ x', cell_lifting_data (Ideal.span {π}) x x' ∧ x'.comp η = y
def auxiliary_field_reduction : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱, Top.is_zero_or_monomial D → matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱 → E.is_constructible_curve D ∧ ∃ (l : ℕ) (H : frobenius_lift_framework.graded_structure D.n l) (P : sq_matrix D.n ℂ), algebraic_group_decomposition.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, algebraic_group_decomposition.cartan_involution_structure H x → P *ᵥ x ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ)))
def main_technical_proposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱, Top.is_zero_or_monomial D → matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ))), (∀ (x : vec_2 D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', matrix_degree_bounded.toroidal_decomposition_data e.w 𝔱 3 h δ') → coprime_factorization_p_adic_valuation_galois_2 D p
def eigenbasis_implies_orthogonal_complement : Prop := algebraic_group_decomposition.definable_lattice_transfer → algebraic_group_decomposition.structural_axioms → finite_class_number_property
def bounded_matrix_implies_factorization_invariant_submodule : Prop := algebraic_group_decomposition.is_bounded_matrix → unit_congruence_implies_property
def bounded_matrix_implies_nilpotent_exp_eigenvalue : Prop := algebraic_group_decomposition.is_bounded_matrix → combined_implications
def implication_chain_d_p_adic_valuation_galois_2 : Prop := algebraic_group_decomposition.definable_lattice_transfer → algebraic_group_decomposition.prime_field_extension → existence_uniqueness_of_solutions → intertwiner_compatibility → parametric_solver_property → vanishing_order_growth
def main_implication_proposition_p_adic_valuation_galois_2 : Prop := algebraic_group_decomposition.definable_lattice_transfer → algebraic_group_decomposition.structural_axioms → algebraic_group_decomposition.valuation_ring_Iwasawa_decomposition → E.nilpotent_exp_approximation → transfer_structure_congruence.commutant_extension_with_group_action → loc_global_hypotheses → auxiliary_field_reduction → main_technical_proposition
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
