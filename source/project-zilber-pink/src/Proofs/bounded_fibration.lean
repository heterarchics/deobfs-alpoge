import Proofs.complexified_matrix_lie

set_option autoImplicit false
noncomputable section
namespace good_triples_height
open matrix_quadratic_form_bounds theta_series_lie_algebra MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def evaluated_family_in_kernel (M : ℕ) (T : triplet_structure (g + r)) : coefficient_sum_type g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def vanishing_set_height_bound (M δ D : ℕ) (H : ℝ) (V : Set (triplet_structure (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (coefficient_sum_type g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ extended_siegel_domain g r | ∀ P ∈ 𝒢, aeval (evaluated_family_in_kernel M T) P = 0}
def filtered_ring_structure_witt_verschiebung_filtration (M w : ℕ) (ω : ℝ) (W : Set (triplet_structure (g + r))) : Prop := ∀ c : Fin (w + 2) → coefficient_sum_type g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (evaluated_family_in_kernel M T ∘ c) P = 0
def lattice_invariant_set (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (ω : ℝ) (S : Set (triplet_structure (g + r))) : Prop :=
  ∃ (γ : multiplicative_submultiplicative (g + r)) (𝔥 : Lie (g + r)), fixes_low_vectors γ ∧ S = relation_image_theta_series_lie_algebra (gamma_equivalence Γ) (multiplicative_action_instance γ.1 '' lie_algebra_compatible_domain 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : matrix_over (g + r) ℤ, B = omega_is_good Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def bounded_separated_set_def (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (M : ℕ) (ω : ℝ) (V : Set (triplet_structure (g + r))) : Prop :=
  {W | is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W}.Finite ∧
    ({W | is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, is_maximal_irreducible_in (extended_siegel_domain g r) (forms_eq_reference Γ) (is_congruent_subgroup_image Γ) V W → filtered_ring_structure_witt_verschiebung_filtration M (dim (extended_siegel_domain g r) (forms_eq_reference Γ) W) ω W ∧
      ∃ S, IsLeast {S | is_congruent_subgroup_image Γ S ∧ W ⊆ S} S ∧ lattice_invariant_set Γ ω S
def tag_of (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def finsupp_of_fin_function (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def main_theorem_matrix_variety : Prop := ∀ g r M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative (g + r)), (∀ γ ∈ Γ, fixes_low_vectors γ) →
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (extended_siegel_domain g r) (forms_eq_reference Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (coefficient_sum_type g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ extended_siegel_domain g r | ∀ P ∈ 𝒢, eval (evaluated_family_in_kernel M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → vanishing_set_height_bound M δ D H V → bounded_separated_set_def Γ M ((D + H + 2) ^ finsupp_of_fin_function g r M δ) V

variable {n : ℕ}
def block_matrix_embedding_good_triples_height (p : parameter_triple g n) (t : ℂ) : triplet_structure (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def height_bounded_polynomial_parametrization (M δ D : ℕ) (H : ℝ) (V : Set (parameter_triple g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (coefficient_sum_type g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ convex_set_univ g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (block_matrix_embedding_good_triples_height p t)) P = 0
def low_degree_vanishing_condition_good_triples_height (M w : ℕ) (ω : ℝ) (W : Set (parameter_triple g n)) : Prop := ∀ c : Fin (w + 3) → coefficient_sum_type g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (block_matrix_embedding_good_triples_height p t) ∘ c) P = 0
def lie_subalgebra_section_condition (Γ : Subgroup (multiplicative_submultiplicative g)) (M : ℕ) (ω : ℝ) (S : Set (parameter_triple g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ spectral_gap_data 𝔥 N ∧
    S = relation_image_theta_series_lie_algebra (group_orbit_relation Γ) {p ∈ convex_set_univ g n | ∃ T ∈ lie_algebra_compatible_domain 𝔥, valid_params_probabilistic_independence_bounds (co M T) (co M (block_matrix_embedding_good_triples_height p 0))}
def bounded_fibration_lie_section (Γ : Subgroup (multiplicative_submultiplicative g)) (M : ℕ) (ω : ℝ) (V : Set (parameter_triple g n)) : Prop :=
  {W | is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W}.Finite ∧
    ({W | is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, is_maximal_irreducible_in (convex_set_univ g n) (jacobi_forms_set Γ n) (shioda_mori_condition Γ) V W → low_degree_vanishing_condition_good_triples_height M (dim (convex_set_univ g n) (jacobi_forms_set Γ n) W) ω W ∧
      ∃ S, IsLeast {S | shioda_mori_condition Γ S ∧ W ⊆ S} S ∧ lie_subalgebra_section_condition Γ M ω S

def main_theorem_lie_variety : Prop := ∀ g n M, 0 < M → tag_of g ∣ M → ∀ Γ : Subgroup (multiplicative_submultiplicative g),
  (∀ γ : multiplicative_submultiplicative g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (convex_set_univ g n) (jacobi_forms_set Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (coefficient_sum_type g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ convex_set_univ g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (block_matrix_embedding_good_triples_height p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → height_bounded_polynomial_parametrization M δ D H V → bounded_fibration_lie_section Γ M ((D + H + 2) ^ finsupp_of_fin_function g (n + 1) M (δ + n + 1)) V
end good_triples_height
