import Mathlib
import Proofs.good_uniformization_hypotheses
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def coeff_existence_over_K {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : topologically_generates g × topologically_generates g) γ => ((π γ).1 x.1 x.2 : ℚ))
def invariant_mean_property {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ coeff_existence_over_K π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def derivation_element {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (R : Type) [Field R] (a : matrix_over g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (coord_is_special R (π γ) - 1) ∧
    ∀ b : matrix_over g R, a * b - b * a = ∑ γ ∈ s, t γ • (conjugate_by_gamma_group_action_analytic_solution R (π γ) b - b)
def col_dual_map {g : ℕ} (v : upper_triangle_function g) : matrix_over g ℝ := -(Matrix.J (Fin g) ℝ * upper_to_real_block v)
def int_to_real_matrix_map {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def existence_of_special_representations : Prop := ∀ g : ℕ, (∃ R : positive_definite_rep_data g (topologically_generates g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.to_matrix_map a = a) ∧ ∀ v, generic_lower_right_block R.Hp (upper_to_real_block v) = col_dual_map v) ∧
  ∃ R : positive_definite_rep_data g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.to_matrix_map a = 0
def special_representations_implication : Prop := beta_representation_prop → galois_sum_bound → strip_domain_existence → conjecture_main → existence_of_special_representations
def number_theoretic_transfer : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : positive_definite_rep_data g p),
  (∀ R' : positive_definite_rep_data g q, (∃ Z : positive_definite_rep_data g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.to_matrix_map a = fromBlocks (R.to_matrix_map a) 0 0 (R'.to_matrix_map a)) ∧
    ∃ Z : positive_definite_rep_data g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : positive_definite_rep_data g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.to_matrix_map a = blockDiagonal fun _ => R.to_matrix_map a) ∧
    ∀ A, generic_lower_right_block Z.Hp A = blockDiagonal fun _ => generic_lower_right_block R.Hp A
def main_conjecture_chain_4 : Prop := strip_domain_existence → number_theoretic_transfer
def existence_axiom : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ coeff_existence_over_K π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : positive_definite_rep_data g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def decomposition_implication_good_uniformization_hypotheses_2 : Prop := existence_of_special_representations → number_theoretic_transfer → existence_axiom
def combined_property_def : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsPreconnected S → ∀ φ : full_point G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → full_point G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def analytic_constant_implication : Prop := lattice_fundamental_domain_bound → combined_property_def
def separable_element : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ (g : ℕ) (X : equivariant_projection S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : positive_definite_rep_data g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (generic_lower_right_block R.Hp (upper_to_real_block (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * int_to_real_matrix_map (R.ρ (X.π γ)) = int_to_real_matrix_map (R.ρ (X.π γ)) * P
def main_implication_chain_good_uniformization_hypotheses_2 : Prop := beta_representation_prop → derivation_integrality → strip_domain_existence → local_diffeomorphism_consequences → residue_ring_homomorphism → combined_property_def → separable_element
def connected_periodicity_implies_pi_condition : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ (g : ℕ) (X : equivariant_projection S Γ g), invariant_mean_property X.π
def main_implication_chain_1_good_uniformization_hypotheses_3 : Prop := number_theoretic_transfer → existence_axiom → separable_element → connected_periodicity_implies_pi_condition
def submodule_span_condition_good_uniformization_hypotheses : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ (g : ℕ) (X : equivariant_projection S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : positive_definite_rep_data g p), ∀ q ∈ S, ∀ q' ∈ S, R.to_matrix_map (upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => int_to_real_matrix_map (R.ρ (X.π γ)) - 1)
def main_implication_chain_2_good_uniformization_hypotheses_3 : Prop := existence_of_special_representations → number_theoretic_transfer → residue_ring_homomorphism → submodule_span_condition_good_uniformization_hypotheses
def rational_and_real_valuation_conditions : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ (g : ℕ) (X : equivariant_projection S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, derivation_element X.π ℝ (upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1))) ∧
    ∀ 𝔫, minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, derivation_element X.π ℚ a
def false_case_hypothesis_bundle : Prop := exists_representations_on_product → existence_of_special_representations → number_theoretic_transfer → uniform_nonvanishing_bound_abc_approximation_bounds_2 → submodule_span_condition_good_uniformization_hypotheses → rational_and_real_valuation_conditions
def complex_torus_lattice : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g), ∀ f ∈ coeff_existence_over_K π, (fun γ => f γ⁻¹) ∈ coeff_existence_over_K π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ coeff_existence_over_K π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ coeff_existence_over_K π ∧ w k ∈ coeff_existence_over_K π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def submodule_shift_invariance_good_uniformization_hypotheses : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* multiplicative_submultiplicative g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ coeff_existence_over_K π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ coeff_existence_over_K π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def representation_implies_submodule_invariance : Prop := complex_torus_lattice → submodule_shift_invariance_good_uniformization_hypotheses
def ideal_membership_and_gamma_invariance : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point G d e))
  (Γ : Subgroup (multiplicative_submultiplicative G)), good_set_conditions h S Γ → IsConnected S → ∀ (g : ℕ) (X : equivariant_projection S Γ g) 𝔫,
    minimal_lie_subalgebra_condition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ commutator_span (𝔫 : Set (matrix_over g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, conjugate_by_gamma_group_action_analytic_solution ℚ (X.π γ) a ∈ 𝔫
def main_implication_chain_4_good_uniformization_hypotheses : Prop := galois_sum_bound → strip_domain_existence → lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2 → coeff_map_ideal_image → lie_subalgebra_prime_chain → ideal_membership_and_gamma_invariance

end theta_series_lie_algebra.good_uniformization_hypotheses
