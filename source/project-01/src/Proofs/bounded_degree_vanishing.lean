import Proofs.theta_series_quadratic_forms_5

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def iterated_power_tower_bounded_height_finiteness : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iterated_power_tower_bounded_height_finiteness k x

def complex_structure_matrix {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def coeff_bounded_radical_ideal (K : Set ℂ) (M δ : ℕ) (V : Set (valuation_ring_structure g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ), (∀ P ∈ 𝒢, complex_structure_matrix K δ P) ∧
    V = {τ ∈ symm_implies g | ∀ P ∈ 𝒢, eval (rational_theta_series M τ) P = 0}

def sparse_generator_exists (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (valuation_ring_structure g)) : Prop :=
  ∀ c : Fin (w + 2) → extended_index_type_sieve_bilinear_intersection_axioms g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ complex_structure_matrix K e P ∧
    ∀ τ ∈ W, eval (rational_theta_series M τ ∘ c) P = 0

def graded_finite_generation (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def lattice_invariant_set (Γ : Subgroup (multiplicative_submultiplicative g)) (ω : ℝ) (S : Set (valuation_ring_structure g)) : Prop :=
  ∃ (γ : multiplicative_submultiplicative g) (𝔥 : Lie g), S = orbit_action Γ (H_det_one γ.1 '' h_omega_set 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : real_matrix g ℤ, B = int_to_rat_matrix Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def minimal_prime_property (Γ : Subgroup (multiplicative_submultiplicative g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (valuation_ring_structure g)) : Prop :=
  {W | is_maximal_irreducible_in (triple_from_pair Γ) Γ V W}.Finite ∧ ({W | is_maximal_irreducible_in (triple_from_pair Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, is_maximal_irreducible_in (triple_from_pair Γ) Γ V W → sparse_generator_exists K M (dim (triple_from_pair Γ) W) ω W ∧
      ∃ S, IsLeast {S | schneider_transcendence_height Γ S ∧ W ⊆ S} S ∧ lattice_invariant_set Γ ω' S

def height_bounded_by (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (multiplicative_submultiplicative g), (∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) → ∀ V, ring_like_structure_on_relation (triple_from_pair Γ) V →
    (∃ δ D K, graded_finite_generation D K ∧ coeff_bounded_radical_ideal K M δ V) ∧
    ∀ δ D e K, 0 < e → graded_finite_generation D K → coeff_bounded_radical_ideal K M δ V →
      minimal_prime_property Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∀ g, chain_threshold_structure fun M => ∃ C κ, height_bounded_by g M C κ

def tag_of (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def sum_lo_sq_times (M : ℕ) : ℕ := ack 5 (M + 999)
def product_finite_type (g M δ e : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness (16 * g ^ 4 + 40) (δ + e + sum_lo_sq_times M)

def reduction_axioms : Prop := ∀ g M, 0 < M → tag_of g ∣ M → height_bounded_by g M (product_finite_type g M) (sum_lo_sq_times M)

theorem reduction_axioms.parametrization_bound_conjecture (h : reduction_axioms) : separating_polynomial_property_bounded_degree_variety_conjectures := fun g =>
  ⟨tag_of g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end approximation_growth_bounds
