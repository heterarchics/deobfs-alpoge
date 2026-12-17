import Proofs.probabilistic_independence_bounds_3
import Proofs.frobenius_lift_filtration
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.index_type_convenience
import Proofs.bounded_height_base
import Proofs.bounded_height_framework
import Proofs.homogeneous_polynomial_existence
import Proofs.prime_factorization_bounds
import Proofs.abc_height_conjecture
import Proofs.abc_conjecture_formulation

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

def cubic_degree_bound_number_field_height_witt (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def quintic_degree_bound_number_field_height_witt (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def mixed_degree_bound_number_field_height_witt (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def combined_degree_bound_number_field_height_witt (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (mixed_degree_bound_number_field_height_witt k k + quintic_degree_bound_number_field_height_witt k + cubic_degree_bound_number_field_height_witt k)

def inverse_square_bound_bounded_height_framework (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem k_squared_le_combined_bound (k : ℕ) : k ^ 2 ≤ combined_degree_bound_number_field_height_witt k := by
  have : 0 < cubic_degree_bound_number_field_height_witt k := by unfold cubic_degree_bound_number_field_height_witt; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ combined_degree_bound_number_field_height_witt k := by unfold combined_degree_bound_number_field_height_witt; nlinarith

structure number_field_power_basis_structure (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  two_generator_ideal_integer_bound : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  negation_bound_2 : bounded_height_framework.negation_vector Δ ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  coeff_height_bound : ∀ i, bounded_height_framework.negation_vector (f.coeff i) ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  log_house_bound_house_infinite_place_bounds : Real.log (max 1 (house (θ : F))) ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  product_expansion_via_structure_constants : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  algebraic_integer_coefficient_log_bound :
    ∀ x a, bounded_height_framework.negation_vector (co x a) ≤ Real.log (max 1 (house (x : F))) + cubic_degree_bound_number_field_height_witt d *
        bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F

def homogenize_from_univariate {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def sign_adjusted_renamed_polynomial {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def def_witt_vector_vanishing_condition (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ bounded_height_framework.null (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
      (fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' i)) τ' γ'
      (fun j _ => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z') G = 0

def def_number_field_witt_vanishing (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ bounded_height_framework.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, map_stab p _ _ (X (u j, i))) ^ g j) s,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end multivariate_polynomial_homogeneous.number_field_height_witt
