module
public import Proofs.bounded_height_covering

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

def minkowski_bound_base (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

def cubic_degree_bound_bounded_height_framework (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def quintic_degree_bound_bounded_height_framework (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def mixed_degree_bound_bounded_height_framework (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def combined_degree_bound_bounded_height_framework (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k)
def inverse_square_bound_bounded_height_framework (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem discriminant_lower_bound_number_field (F : Type) [Field F] [NumberField F] : 1 ≤ minkowski_bound_base F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold minkowski_bound_base
  linarith

theorem combined_degree_bound_positivity (k : ℕ) : 0 < combined_degree_bound_bounded_height_framework k := by
  unfold combined_degree_bound_bounded_height_framework cubic_degree_bound_bounded_height_framework
  positivity

theorem lower_bound_by_square (k : ℕ) : k ^ 2 ≤ combined_degree_bound_bounded_height_framework k := by
  unfold combined_degree_bound_bounded_height_framework
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k := by
    have : 0 < cubic_degree_bound_bounded_height_framework k := by unfold cubic_degree_bound_bounded_height_framework; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2

structure integral_basis_structure_bounded_height_framework (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  nat_degree_eq_3 : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  bezout_identity_polynomial : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  negation_vector_bound_4 : negation_vector Δ ≤ cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F
  coeff_negation_bound : ∀ i, negation_vector (f.coeff i) ≤ cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F
  hθ : Real.log (max 1 (house (θ : F))) ≤ cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  w_negation_bound : ∀ x a, negation_vector (co x a) ≤ Real.log (max 1 (house (x : F))) + cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F

def double_variable_polynomial_map {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def sign_renamed_polynomial {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def teichmuller_vanishing_condition (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' i)) τ' γ'
      (fun j _ => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z') G = 0

def number_field_teichmuller_vanishing (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, map_stab p _ _ (X (u j, i))) ^ g j) s,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end bounded_height_framework
