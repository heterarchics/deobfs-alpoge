import Proofs.prime_existence_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

section combinatorial_structure_probabilistic_independence_bounds_2
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev combinatorial_structure_probabilistic_independence_bounds_2 (ι : Type) : Type := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) :=
  eval₂ (Int.castRingHom _) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f
def def_witt_coeff_power (f : MvPolynomial ι ℤ) : combinatorial_structure_probabilistic_independence_bounds_2 p n ι := map_stab p _ _ (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f)
def symbol_ideal_submodule (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p n ι) :=
  evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (fun i => symbol p n (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k
def compatible_extension (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) : Prop :=
  def_witt_coeff_power p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {def_witt_coeff_power p n (μ ψ)} *
    (weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ symbol_ideal_submodule p n k ρ
end combinatorial_structure_probabilistic_independence_bounds_2

def to_fin_conversion {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def top_val {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def period_matrix_structure {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure abelian_data (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : m3_bound_coefficient n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ approximation_by_surjective_eval n (z l) ∧ log_house (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, period_matrix_structure k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, period_matrix_structure k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ log_house (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, period_matrix_structure k w (μ f ψ) (mu f ψ) ∧ log_house (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * top_val v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  distance_p1X_2L : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - to_fin_conversion v (aeval z (Λ (fin v)))) * top_val v + ∑ v : InfinitePlace F, v.mult * V v

def abelian_data.good_prime_condition {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : abelian_data F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι) : Prop :=
  P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, compatible_extension p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def bound_k (k : ℕ) : ℕ := 1000 * k ^ 4
def bound_B_flatness_system_polynomials_and_solution_existence (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * bound_k k * (B (bound_k k) + 1)) ^ 2

def main_existence_statement_flatness_system_polynomials_and_solution_existence (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : abelian_data F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → cone_height M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p) (u : witt_vector_over_Zp p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.good_prime_condition p P → ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def uniform_bound_property_diophantine_approximation_framework_2 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → flat_bound_property E n (5 * a ^ 2) B →
  main_existence_statement_flatness_system_polynomials_and_solution_existence E n a (bound_B_flatness_system_polynomials_and_solution_existence B)

end bounded_height_framework.Flat
