import Proofs.witt_vector_polynomial

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
def flat_system_polynomials {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
def cast_succ_2 (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : combinatorial_structure_probabilistic_independence_bounds_2 p n ι →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] combinatorial_structure_probabilistic_independence_bounds_2 p n (Ext ι Φ Ψ) :=
  ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) fun l => teichm_ller_lift p (fun _ : Ext ι Φ Ψ => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl l)

def flat_discriminant_bound_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, approximation_by_surjective_eval n (Δ * x)) ∧ 4 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ m3_bound_coefficient n F ∧ 40 ≤ m3_bound_coefficient n F
def flat_solution_existence_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : abelian_data F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 → 4 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, log_house (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ cone_height (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤
      finrank ℚ F * cone_height (∑ f, y f * aeval c.z (c.Λ f))
def flat_U_M_existence_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : abelian_data F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ log_house M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ log_house U ≤ cone_height Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * cone_height Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - to_fin_conversion v (aeval c.z (c.Λ (c.fin v)))) * top_val v ≤
      finrank ℚ F * cone_height U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ log_house (B f) ≤ log_house U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def exp_poslog_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, log_house ((N : 𝓞 F) + m * u) ≤ log_house u + Fintype.card Φ * b + Real.log (3 * approximation_constant F) ∧
    ∀ f, log_house (((N : 𝓞 F) + m * u) * y f) ≤ log_house u + Fintype.card Φ * b + Real.log (3 * approximation_constant F)
structure flat_solution_structure {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c : abelian_data F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, approximation_by_surjective_eval n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ m3_bound_coefficient n F ∧ 40 ≤ c.θ ∧ log_house M ≤ c.θ ∧ log_house U ≤ 14 * k ^ 3 * c.θ ∧
    cone_height (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, log_house (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ cone_height U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x =
    A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ log_house (B f) ≤ log_house U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def flat_structure_nonempty_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : abelian_data F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (flat_solution_structure c)
def flat_p_adic_lift_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : abelian_data F n k ι κ Φ Ψ) (H : flat_solution_structure c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k → 2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, approximation_by_surjective_eval n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ log_house (Y l) - e l * Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (flat_system_polynomials c.ρ c.Λ c.μ c.use j) = 0
def ghost_witt_vector_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t → (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → (∀ f, compatible_extension p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) →
  ∃ R : Φ → Ψ → combinatorial_structure_probabilistic_independence_bounds_2 p n ι,
    def_witt_coeff_power p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, def_witt_coeff_power p n (X (.inr (.inr (.inr (f, ψ, false))))) * cast_succ_2 p n (R f ψ) ∈
      Witt_null_submodule_construction p n k' (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (flat_system_polynomials ρ Λ μ use i)) (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
    ∀ f, def_witt_coeff_power p n (Λ f) * P - ∑ ψ ∈ use f, def_witt_coeff_power p n (μ f ψ) * R f ψ ∈ symbol_ideal_submodule p n k ρ
def witt_poly_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι → witt_vector_over_Zp p), 0 < n →
  (∀ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z (def_witt_coeff_power p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ symbol_ideal_submodule p n k ρ, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → witt_vector_over_Zp p) (P : combinatorial_structure_probabilistic_independence_bounds_2 p n ι), ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => n) z' (cast_succ_2 p n P) =
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (fun l => z' (.inl l)) P

def flat_main_implication_flatness_system_polynomials_and_solution_existence : Prop := different_ideal_power_divisibility → bounded_approximation_property_algebraic_number_theory_minkowski → flat_discriminant_bound_prop
def house_place_log_bounds : Prop := approximation_property_algebraic_number_theory_minkowski → flat_solution_existence_prop
def flat_condition_a : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → division_approximation_property_algebraic_number_theory_minkowski → flat_U_M_existence_prop
def flat_condition_b : Prop := approximation_property_algebraic_number_theory_minkowski → exp_poslog_bound
def flat_condition_c : Prop := flat_discriminant_bound_prop → flat_solution_existence_prop → flat_U_M_existence_prop → flat_structure_nonempty_prop
def flat_condition_d : Prop := divisibility_ideal_closure_properties → exp_poslog_bound → flat_p_adic_lift_prop
def flat_condition_e : Prop := flat_structure_nonempty_prop → flat_p_adic_lift_prop → ghost_witt_vector_identities → witt_poly_evaluation → uniform_bound_property_diophantine_approximation_framework_2

end bounded_height_framework.Flat
