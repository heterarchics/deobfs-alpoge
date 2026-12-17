import Proofs.flat_solution_system

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def abelian_data.bijective_point_evaluation_structure {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : abelian_data F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * m3_bound_coefficient n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
def flat_height_bound_statement (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : abelian_data F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.bijective_point_evaluation_structure x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename x h) ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {P | c.good_prime_condition p P} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
def flat_main_proposal : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → flat_bound_property E n (7 * a) B →
  flat_height_bound_statement E n a (bound_B_flatness_system_polynomials_and_solution_existence B)

def flat_auxiliary_division_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 → log_house a ≤ θ → log_house b ≤ θ →
  32 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * log_house M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      log_house s ≤ Real.log N - θ / 2 ∧ log_house t ≤ Real.log N - θ / 2
def witt_rename_commute : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) fun l => teichm_ller_lift p (fun _ : ι' => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (f l)
  (∀ P ∈ symbol_ideal_submodule p n k ρ, φ P ∈ symbol_ideal_submodule p n k ρ') ∧ (∀ x, φ (def_witt_coeff_power p n x) = def_witt_coeff_power p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D, φ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D) ∧
  ∀ P ∈ Witt_null_submodule_construction p n k (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (ρ i)) (fun _ => u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ Witt_null_submodule_construction p n k (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (ρ' i)) u' e τ' γ 1
def flat_key_membership_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) → u 1 = x 2 → e 1 = G →
  def_witt_coeff_power p n Ω ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k₁ ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ W → W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  def_witt_coeff_power p n Ω * map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename ![x 0, x 1] h) ∈
    (evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (ρ i)) ⊔
      Witt_null_submodule_construction p n k' (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (ρ i)) u e τ γ 1) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k₁ →
  def_witt_coeff_power p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ Witt_null_submodule_construction p n k' (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (ρ i)) u e τ γ 2

abbrev flat_variable_index_type (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
def flat_polynomial_construction {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ
  | .inl i => rename .inl (flat_system_polynomials ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (flat_variable_index_type ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

def witt_coeff_power_rename : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : abelian_data F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ → flat_variable_index_type ι Φ Ψ) (e : ℕ → ℕ) (τ : flat_variable_index_type ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 = .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename x h) ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {P | c.good_prime_condition p P} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k →
  def_witt_coeff_power p n (omega c.Λ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * k + 2 : ℕ) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ ((W + 1) * t) ∧
    def_witt_coeff_power p n (omega c.Λ) * map_stab p (fun _ : flat_variable_index_type ι Φ Ψ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' (fun i => symbol p n (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j i)) ⊔ Witt_null_submodule_construction p n k'
        (fun i => map (Int.castRingHom (witt_vector_over_Zp p)) (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * k + 2 : ℕ)

def flat_evaluation_vanishing_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : abelian_data F n k ι κ Φ Ψ) (H : flat_solution_structure c) (x : Fin 2 → ι), 0 < n → 3 ≤ k → Fintype.card Φ ≤ k → c.bijective_point_evaluation_structure x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * cone_height a ∧ log_house a ≤ 2 * c.θ ∧
    log_house M ≤ c.θ ∧ log_house β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : flat_variable_index_type ι Φ Ψ → 𝓞 F) (e : flat_variable_index_type ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧ e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, approximation_by_surjective_eval n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        log_house (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (flat_polynomial_construction c.ρ c.Λ c.μ c.use x j r) = 0

def flat_implication_step : Prop := witt_rename_commute → witt_coeff_power_rename
def flat_nonneg_house_bound : Prop := divisibility_ideal_closure_properties → flat_p_adic_lift_prop → exp_poslog_bound → flat_auxiliary_division_statement → flat_evaluation_vanishing_statement
def flat_condition_a_defined : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → division_approximation_property_algebraic_number_theory_minkowski → flat_auxiliary_division_statement
def flat_condition_b_defined : Prop := flat_structure_nonempty_prop → witt_poly_evaluation → flat_evaluation_vanishing_statement → witt_coeff_power_rename → flat_key_membership_statement → flat_main_proposal

end bounded_height_framework.Flat
