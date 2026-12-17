module
public import Proofs.hecke_period_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def lower_unipotent_matrix_valuation_height_bounds_5_3 (M : ℕ) : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two]⟩

def has_q_expansion_meromorphic (w : ℍ → ℂ) : Prop :=
  ∃ (u : ℂ → ℂ) (b : ℕ → ℤ), MeromorphicOn u (Metric.ball 0 1) ∧
    (∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ)) ∧
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (u q)

def injective_fiber_bound_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → has_q_expansion_meromorphic w →
    (∀ τ : ℍ, w (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def analytic_coefficient_inequality : Prop :=
  ∀ (M e : ℕ) (Y S K : ℝ) (G : ℂ → ℂ), 1 ≤ M → 0 < Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) → 1 ≤ K →
    AnalyticOnNhd ℂ G (Metric.closedBall 0 (exp (-2 * π * Y))) → 1 ≤ ‖G 0‖ →
    (∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ S) →
    (∀ τ : ℍ, τ.im = Y → |M * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ : ℍ))‖) →
      2 * π * e * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤ log S + 2 * Y * log K

def power_series_integer_combination : Prop :=
  ∀ (ι : Type) [Fintype ι] (e : ℕ) (S : ℝ) (a : ι → PowerSeries ℤ) (B : PowerSeries ℂ), 1 ≤ e →
    2 * e ≤ Fintype.card ι → 1 ≤ S → PowerSeries.constantCoeff B = 1 →
    (∀ i, ∀ j < e, ‖PowerSeries.coeff j (B * (a i).map (Int.castRingHom ℂ))‖ ≤ S) →
      ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ 3 * Fintype.card ι * S) ∧
        ∀ j < e, PowerSeries.coeff j (∑ i, c i • a i) = 0

def eta_series_power_series : Prop :=
  ∃ (C : ℝ) (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def meromorphic_factorization : Prop :=
  ∀ (u : ℂ → ℂ) (r : ℝ), MeromorphicOn u (Metric.ball 0 1) → AnalyticAt ℂ u 0 → r < 1 →
    ∃ (B : Polynomial ℂ) (A : ℂ → ℂ), B.eval 0 = 1 ∧ AnalyticOnNhd ℂ A (Metric.closedBall 0 r) ∧
      ∀ q : ℂ, ‖q‖ ≤ r → B.eval q ≠ 0 → A q = B.eval q * u q

def sl2z_action_upper_half_plane : Prop :=
  ∀ (w : ℍ → ℂ) (m k : ℕ) (γ : Fin m → SL(2, ℤ)) (P : Fin m → ℍ → ℂ),
    (∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) = ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ k * P i τ) →
    ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
    {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0}.Countable → ¬ {τ : ℍ | ∀ i, P i τ = 0}.Countable

def modular_power_series_analysis : Prop :=
  analytic_coefficient_inequality → power_series_integer_combination → eta_series_power_series → meromorphic_factorization → sl2z_action_upper_half_plane → injective_fiber_bound_valuation_height_bounds_5_3

def separating_fiber_bound_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → has_q_expansion_meromorphic w → has_q_expansion_meromorphic w' →
    (∀ τ : ℍ, w (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w τ) → (∀ τ : ℍ, w' (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def upper_half_plane_fundamental_lemmas : Prop := injective_fiber_bound_valuation_height_bounds_5_3 → separating_fiber_bound_valuation_height_bounds_5_3

noncomputable def weight4_eisenstein_series (M : ℕ) (τ : ℍ) : ℂ :=
  ∑' v : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}, EisensteinSeries.eisSummand 4 v τ

def eisenstein_q_expansion : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ M : ℕ, 5 ≤ M → ∃ b : ℕ → ℤ, ∀ τ : ℍ,
    HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (κ * weight4_eisenstein_series M τ)

def eisenstein_series_bounds : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∀ γ : SL(2, ℤ),
    weight4_eisenstein_series M ∣[(4 : ℤ)] γ = weight4_eisenstein_series M ↔ γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M

def eisenstein_separating_property_valuation_height_bounds_5_3 : Prop :=
  ∀ M : ℕ, 5 ≤ M → ∃ w : ℍ → ℂ, has_q_expansion_meromorphic w ∧ (∀ γ ∈ Gamma1 M, ∀ τ, w (γ • τ) = w τ) ∧
    ∀ γ : SL(2, ℤ), γ ∉ Gamma1 M → -γ ∉ Gamma1 M → {τ : ℍ | w (γ • τ) = w τ}.Countable

def q_series_analytic_properties : Prop := eisenstein_q_expansion → eisenstein_series_bounds → eisenstein_separating_property_valuation_height_bounds_5_3

def sl2z_coprime_bounds : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ s : Finset SL(2, ℤ), M ^ 2 ≤ 8 * s.card ∧
    ∀ σ ∈ s, ∀ σ' ∈ s, (σ * σ'⁻¹ ∈ Gamma1 M ∨ -(σ * σ'⁻¹) ∈ Gamma1 M) → σ = σ'

def weierstrass_sigma_properties : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), Meromorphic (elliptic_differential W L) ∧
    (∀ l ∈ L.lattice, ∀ z, elliptic_differential W L (z + l) = elliptic_differential W L z) ∧
    ∀ l ∉ L.lattice, {z | elliptic_differential W L (z + l) = elliptic_differential W L z}.Countable

def bounded_distinct_orbit_points_exist_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    hecke_recurrence W a → coeffs_match_qexpansion f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, period_function a (δ i • I) - period_function a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def modular_group_cusp_countability : Prop :=
  separating_fiber_bound_valuation_height_bounds_5_3 → eisenstein_separating_property_valuation_height_bounds_5_3 → sl2z_coprime_bounds → weierstrass_sigma_properties → q_series_convergence_property_valuation_height_bounds_5_4 → cusp_form_analyticity →
    bounded_distinct_orbit_points_exist_valuation_height_bounds_5_3

def additive_hom_lattice : Prop := bounded_distinct_orbit_points_exist_valuation_height_bounds_5_3 → cusp_form_multiplier_property_valuation_height_bounds_5_3 → cusp_form_analyticity → logarithmic_coefficient_bound_valuation_height_bounds_5_3

end valuation_height_bounds_4
