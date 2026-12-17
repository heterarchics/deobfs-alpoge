module

public import Proofs.automorphism_energy
public import Proofs.integral_bilinear_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.floor_round_down_discretization
open additive_combinatorics_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def floor_round_down (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem floor_round_down_le_self {ε : ℝ≥0} (x : ℝ≥0) : floor_round_down ε x ≤ x := by
  unfold floor_round_down
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem floor_round_down_gap {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - floor_round_down ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < floor_round_down ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = floor_round_down ε x + ε := by unfold floor_round_down; ring
  have : (x : ℝ) < (floor_round_down ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem floor_round_down_monotone (ε : ℝ≥0) : Monotone (floor_round_down ε) := fun x y h => by
  unfold floor_round_down
  gcongr

theorem floor_round_down_zero (ε : ℝ≥0) : floor_round_down ε 0 = 0 := by simp [floor_round_down]

theorem floor_round_down_measurable {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => floor_round_down ε (f μ) := by
  unfold floor_round_down
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def round_down_family (ε : ℝ≥0) (a : bounded_measurable_function L) : bounded_measurable_function L := fun τ k μ => floor_round_down ε (a τ k μ)

theorem round_down_preserves_condition {g : Parameters} {m : ℕ} {a : bounded_measurable_function L} (ε : ℝ≥0) (ha : bounded_measurable_function.is_pull_family g m a) : bounded_measurable_function.is_pull_family g m (round_down_family ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => floor_round_down_measurable (hm k) ε, ⟨B, fun k μ => (floor_round_down_le_self _).trans (hB k μ)⟩,
    fun k μ => floor_round_down_monotone ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (floor_round_down_le_self _).trans (h1 k μ)⟩
  · funext μ
    simp [round_down_family, hz k hk, floor_round_down_zero]
  · simp only [round_down_family]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [round_down_family]
    rw [h0 k μ hμ, floor_round_down_zero]

theorem grid_point_in_interval {g : Parameters} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.pairing_map i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.h_eta_pos_4
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.beta_pos_x.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def def_height_bounds_and_constructions_3 (g : Parameters) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem grid_endpoint_in_set (g : Parameters) (i : ℕ) : def_height_bounds_and_constructions_3 g i ∈ g.pairing_map i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.beta_pos_x, le_rfl⟩
  nlinarith [g.h_eta_pos_4]

def sign_to_pair (g : Parameters) (n N : ℕ) (ε : ℝ≥0) (a : bounded_measurable_function L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (def_height_bounds_and_constructions_3 g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem floor_div_bound_by_N {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem equal_indices_implies_equal_rounded {g : Parameters} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : bounded_measurable_function L}
    (ha : bounded_measurable_function.is_pull_family g m a) (hb : bounded_measurable_function.is_pull_family g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : sign_to_pair g n N ε a = sign_to_pair g n N ε b) : round_down_family ε a = round_down_family ε b := by
  funext τ k μ
  simp only [round_down_family]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      have hp := grid_endpoint_in_set g i
      rw [(ha τ).2.1.1 k i hi μ h_is_integral_8 _ hp, (hb τ).2.1.1 k i hi μ h_is_integral_8 _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [sign_to_pair] at hc
      rw [min_eq_right (floor_div_bound_by_N hN ((ha τ).2.2 k _)),
        min_eq_right (floor_div_bound_by_N hN ((hb τ).2.2 k _))] at hc
      simp only [floor_round_down, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem rounding_error_bound_floor_round_down_discretization {g : Parameters} {m : ℕ} {a : bounded_measurable_function L} (ha : bounded_measurable_function.is_pull_family g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    energy_form m a (round_down_family ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (round_down_family ε a τ k μ : ℝ) * round_down_family ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * round_down_family ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (grid_point_in_interval hi hmem))
    have nonvanishing_log_representation : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.beta_pos_x.ne', Real.log_exp]
    rw [← nonvanishing_log_representation]
    refine integrable_product_integral_bilinear_bound.integral_bilinear_bound_integrable_product_integral_bilinear_bound ((ha τ).1.1 k) (floor_round_down_measurable ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (floor_round_down_le_self _).trans ((ha τ).2.2 k μ)) g.beta_pos_x ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (by have := g.h_eta_pos_4; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [round_down_family, h0, floor_round_down_zero]
    · intro μ
      have h1 : ((floor_round_down ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast floor_round_down_le_self _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (floor_round_down ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact floor_round_down_gap hε _
  unfold energy_form automorphism_family_distance weighted_integral_sum_additive_combinatorics_sieve
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.floor_round_down_discretization
