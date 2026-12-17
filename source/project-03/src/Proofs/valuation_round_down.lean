module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_rounding_grid
open Finset NumberField IsDedekindDomain valuation_algebraic_properties_2
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def translate_set_by_valuation (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q k}

def delta_div_three (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - delta_div_three Δ + 1

def step_three (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + delta_div_three Δ * ((valuation_log_val q c - m c) / delta_div_three Δ)

theorem delta_div_three_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < delta_div_three Δ := by
  unfold delta_div_three; omega

theorem valuation_round_down_upper_bound (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : step_three q m Δ c ≤ valuation_log_val q c := by
  have h := delta_div_three_pos hΔ
  unfold step_three
  have := Int.mul_ediv_add_emod (valuation_log_val q c - m c) (delta_div_three Δ)
  have := Int.emod_nonneg (valuation_log_val q c - m c) h.ne'
  linarith

theorem valuation_round_down_lower_bound (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : valuation_log_val q c < step_three q m Δ c + delta_div_three Δ := by
  have h := delta_div_three_pos hΔ
  unfold step_three
  have := Int.mul_ediv_add_emod (valuation_log_val q c - m c) (delta_div_three Δ)
  have := Int.emod_lt_of_pos (valuation_log_val q c - m c) h
  linarith

theorem valuation_separation_dichotomy (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (lift Δ + step_three q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * valuation_log_val q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := valuation_ratio_bound_valuation_algebraic_properties_2 q h₀ he h
  have := valuation_round_down_lower_bound q m hΔ c₀
  unfold lift delta_div_three at *
  omega

theorem valuation_quotient_approximation_valuation_rounding_grid {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : valuation_log_val q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ valuation_log_val q c) (ht₀ : t₀ - t ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n + g))
    (h_u0_le_u : u₀ - t * c ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n + g + e)) : c - u₀ / t₀ ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (g + e) := by
  have h_t0_ne_zero : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [valuation_neg_brunn_minkowski_lattice] at h; omega
  have hc0_3 : valuation_log_val q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := valuation_add_le_min_valuation_algebraic_properties_2 q hd ht (by rw [← h1]; exact h_t0_ne_zero)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have h_card_sum_2 := valuation_add_le_min_valuation_algebraic_properties_2 q h_t0_ne_zero (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, valuation_neg_brunn_minkowski_lattice] at h_card_sum_2
    omega
  have hnum : c * t₀ - u₀ ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (valuation_add_subgroup_valuation_algebraic_properties_2 q (n + g + e)).sub_mem ?_ h_u0_le_u
    exact valuation_subgroup_antitone q (by omega) (valuation_subgroup_mul_shift q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := valuation_subgroup_mul_shift q hnum (inv_ne_zero h_t0_ne_zero)
  rw [valuation_inv_brunn_minkowski_lattice, hc0_3] at this
  exact valuation_subgroup_antitone q (by omega) this

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_rounding_grid
