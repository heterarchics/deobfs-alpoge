module
public import Proofs.teichmuller_matrix_separation
public import Proofs.sl2_projective_action
public import Proofs.qexpansion_algebra
public import Proofs.modular_forms_sl2z
public import Proofs.power_series_multidiff

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem constant_power_series_approximation (p : ℕ) (c : ℂ) :
    has_sum_qparam_condition p 0 (fun _ => c) (PowerSeries.C c) := by
  intro τ
  convert hasSum_single (0 : ℕ) _ using 1
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

private theorem product_of_approximations_valuation_height_bounds_5_3 {ι : Type*} {p A : ℕ} (hp : 0 < p) (t : Finset ι)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, has_sum_qparam_condition p A (f i) (φ i)) :
    has_sum_qparam_condition p (t.card * A) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using constant_power_series_approximation p 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self i t)).mul hp
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem modular_form_product_identity (hS : sl2_action_polynomial_identity) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (p : ℕ) [Fact (1 < p)]
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k m : ℕ) (c y : ℂ),
      (a, b) ∈ s ∧ 0 < k ∧ (∀ x ∈ s, x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2) ∧
      c ≠ 0 ∧ y ∈ teichmuller_ring p ∧ c * y = (p : ℂ) ^ m ∧
      ∀ τ, (∏ x ∈ s, (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ) ^ k = c := by
  classical
  obtain ⟨s, k, c, map_4, hk, hs, hc⟩ := product_power_constancy_valuation_height_bounds_5 hS left_kernel_of_one_minus_eps p a b ha hb hab hab'
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  have exp_nilpotent_intertiner : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      x ∈ s → (∀ n, PowerSeries.coeff n β ∈ teichmuller_ring p) ∧
        has_sum_qparam_condition p (2 * p) (fun τ => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ) β ∧
        y ∈ teichmuller_ring p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
        PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨h1, h2, h3, h4⟩ := hs x hx
      obtain ⟨β, r, m, y, H⟩ := pdescent_coefficient_existence p x.1 x.2 h1 h2 h3 h4
      exact ⟨β, r, m, y, fun _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hx⟩
  choose β r m y hβ using exp_nilpotent_intertiner
  have hfac : ∀ x, ∃ γ : PowerSeries ℂ, x ∈ s → β x = PowerSeries.X ^ r x * γ := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨γ, hγ⟩ := PowerSeries.X_pow_dvd_iff.2 (hβ x hx).2.2.2.1
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose γ hγ using hfac
  have hlead : ∀ x ∈ s, PowerSeries.coeff 0 (γ x) = PowerSeries.coeff (r x) (β x) := by
    intro x hx
    rw [hγ x hx]
    have := PowerSeries.coeff_X_pow_mul (γ x) (r x) 0
    rw [zero_add] at this
    exact this.symm
  have kernel_nonzero : ∀ x ∈ s, PowerSeries.coeff (r x) (β x) ≠ 0 := by
    intro x hx h0
    have := (hβ x hx).2.2.2.2
    rw [h0, zero_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne') this.symm
  set R := k * ∑ x ∈ s, r x with hR
  set G := (∏ x ∈ s, γ x) ^ k with hG
  set B := k * (s.card * (2 * p)) with hB
  have hFG : (∏ x ∈ s, β x) ^ k = PowerSeries.X ^ R * G := by
    rw [Finset.prod_congr rfl hγ, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow,
      ← pow_mul, mul_comm (∑ x ∈ s, r x) k]
  have h_min_spec : PowerSeries.coeff 0 G = (∏ x ∈ s, PowerSeries.coeff (r x) (β x)) ^ k := by
    rw [hG, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_prod,
      Finset.prod_congr rfl fun x hx => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hlead x hx]]
  have g_zero_ne_zero : PowerSeries.coeff 0 G ≠ 0 := by
    rw [h_min_spec]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 kernel_nonzero)
  have h1 : has_sum_qparam_condition p B (fun _ => c) ((∏ x ∈ s, β x) ^ k) := by
    have H := (product_of_approximations_valuation_height_bounds_5_3 hp s (fun x τ => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ) β
      fun x hx => (hβ x hx).2.1).pow hp k
    have h_sum_elim_eq : (fun τ => (∏ x ∈ s, (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ) ^ k) = fun _ => c :=
      funext hc
    rw [h_sum_elim_eq] at H
    exact H
  have h2 : has_sum_qparam_condition p B (fun _ => c) (PowerSeries.X ^ B * PowerSeries.C c) := by
    have H := (constant_power_series_approximation p c).qexpansion_shift_valuation_height_bounds_5 B
    rwa [zero_add] at H
  have heq := h1.unique_2 hp h2
  rw [hFG] at heq
  have h_deg := congrArg (PowerSeries.coeff R) heq
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C] at h_deg
  simp only [le_refl, ite_true, Nat.sub_self] at h_deg
  have power_series_homogenized_eval : c = PowerSeries.coeff 0 G := by
    split_ifs at h_deg
    · exact h_deg.symm
    · exact absurd h_deg g_zero_ne_zero
    · exact absurd h_deg g_zero_ne_zero
  refine ⟨s, k, k * ∑ x ∈ s, m x, c, (∏ x ∈ s, y x) ^ k, map_4, hk, hs, ?_, ?_, ?_, hc⟩
  · rw [power_series_homogenized_eval]
    exact g_zero_ne_zero
  · exact pow_mem (prod_mem fun x hx => (hβ x hx).2.2.1) k
  · rw [power_series_homogenized_eval, h_min_spec, ← mul_pow, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun x hx => (hβ x hx).2.2.2.2, Finset.prod_pow_eq_pow_sum, ← pow_mul,
      mul_comm]

end valuation_height_bounds_3.iterate_bound_arithmetic
