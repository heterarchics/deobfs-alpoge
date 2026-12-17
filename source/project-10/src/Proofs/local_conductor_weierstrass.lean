module

public import Proofs.conductor_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private theorem valuation_eq_padic_val_int {p : ℕ} [Fact p.Prime] (n : ℤ) :
    (n : ℤ_[p]).valuation = padicValInt p n := by
  have h := PadicInt.valuation_coe (n : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

private theorem reduction_bound_for_weierstrass_curve (hT : Tate_algorithm_minimality) (hA : valuation_bound_for_non_special_kappa_valuation_height_bounds_5_2)
    (hL : invariant_under_variable_change_valuation_height_bounds_5_3) (hAI : bounded_by_kappa) (hN : bounded_by_special_index)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : minimal_discriminant W) (p : ℕ) [Fact p.Prime] :
    1 ≤ conductor_exponent_at_p (W.baseChange ℤ_[p]) ∧
      conductor_exponent_at_p (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ) := by
  obtain ⟨C, κ, hu, hκ⟩ := hT W p hΔ hW
  have delta_ne_zero_4 : (C • W.baseChange ℤ_[p]).Δ = (W.Δ : ℤ_[p]) := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have kernel_nonzero : (W.Δ : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [← hL p (W.baseChange ℤ_[p]) C]
  by_cases hI : ∃ n, κ = .kodaira_type_n n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h1, h2⟩ := hN p _ n hκ
    have hn : n ≤ padicValInt p W.Δ := by
      rw [← valuation_eq_padic_val_int, ← PadicInt.mem_span_pow_iff_le_valuation _ kernel_nonzero,
        Ideal.mem_span_singleton, ← delta_ne_zero_4]
      exact hκ.1
    exact ⟨h1, h2.trans (max_le (le_max_of_le_right hn) (le_max_left _ _))⟩
  · push Not at hI
    have hne' : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := delta_ne_zero_4 ▸ kernel_nonzero
    obtain ⟨h1, h2⟩ := hAI p _ κ hne' hκ hI
    have h3 := (hA p _ κ hne' hκ hI).2.1
    rw [delta_ne_zero_4, valuation_eq_padic_val_int] at h3
    exact ⟨h1, h2.trans ((min_le_right _ _).trans (le_max_of_le_right (by omega)))⟩

private noncomputable def local_conductor_exponent_valuation_height_bounds_5 (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    conductor_exponent_at_p (W.baseChange ℤ_[n])
  else 1

private theorem local_conductor_eq_base_change (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    local_conductor_exponent_valuation_height_bounds_5 W p = conductor_exponent_at_p (W.baseChange ℤ_[p]) := by
  simp [local_conductor_exponent_valuation_height_bounds_5, hp.out]

theorem main_p_adic_theorem_result : main_theorem_hypotheses_valuation_height_bounds_5_3 := by
  intro hT hA hL hAI hN W hΔ hW
  have hloc (p : ℕ) [Fact p.Prime] := reduction_bound_for_weierstrass_curve hT hA hL hAI hN hΔ hW p
  refine ⟨fun p _ ↦ hloc p, ?_⟩
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ local_conductor_exponent_valuation_height_bounds_5 W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h0 : padicValInt p W.Δ = 0 := padicValNat.eq_zero_of_not_dvd hdvd
    have h := hloc p
    rw [h0] at h
    exact hp (by dsimp only; rw [local_conductor_eq_base_change]; omega)
  have hfin : conductor_product W = ∏ᶠ p : {p : ℕ // p.Prime}, local_conductor_exponent_valuation_height_bounds_5 W p :=
    finprod_congr fun p ↦ by simp [local_conductor_exponent_valuation_height_bounds_5, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (local_conductor_exponent_valuation_height_bounds_5 W),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    Nat.card_divisors (Int.natAbs_ne_zero.mpr hΔ)]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [local_conductor_eq_base_change, Nat.factorization_def _ hpr]
  exact (hloc p).2.trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end valuation_height_bounds_4
