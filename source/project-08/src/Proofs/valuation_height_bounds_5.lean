module

public import Proofs.theta_series_modular_forms
public import Proofs.height_valuation_decomp
public import Proofs.finite_place_valuation_2
public import Proofs.valuation_log_order
public import Proofs.height_one_spectrum_finiteness

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

namespace valuation_height_bounds_6

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem valuation_of_natural_le_one_valuation_height_bounds_5 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : ((n : 𝓞 F) : F) = (n : F) := by simp
  rw [← this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem sum_log_absNorm_bound {p : ℕ} (hp : 1 ≤ p) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    (∀ w, w ∈ S ↔ w.valuation F (p : F) < 1) ∧
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ F * log p := by
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by simpa using hp0
  have hfin := Ideal.finite_factors hI
  have hcast : ((p : 𝓞 F) : F) = (p : F) := by simp
  refine ⟨hfin.toFinset, fun w => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, ← hcast, HeightOneSpectrum.valuation_lt_one_iff_dvd]
    rfl
  · have hdvd : ∏ w ∈ hfin.toFinset, w.asIdeal ∣ Ideal.span {(p : 𝓞 F)} :=
      Finset.prod_dvd_of_coprime
        (fun a _ b _ hab => Ideal.isCoprime_iff_sup_eq.2 (a.isMaximal.coprime_of_ne b.isMaximal
          fun e => hab (HeightOneSpectrum.ext e)))
        fun w hw => hfin.mem_toFinset.1 hw
    have hN := map_dvd Ideal.absNorm hdvd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hN
    have hle := Nat.le_of_dvd (by positivity) hN
    have hpos : ∀ w ∈ hfin.toFinset, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ≠ 0 := fun w _ => by
      have := HeightOneSpectrum.one_lt_absNorm w
      positivity
    rw [← Real.log_prod hpos, ← Real.log_pow]
    refine Real.log_le_log (Finset.prod_pos fun w hw => lt_of_le_of_ne (by positivity) (hpos w hw).symm) ?_
    exact_mod_cast hle

theorem valuation_bound_with_divisibility {x : F} (hx : x ≠ 0) {p : ℕ} (hp : 1 ≤ p) (w : HeightOneSpectrum (𝓞 F))
    (hw : 1 < w.valuation F x) (hdvd : (p : ℤ) ∣ local_deficiency w x) :
    bounded_height_framework.height_valuation_decomposition.local_height_weight w ≤
      1 / p * (max 0 (-(bounded_height_framework.height_valuation_decomposition.local_deficiency w x : ℝ)) * bounded_height_framework.height_valuation_decomposition.local_height_weight w) := by
  have add_order_eq_n : local_deficiency w x < 0 := by
    have h1 := ((bounded_height_framework.height_valuation_decomposition.valuation_le_iff_val_ge_zero_height_valuation_decomposition_3 F w x hx).1).not
    push Not at h1
    exact h1.1 hw
  have hN : 0 ≤ bounded_height_framework.height_valuation_decomposition.local_height_weight w :=
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le)
  obtain ⟨k, hk⟩ := hdvd
  have hk' : k ≤ -1 := by
    by_contra hc
    push Not at hc
    have : (0 : ℤ) ≤ (p : ℤ) * k := mul_nonneg (by positivity) (by omega)
    omega
  have h_base_change_2 : (bounded_height_framework.height_valuation_decomposition.local_deficiency w x : ℝ) = (p : ℝ) * k := by
    change ((local_deficiency w x : ℤ) : ℝ) = _
    rw [hk]
    push_cast
    ring
  have h_has_fderiv_2 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h_k_le_d : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
  rw [h_base_change_2]
  have hmax : max 0 (-((p : ℝ) * k)) = (p : ℝ) * (-k) := by
    rw [max_eq_right (by nlinarith)]
    ring
  rw [hmax, ← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]
  nlinarith

theorem height_bound_with_prime_power (x : F) {p : ℕ} (hp : 1 ≤ p)
    (h : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F x → w.valuation F (p : F) = 1 →
      (p : ℤ) ∣ local_deficiency w x) :
    j_point_height x ≤ 1 / p * ht x + log p := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_log_le_pj : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp)
  have h_approx_bound_10 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) hd.le
  by_cases hx : x = 0
  · subst hx
    have : j_point_height (0 : F) = 0 := by simp [j_point_height]
    rw [this]
    positivity
  obtain ⟨S, hS, hprime⟩ := sum_log_absNorm_bound (F := F) hp
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun w =>
    max 0 (-(bounded_height_framework.height_valuation_decomposition.local_deficiency w x : ℝ)) * bounded_height_framework.height_valuation_decomposition.local_height_weight w with hg
  have hQ : {w : HeightOneSpectrum (𝓞 F) | 1 < w.valuation F x}.Finite := by
    refine (bounded_height_framework.height_valuation_decomposition.height_one_spectrum_main_finiteness F x hx).subset fun w hw => ?_
    intro h0
    have := ((bounded_height_framework.height_valuation_decomposition.valuation_le_iff_val_ge_zero_height_valuation_decomposition_3 F w x hx).2.1).2 h0
    simp only [Set.mem_ofPred_eq] at hw
    rw [this] at hw
    exact lt_irrefl _ hw
  have hsupp : Function.support g ⊆ hQ.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [Function.mem_support] at hw
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ bounded_height_framework.height_valuation_decomposition.local_deficiency w x := ((bounded_height_framework.height_valuation_decomposition.valuation_le_iff_val_ge_zero_height_valuation_decomposition_3 F w x hx).1).1 hc
    apply hw
    simp only [hg]
    rw [max_eq_left (by have : (0 : ℝ) ≤ bounded_height_framework.height_valuation_decomposition.local_deficiency w x := by exact_mod_cast h0
                        linarith), zero_mul]
  have h_height_sum : ∑ w ∈ hQ.toFinset, g w ≤ Height.logHeight₁ x := by
    rw [← finsum_eq_sum_of_support_subset g hsupp]
    exact bounded_height_framework.height_valuation_decomposition.negative_part_log_height_bound_holds bounded_height_framework.height_valuation_decomposition.finite_place_log_formula_holds F x
  have existence_special_eigenvector : ∀ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) ≤
      (if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) + 1 / p * g w := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    have h_approx_bound_9 : 0 ≤ g w := mul_nonneg (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le))
    by_cases w_in_s : w ∈ S
    · simp only [w_in_s, ↓reduceIte]
      have : 0 ≤ 1 / (p : ℝ) * g w := mul_nonneg (by positivity) h_approx_bound_9
      linarith
    · simp only [w_in_s, ↓reduceIte, zero_add]
      have hp1 : w.valuation F (p : F) = 1 :=
        le_antisymm (valuation_of_natural_le_one_valuation_height_bounds_5 w p) (not_lt.1 fun hlt => w_in_s ((hS w).2 hlt))
      exact valuation_bound_with_divisibility hx hp w hw (h w hw hp1)
  have hnum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x),
      log (Ideal.absNorm v.asIdeal)) = ∑ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hQ
  have h_sum_log_bound_4 : ∑ w ∈ hQ.toFinset, (if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) ≤
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) := by
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ =>
      Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le)
  have h_sum_bound_8 : ∑ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) ≤
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + 1 / p * Height.logHeight₁ x := by
    calc _ ≤ ∑ w ∈ hQ.toFinset, ((if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) + 1 / p * g w) :=
          Finset.sum_le_sum existence_special_eigenvector
      _ = _ + 1 / p * ∑ w ∈ hQ.toFinset, g w := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add h_sum_log_bound_4 (mul_le_mul_of_nonneg_left h_height_sum (by positivity))
  unfold j_point_height
  rw [hnum, div_le_iff₀ hd]
  unfold ht
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  nlinarith

end valuation_height_bounds_6

end valuation_height_bounds_4
