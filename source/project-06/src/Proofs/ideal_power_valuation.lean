import Proofs.witt_vector_ideal_sieve

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open NumberField Module

namespace ideal_power_valuation_bounds

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_val_of_ideal_power (w : FinitePlace F) (x : 𝓞 F) (k : ℕ) (h₁ : x ∈ w.maximalIdeal.asIdeal ^ k)
    (h₂ : x ∉ w.maximalIdeal.asIdeal ^ (k + 1)) :
    w (x : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k)⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h₂ (Ideal.zero_mem _)
  have hm : multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) = k := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [emultiplicity_eq_coe, Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]
    exact ⟨h₁, h₂⟩
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  rw [hm] at h
  exact eq_inv_of_mul_eq_one_left h

theorem ideal_power_membership_modulo {R : Type} [CommRing R] (P : Ideal R) (k : ℕ) {a b : R} (ha : a ∈ P ^ k)
    (ha' : a ∉ P ^ (k + 1)) (hab : b - a ∈ P ^ (k + 1)) : b ∈ P ^ k ∧ b ∉ P ^ (k + 1) := by
  constructor
  · have h := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ k) hab) ha
    rwa [sub_add_cancel] at h
  · intro hb
    apply ha'
    have h := Ideal.sub_mem _ hb hab
    rwa [sub_sub_cancel] at h

theorem exists_element_exact_ideal_power_ideal_power_valuation_bounds_2 (w : FinitePlace F) (k : ℕ) :
    ∃ a : 𝓞 F, a ∈ w.maximalIdeal.asIdeal ^ k ∧ a ∉ w.maximalIdeal.asIdeal ^ (k + 1) := by
  have hlt : w.maximalIdeal.asIdeal ^ (k + 1) < w.maximalIdeal.asIdeal ^ k :=
    Ideal.pow_right_strictAnti _ w.maximalIdeal.ne_bot w.maximalIdeal.isPrime.ne_top (Nat.lt_succ_self k)
  obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt hlt
  exact ⟨a, ha, ha'⟩

theorem abs_norm_ge_two_ramification_finiteness (w : FinitePlace F) : 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem log_discriminant_nonneg_height_bound_growth_estimates : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h


theorem log_abs_norm_pos (w : FinitePlace F) : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  apply Real.log_pos
  have h := abs_norm_ge_two_ramification_finiteness w
  exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)

theorem ceil_mul_inequalities {x L : ℝ} {A : ℕ} (hA : 0 < A) (hx : 0 < x) (hL : 0 < L) :
    x ≤ A * (⌈x / (A * L)⌉₊ * L) ∧ (L ≤ x → (⌈x / (A * L)⌉₊ + 1) * L ≤ 3 * x) ∧
      (2 ≤ ⌈x / (A * L)⌉₊ → ⌈x / (A * L)⌉₊ * L ≤ 2 * x / A) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have a_jl_decomposition : 0 < (A : ℝ) * L := by positivity
  have hle := Nat.le_ceil (x / (A * L))
  have hlt := Nat.ceil_lt_add_one (div_nonneg hx.le a_jl_decomposition.le)
  set k : ℕ := ⌈x / (A * L)⌉₊
  have hq : x / (A * L) * L = x / A := by field_simp
  refine ⟨?_, fun l_x_prime_eq => ?_, fun hk => ?_⟩
  · rw [div_le_iff₀ a_jl_decomposition] at hle
    nlinarith
  · have h1 : (k : ℝ) * L < x / A * 1 + L := by nlinarith
    have h2 : x / A ≤ x := div_le_self hx.le hA'
    nlinarith
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) ≤ 2 * (x / (A * L)) := by linarith
    have h2 : (k : ℝ) * L ≤ 2 * (x / (A * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
    rw [mul_assoc, hq] at h2
    rwa [mul_div_assoc]

end ideal_power_valuation_bounds

open ideal_power_valuation_bounds in
theorem implies_bounded_element_from_hypotheses_holds : ideal_power_valuation_bounds := by
  intro h_intro_45 _ d
  obtain ⟨C, hC⟩ := h_intro_45 d
  refine ⟨3 + |C|, ?_⟩
  intro F _ _ n A hd hA hfin hn
  have hD := log_discriminant_nonneg_height_bound_growth_estimates (F := F)
  have quadratic_form_real_part_nonnegativity : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge) (fun h => (log_abs_norm_pos w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have sum_abs_nonneg : 0 ≤ ∑ᶠ w, n w := finsum_nonneg quadratic_form_real_part_nonnegativity
  have hC' : C * (1 + Real.log |(discr F : ℝ)|) ≤ |C| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have habs := abs_nonneg C
  by_cases h_one_le_t_pow : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : diophantine_approximation_height_bounds.ht ((1 : 𝓞 F) : F) = 0 := by simp [diophantine_approximation_height_bounds.ht]
      rw [h1]
      positivity
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [h_one_le_t_pow] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => exists_element_exact_ideal_power_ideal_power_valuation_bounds_2 w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h))) (fun w => a w)
  set m : ℕ := ∏ w ∈ T, Ideal.absNorm w.maximalIdeal.asIdeal ^ (k w + 1) with h_m_def
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (by have := abs_norm_ge_two_ramification_finiteness w; omega)
  obtain ⟨z, hz, h_house_bound_4⟩ := (hC F hd).1 y m hm
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧ z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := ideal_power_membership_modulo _ _ (ha w) (ha' w) (hy w hw)
    apply ideal_power_membership_modulo _ _ hy'.1 hy'.2
    obtain ⟨c, hc⟩ := hz
    have h_beta_nat_multiple : ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : 𝓞 F) ^ (k w + 1) ∈ w.maximalIdeal.asIdeal ^ (k w + 1) :=
      Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    have hdvd : ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : 𝓞 F) ^ (k w + 1) ∣ (m : 𝓞 F) := by
      rw [h_m_def, Nat.cast_prod]
      simp only [Nat.cast_pow]
      exact Finset.dvd_prod_of_mem (fun v => ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 F) ^ (k v + 1)) hw
    obtain ⟨e, he⟩ := hdvd
    have hzy : z - y = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : 𝓞 F) ^ (k w + 1) * (-(e * c)) := by
      rw [← neg_sub, hc, he]
      ring
    rw [hzy]
    exact Ideal.mul_mem_right _ _ h_beta_nat_multiple
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_one_le_t_pow
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    exact (hzw w₀ hw₀).2 (Ideal.zero_mem _)
  have complex_sign_to_zmod2 : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => finite_place_val_of_ideal_power w z _ (hzw w hw).1 (hzw w hw).2
  have nonvanishing_log_representation : ∀ w ∈ T, -Real.log (w (z : F)) = k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [complex_sign_to_zmod2 w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (quadratic_form_real_part_nonnegativity w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have h_det_norm_lower_bound : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => ceil_mul_inequalities hA (hpos w hw) (log_abs_norm_pos w)
  have from_membership : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := log_abs_norm_pos w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, norm_nonneg_z, ?_, ?_, ?_, ?_⟩
  · have h_log_decomposition : Real.log m ≤ 3 * ∑ᶠ w, n w := by
      rw [h_m_def, Nat.cast_prod, Real.log_prod (fun w _ => by
        have := abs_norm_ge_two_ramification_finiteness w
        positivity), hsum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (h_det_norm_lower_bound w hw)
    nlinarith
  · intro w hw
    obtain ⟨h_w_mem_t, transfer_prop_a⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [complex_sign_to_zmod2 w h_w_mem_t]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := abs_norm_ge_two_ramification_finiteness w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [nonvanishing_log_representation w h_w_mem_t]
      exact (hb w h_w_mem_t).1
  · intro w hw
    by_cases h_w_mem_t : w ∈ T
    · right
      have transfer_prop_a : k w = 1 := by
        have := from_membership w h_w_mem_t
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨h_w_mem_t, by omega⟩)
      refine ⟨by rw [complex_sign_to_zmod2 w h_w_mem_t, transfer_prop_a, pow_one], ?_⟩
      have := (hb w h_w_mem_t).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from transfer_prop_a] at this
      simpa using this
    · left
      by_contra h
      exact h_w_mem_t (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨h_w_mem_t, transfer_prop_a⟩ := Finset.mem_filter.mp hw
          rw [nonvanishing_log_representation w h_w_mem_t]
          exact (hb w h_w_mem_t).2.2 transfer_prop_a
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [quadratic_form_real_part_nonnegativity w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end bounded_height_framework.independent_pair_structure
