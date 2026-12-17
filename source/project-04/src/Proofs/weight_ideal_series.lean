import Mathlib
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds.Z

noncomputable section

variable {m : ℕ}

theorem finsupp_weight_as_sum_witt_vector_filtration_construction (w : Fin m → ℕ) (μ : Fin m →₀ ℕ) : Finsupp.weight w μ = ∑ j, μ j * w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

def tensor_rank (w : Fin m → ℕ) (n : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    rw [map_add, ha μ hμ, hb μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    intro s f hf μ hμ
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add] at hp'
    rw [hf p.2 (by omega), mul_zero]

theorem weight_ideal_mem_iff {w : Fin m → ℕ} {n : ℕ} {f : MvPowerSeries (Fin m) ℂ} :
    f ∈ tensor_rank w n ↔ ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0 := Iff.rfl

theorem weight_ideal_mul_le (w : Fin m → ℕ) (a b : ℕ) : tensor_rank w a * tensor_rank w b ≤ tensor_rank w (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg μ hμ
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
  rw [map_add] at hp'
  by_cases h1 : Finsupp.weight w p.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem maximal_ideal_le_weight_ideal_one (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) : nonconstant_ideal m ≤ tensor_rank w 1 := by
  intro f hf μ hμ
  have h0 : μ = 0 := by
    ext j
    by_contra hj
    rw [finsupp_weight_as_sum_witt_vector_filtration_construction] at hμ
    have h1 : μ j * w j ≤ ∑ i, μ i * w i :=
      Finset.single_le_sum (f := fun i => μ i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : 1 ≤ μ j * w j := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hj) (hw j)
    simp at hj
    omega
  rw [h0, coeff_zero_eq_constantCoeff_apply]
  exact hf

theorem maximal_ideal_pow_le_weight_ideal (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) (n : ℕ) : nonconstant_ideal m ^ n ≤ tensor_rank w n := by
  induction n with
  | zero =>
    intro f _ μ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (maximal_ideal_le_weight_ideal_one w hw)).trans (weight_ideal_mul_le w n 1)

open Classical in
def color_indicator (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) : MvPowerSeries (Fin m) ℂ :=
  fun ν => if (∀ i : Fin m, i < j → ν i = 0) then coeff (ν + Finsupp.single j 1) f else 0

theorem coeff_X_mul_partial_deriv (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) (μ : Fin m →₀ ℕ) :
    coeff μ (X j * color_indicator f j) =
      if 1 ≤ μ j ∧ ∀ i : Fin m, i < j → μ i = 0 then coeff μ f else 0 := by
  classical
  rw [show (X j : MvPowerSeries (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases h1 : 1 ≤ μ j
  · rw [if_pos (Finsupp.single_le_iff.mpr h1), one_mul]
    have hsub : ∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = μ i := by
      intro i hi
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hi).symm, Nat.sub_zero]
    have bound_add_diophantine_approximation_bounds_7 : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    show (if (∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) then
        coeff (μ - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = _
    rw [bound_add_diophantine_approximation_bounds_7]
    by_cases h2 : ∀ i : Fin m, i < j → μ i = 0
    · rw [if_pos (fun i hi => (hsub i hi).trans (h2 i hi)), if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.mp h)), if_neg (fun h => h1 h.1)]

theorem mv_poly_decompose_const_and_var0 (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0) :
    f = ∑ j, X j * color_indicator f j := by
  classical
  ext μ
  rw [map_sum]
  simp_rw [coeff_X_mul_partial_deriv]
  by_cases hμ : μ = 0
  · subst hμ
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  · have kernel_nonzero : (Finset.univ.filter fun j : Fin m => μ j ≠ 0).Nonempty := by
      by_contra h
      apply hμ
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set ring_int_embedding := (Finset.univ.filter fun j : Fin m => μ j ≠ 0).min' kernel_nonzero with hj0
    have h_mu_ne_zero : μ ring_int_embedding ≠ 0 := by
      have := Finset.min'_mem _ kernel_nonzero
      rw [← hj0] at this
      simpa using this
    have exists_orthogonal_nilpotent_element : ∀ i : Fin m, μ i ≠ 0 → ring_int_embedding ≤ i := fun i hi =>
      Finset.min'_le _ i (by simpa using hi)
    rw [Finset.sum_eq_single ring_int_embedding]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr h_mu_ne_zero, fun i hi => by
        by_contra h; exact absurd (exists_orthogonal_nilpotent_element i h) (not_le.mpr hi)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (exists_orthogonal_nilpotent_element j (by omega)) (not_le.mpr h)
      · exact h_mu_ne_zero (h2 ring_int_embedding h)
    · intro h
      exact absurd (Finset.mem_univ ring_int_embedding) h

theorem no_const_no_linear_implies_sq_maximal (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0)
    (h1 : ∀ k, coeff (Finsupp.single k 1) f = 0) : f ∈ nonconstant_ideal m ^ 2 := by
  rw [mv_poly_decompose_const_and_var0 f h0, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · show X j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  · show color_indicator f j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply]
    show (if (∀ i : Fin m, i < j → (0 : Fin m →₀ ℕ) i = 0) then
        coeff (0 + Finsupp.single j 1) f else 0) = 0
    rw [zero_add]
    simp [h1]

theorem approximation_by_filtered_submodules {P : Type} [CommRing P] [Algebra ℂ P] (Φ : P →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ (c : ℂ) (q : P), Φ (c • q) = c • Φ q) (E : ℕ → Submodule ℂ P)
    (fourier_parity : (1 : P) ∈ E 0) (h_monotone_3 : Monotone E)
    (mul_closed : ∀ (a b : ℕ) (x y : P), x ∈ E a → y ∈ E b → x * y ∈ E (a + b))
    {ι : Type} (s : Finset ι) (ℓ : ι → P) (kaehler_diff_eq_kappa : ∀ i ∈ s, ℓ i ∈ E 2)
    (h_p_adic_exp : ∀ i ∈ s, Φ (ℓ i) ∈ nonconstant_ideal m)
    (h_deformation : ∀ r ∈ nonconstant_ideal m, ∃ c : ι → ℂ, r - ∑ i ∈ s, c i • Φ (ℓ i) ∈ nonconstant_ideal m ^ 2) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ E (2 * n), f - Φ q ∈ nonconstant_ideal m ^ n := by
  have hD : ∀ (k : ℕ) (g : MvPowerSeries (Fin m) ℂ), g ∈ nonconstant_ideal m ^ k →
      ∃ q ∈ E (2 * k), Φ q ∈ nonconstant_ideal m ^ k ∧ g - Φ q ∈ nonconstant_ideal m ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g _
      refine ⟨constantCoeff g • (1 : P), Submodule.smul_mem _ _ fourier_parity, by simp, ?_⟩
      rw [hΦ, map_one, zero_add, pow_one]
      show _ ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, map_sub, smul_eq_C_mul, mul_one, constantCoeff_C, sub_self]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro g1 hg1 r hr
        obtain ⟨q_bracket_bound, h_bracket_bound, integral_valued, integral_valued_implies_bounded_denominator⟩ := ih g1 hg1
        obtain ⟨c, hc⟩ := h_deformation r hr
        set l' : P := ∑ i ∈ s, c i • ℓ i with hl'
        have h_mem_sum : l' ∈ E 2 := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (kaehler_diff_eq_kappa i hi)
        have h_linear_comb : Φ l' = ∑ i ∈ s, c i • Φ (ℓ i) := by
          rw [hl', map_sum]
          exact Finset.sum_congr rfl fun i _ => hΦ _ _
        have h_nonconstant_ideal : Φ l' ∈ nonconstant_ideal m := by
          rw [h_linear_comb]
          exact Ideal.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (h_p_adic_exp i hi)
        refine ⟨q_bracket_bound * l', ?_, ?_, ?_⟩
        · have := mul_closed _ _ _ _ h_bracket_bound h_mem_sum
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at this
        · rw [map_mul, pow_succ]
          exact Ideal.mul_mem_mul integral_valued h_nonconstant_ideal
        · rw [map_mul, show g1 * r - Φ q_bracket_bound * Φ l' = (g1 - Φ q_bracket_bound) * r + Φ q_bracket_bound * (r - Φ l') by ring]
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul integral_valued_implies_bounded_denominator hr
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul integral_valued (by rw [h_linear_comb]; exact hc)
      · rintro x y ⟨qx, h_witness, h_mem_pair, q_pair⟩ ⟨h_eq_3, h_mem_18, h_equiv_witness, hq_mem⟩
        refine ⟨qx + h_eq_3, Submodule.add_mem _ h_witness h_mem_18, by rw [map_add]; exact Ideal.add_mem _ h_mem_pair h_equiv_witness, ?_⟩
        rw [map_add, show x + y - (Φ qx + Φ h_eq_3) = (x - Φ qx) + (y - Φ h_eq_3) by ring]
        exact Ideal.add_mem _ q_pair hq_mem
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨q, h_q_exists_6, hq⟩ := ih f
    obtain ⟨q', q_prime_witness, _, hq'⟩ := hD n _ hq
    refine ⟨q + q', h_monotone_3 (by omega) (Submodule.add_mem _ h_q_exists_6 q_prime_witness), ?_⟩
    rw [map_add, show f - (Φ q + Φ q') = f - Φ q - Φ q' by ring]
    exact hq'

theorem binomial_power_inequality_weight_ideal_weierstrass_approximation (b : ℕ) : ∀ k : ℕ, (b + 1) ^ k ≤ b ^ k + k * (b + 1) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := binomial_power_inequality_weight_ideal_weierstrass_approximation b k
    have hb : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ b) k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      calc (b + 1) ^ (k + 1 + 1) = (b + 1) ^ (k + 1) * (b + 1) := pow_succ _ _
        _ ≤ (b ^ (k + 1) + (k + 1) * (b + 1) ^ k) * (b + 1) := Nat.mul_le_mul_right _ ih
        _ = b ^ (k + 1 + 1) + b ^ (k + 1) + (k + 1) * (b + 1) ^ (k + 1) := by ring
        _ ≤ b ^ (k + 1 + 1) + (k + 1 + 1) * (b + 1) ^ (k + 1) := by
          have h2 : b ^ (k + 1) ≤ (b + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
          nlinarith [h2]

theorem asymptotic_bound_to_exact (X A C m : ℕ) (hC : 1 ≤ C) (h : ∀ k, 1 ≤ k → X * k ^ m ≤ (A * k + C) ^ m) :
    X ≤ A ^ m := by
  have h2 : ∀ n, 1 ≤ n → X * n ^ m ≤ (A * n + 1) ^ m := by
    intro n hn
    have := h (C * n) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    rw [show A * (C * n) + C = C * (A * n + 1) by ring, mul_pow, mul_pow,
      show X * (C ^ m * n ^ m) = C ^ m * (X * n ^ m) by ring] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))
  rcases m with _ | m
  · simpa using h2 1 le_rfl
  by_contra hX
  push Not at hX
  set n := (m + 1) * (A + 1) ^ m + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have e1 := h2 n hn1
  have e2 := binomial_power_inequality_weight_ideal_weierstrass_approximation (A * n) (m + 1)
  simp only [Nat.add_sub_cancel] at e2
  have eval_rename_sum_inr_eq_aeval_map : (A * n + 1) ^ m ≤ ((A + 1) * n) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have bounded_rational_projection_with_lifting_main_implication_chains : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ X * n ^ (m + 1) := Nat.mul_le_mul_right _ hX
  have main_implication_chain_main_implication_chains_2 : n ^ (m + 1) ≤ (m + 1) * (A + 1) ^ m * n ^ m := by
    have : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by
      calc (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ (A * n + 1) ^ (m + 1) := bounded_rational_projection_with_lifting_main_implication_chains.trans e1
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * (A * n + 1) ^ m := e2
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ eval_rename_sum_inr_eq_aeval_map) _
        _ = A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by rw [mul_pow]
    rw [mul_pow] at this
    nlinarith
  have nonzero_weight_existence_main_implication_chains_2 : n ≤ (m + 1) * (A + 1) ^ m := by
    rw [pow_succ, mul_comm (n ^ m) n] at main_implication_chain_main_implication_chains_2
    exact Nat.le_of_mul_le_mul_right main_implication_chain_main_implication_chains_2 (Nat.pow_pos hn1)
  omega

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation
