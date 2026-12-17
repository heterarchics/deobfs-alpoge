import Proofs.roth_theorem_height

namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix NumberField

namespace padic_norm_log_bounds

theorem padic_norm_le_one_nonneg_val_padic_norm_log_bounds {q : ℕ} [Fact q.Prime] {t : ℚ} (h : 0 ≤ padicValRat q t) :
    padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [padicNorm.eq_zpow_of_nonzero ht]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le) (by linarith)

theorem empty_matrix_vector_product_zero {R ι : Type} [NonUnitalNonAssocSemiring R] (c : Fin 0 → R) (A : Matrix (Fin 0) ι R) :
    c ᵥ* A = 0 := by
  ext; simp [vecMul, dotProduct]

section
variable {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {n M : ℕ} {ι μ β : Type} [Fintype β] {ξ : ι → 𝒢.K}
  {f : μ → 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {y : μ → ℚ} {U : Matrix β μ ℚ}

theorem absolute_value_bound_with_padic (h : 𝒢.valuation_basis_data n M ξ f (Fin.elim0 : Fin 0 → _) u) (hy : ∀ l, 𝒢.z.val (f l) = y l)
    (hU : 𝒢.row_at_label u f = U.map Rat.cast) (w : AbsoluteValue F ℝ) (c : β → ℚ) :
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (((c ᵥ* U) l / y l : ℚ) : F) ≤ 1) →
      ∀ l, w (((Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ((∀ l, w (((c ᵥ* U) l / y l : ℚ) : F) ≤ 1) →
        ∀ l, w (((Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) ≤ 1) ∧
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (y l) = w q ^ e ∧ w ((((c ᵥ* U) l / y l : ℚ) : F) - ρ * e) ≤ 1) →
        ∀ l, w (q * (((Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))) ≤ 1 ∧ ∀ e : ℤ,
          w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (((Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l) - ρ * e)) < 1 := by
  have ha : ∀ l, ((Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u f) l / 𝒢.z.val (f l) = (((c ᵥ* U) l / y l : ℚ) : F) := by
    intro l
    rw [hU, hy, Rat.cast_div]
    exact congrArg (· / ((y l : ℚ) : F)) (RingHom.map_vecMul (Rat.castHom F) U c l).symm
  have hb : ∀ (C' : Fin 0 → F) l, (C' ᵥ* 𝒢.row_at_label (Fin.elim0 : Fin 0 → _) ξ + (Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u ξ) l /
      𝒢.z.val (ξ l) = ((Rat.cast ∘ c) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l) := by
    intro C' l; rw [empty_matrix_vector_product_zero, zero_add]
  have h' := h w c
  dsimp only at h'
  obtain ⟨h1, h2⟩ := h'
  refine ⟨fun d hd ha' l => ?_, fun q hq hnq hw hwq => ⟨fun ha' l => ?_, fun ρ hρ he l => ?_⟩⟩
  · obtain ⟨C', hC'⟩ := h1 d hd (fun l => (ha l).symm ▸ ha' l)
    simpa [hb] using hC' l
  · obtain ⟨C', hC'⟩ := (h2 q hq hnq hw hwq).1 (fun l => (ha l).symm ▸ ha' l)
    simpa [hb] using hC' l
  · obtain ⟨C', hC'⟩ := (h2 q hq hnq hw hwq).2 ρ hρ (fun l => by
      obtain ⟨e, he1, e2_intertwining⟩ := he l
      exact ⟨e, by rw [hy]; exact he1, by rw [ha]; exact e2_intertwining⟩)
    simpa [hb] using hC' l
end

theorem square_le_power_of_two_log (M : ℕ) : M ^ 2 ≤ 2 ^ (2 * Nat.log 2 M + 2) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
  calc M ^ 2 ≤ (2 ^ (Nat.log 2 M + 1)) ^ 2 := Nat.pow_le_pow_left this.le 2
    _ = 2 ^ (2 * Nat.log 2 M + 2) := by rw [← pow_mul]; ring_nf

theorem g_prime_lower_bound {M : ℕ} (hM : 2 ≤ M) : ((2 * Nat.log 2 M + 3 : ℕ) : ℝ) ≤ 8 * Real.log M := by
  have h2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have ht : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hl := Real.log_two_gt_d9
  have h5 : (2 * (Nat.log 2 M : ℝ) + 3) * Real.log 2 ≤ 5 * Real.log M := by nlinarith
  push_cast
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith

theorem log_factorial_le_square (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n ^ 2 := by
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = n * Real.log n := Real.log_pow n n
    _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
    _ = n ^ 2 := by ring

theorem weighted_power_bound_padic_norm_log_bounds {W : ℝ} {M m k : ℕ} (h_w_nonneg : 0 ≤ W) (hW : W * 2 ^ m ≤ 1) (hm : 0 < m) (hM : 1 ≤ M)
    (hk : M ^ 2 ≤ 2 ^ k) : W ^ k * M ^ (m + 1) ≤ 1 := by
  have h1 : (M : ℝ) ^ (m + 1) ≤ ((2 : ℝ) ^ k) ^ m :=
    calc (M : ℝ) ^ (m + 1) ≤ (M : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by exact_mod_cast hM) (by omega)
      _ = ((M : ℝ) ^ 2) ^ m := by rw [pow_mul]
      _ ≤ ((2 : ℝ) ^ k) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) m
  calc W ^ k * (M : ℝ) ^ (m + 1) ≤ W ^ k * ((2 : ℝ) ^ k) ^ m := mul_le_mul_of_nonneg_left h1 (pow_nonneg h_w_nonneg k)
    _ = (W * 2 ^ m) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
    _ ≤ 1 := pow_le_one₀ (by positivity) hW


theorem padic_norm_times_nat_le_one (q : ℕ) [Fact q.Prime] {j : ℕ} (hj : j ≠ 0) : 1 ≤ padicNorm q j * j := by
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), padicValRat.of_nat, _root_.zpow_neg, zpow_natCast]
  have hle : (q : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  rw [le_inv_mul_iff₀ (by have := (Fact.out : q.Prime).pos; positivity), mul_one]
  exact hle

end padic_norm_log_bounds

open padic_norm_log_bounds in
theorem module_bundle_instantiation : padic_norm_log_bounds := by
  intro hP hL hB F _ _ 𝒢 ι μ β _ _ n M s Λ ξ f u y U C hM h_inj_result hy hrows hball
  classical
  obtain ⟨h_perturbation, perturbation_weight, ext_implies_cohomological_dimension_growth_bound, -⟩ := hP F
  have hy' : ∀ l, 𝒢.z.val (f l) = y l := fun l => (hy l).2
  have hB' := (hB μ y fun l => (hy l).1).2
  have hM1 : 1 ≤ M := by omega
  have square_le_pow_log : M ^ 2 ≤ 2 ^ (2 * Nat.log 2 M + 3 - 1) := square_le_power_of_two_log M
  have truncated_lemma := g_prime_lower_bound hM
  have from_membership : 1 ≤ 2 * Nat.log 2 M + 3 := by omega
  generalize 2 * Nat.log 2 M + 3 = k at square_le_pow_log truncated_lemma from_membership ⊢
  refine ⟨n.factorial ^ k, by positivity, ?_, ?_, ?_⟩
  ·
    have h_log_nonneg_4 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
    have hf := log_factorial_le_square n
    have rational_in_zmultiples_implies_zero : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast n.factorial_pos)
    have hd : 0 ≤ 4 * (n : ℝ) ^ 2 * (Module.finrank ℚ F) * Real.log M := by positivity
    push_cast
    rw [Real.log_pow]
    calc (k : ℝ) * Real.log n.factorial ≤ (8 * Real.log M) * n ^ 2 := mul_le_mul truncated_lemma hf rational_in_zmultiples_implies_zero (by positivity)
      _ ≤ 4 * n ^ 2 * (Module.finrank ℚ F + 2) * Real.log M := by nlinarith
  ·
    intro w a l
    obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := exists_rat_btwn (Real.exp_lt_exp.2 (by linarith : -Λ - 1 < -Λ))
    have hr0 : (0 : ℝ) < r := (Real.exp_pos _).trans hr1
    have hwr : ∀ t : ℚ, w (t : F) = |(t : ℝ)| := fun t => by
      rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs]
    obtain ⟨h1, -⟩ := absolute_value_bound_with_padic h_inj_result hy' hrows w.1 (r • C a)
    have key := h1 0 (fun j hj => by
        change 1 ≤ w (j : F) * (j : ℝ) ^ 0
        rw [InfinitePlace.map_natCast, pow_zero, mul_one]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) (fun l' => by
        change w _ ≤ 1
        have hb : |((((C * U) a l' / y l') : ℚ) : ℝ)| ≤ Real.exp Λ := hball none a l'
        rw [hwr, smul_vecMul, ← mul_apply_eq_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, Rat.cast_mul,
          abs_mul, abs_of_pos hr0]
        calc (r : ℝ) * |((((C * U) a l' / y l') : ℚ) : ℝ)| ≤ Real.exp (-Λ) * Real.exp Λ :=
              mul_le_mul norm_inv_two_real_le_one.le hb (abs_nonneg _) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp) l
    have e1 : ((Rat.cast ∘ (r • C a)) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l) =
        (r : F) * (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) := by
      have : (Rat.cast ∘ (r • C a) : β → F) = (r : F) • (Rat.cast ∘ C a) := by funext b; simp
      rw [this, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    change w _ ≤ _ at key
    rw [e1, map_mul, hwr, abs_of_pos hr0, pow_one] at key
    change w (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) ≤ _
    have hE : 1 ≤ (r : ℝ) * Real.exp (Λ + 1) := by
      calc (1 : ℝ) = Real.exp (-Λ - 1) * Real.exp (Λ + 1) := by rw [← Real.exp_add]; simp
        _ ≤ r * Real.exp (Λ + 1) := mul_le_mul_of_nonneg_right hr1.le (Real.exp_pos _).le
    rw [show Λ + Real.log M + 1 = (Λ + 1) + Real.log M by ring, Real.exp_add,
      Real.exp_log (by exact_mod_cast (by omega : 0 < M))]
    have h0 := apply_nonneg w (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))
    nlinarith [Real.exp_pos (Λ + 1)]
  ·
    intro w
    obtain ⟨hm, hw, -⟩ := ext_implies_cohomological_dimension_growth_bound w
    generalize h_perturbation w = Q at hw
    generalize perturbation_weight w = m at hm hw
    have : Fact (Q : ℕ).Prime := ⟨Q.2⟩
    have norm_inv_two_rat_le_one : (2 : ℝ) ≤ (Q : ℕ) := by exact_mod_cast Q.2.two_le
    have logHeight_nat_bound : ∀ j : ℕ, w (j : F) = ((padicNorm Q j : ℚ) : ℝ) ^ m := fun j => by
      have := hw j; rwa [Rat.cast_natCast] at this
    have hwq : w ((Q : ℕ) : F) = (((Q : ℕ) : ℝ)⁻¹) ^ m := by
      rw [logHeight_nat_bound, padicNorm.padicNorm_p_of_prime]; push_cast; rfl
    have q_val_lt_one : w ((Q : ℕ) : F) < 1 := by
      rw [hwq]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (by omega)
    have hW : w ((Q : ℕ) : F) * 2 ^ m ≤ 1 := by
      rw [hwq, ← mul_pow]
      exact pow_le_one₀ (by positivity) (by rw [inv_mul_le_iff₀ (by positivity)]; linarith)
    have padic_val_bound : ∀ t : ℚ, 0 ≤ padicValRat Q t → w (t : F) ≤ 1 := fun t ht => by
      rw [hw]; exact pow_le_one₀ (Rat.cast_nonneg.2 (padicNorm.nonneg _)) (by exact_mod_cast padic_norm_le_one_nonneg_val_padic_norm_log_bounds ht)
    have h_factorial_bound_2 : (Q : ℕ) ≤ n → w ((n.factorial ^ k : ℕ) : F) ≤ w ((Q : ℕ) : F) ^ k := by
      intro h_intro_59
      obtain ⟨t, ht⟩ := (Nat.Prime.dvd_factorial Q.2).2 h_intro_59
      rw [ht, mul_pow, Nat.cast_mul, map_mul, Nat.cast_pow, Nat.cast_pow, map_pow, map_pow]
      refine mul_le_of_le_one_right (pow_nonneg (apply_nonneg _ _) _) (pow_le_one₀ (apply_nonneg _ _) ?_)
      rw [logHeight_nat_bound]; exact pow_le_one₀ (Rat.cast_nonneg.2 (padicNorm.nonneg _)) (by exact_mod_cast padicNorm.of_nat t)
    have h_nonarchimedean_2 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    refine ⟨fun hN a l => ?_, fun hN p hp hwp => ?_⟩
    ·
      have h_intro_59 : (Q : ℕ) ≤ n := by
        by_contra hc
        apply hN
        have h1 : padicNorm Q (n.factorial : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff _).2 fun hd => hc ((Nat.Prime.dvd_factorial Q.2).1 hd)
        rw [Nat.cast_pow, map_pow, logHeight_nat_bound, h1]; simp
      have h_padic_norm_bound : ∀ l', padicNorm Q ((C * U) a l' / y l') ≤ (Q : ℕ) := fun l' => by
        have := ((hB' (some Q) (Real.exp Λ) ((C * U) a)).1 (hball (some Q) a) l').2
        change (((padicNorm Q ((C * U) a l' / y l') : ℚ)) : ℝ) ≤ ((Q : ℕ) : ℝ) at this
        exact_mod_cast this
      obtain ⟨h1, -⟩ := absolute_value_bound_with_padic h_inj_result hy' hrows w.1 (((Q : ℕ) : ℚ) • C a)
      have key := h1 m (fun j hj => by
          change 1 ≤ w (j : F) * (j : ℝ) ^ m
          rw [logHeight_nat_bound, ← mul_pow]
          exact one_le_pow₀ (by exact_mod_cast padic_norm_times_nat_le_one Q hj)) (fun l' => by
          change w _ ≤ 1
          rw [hw]
          refine pow_le_one₀ (Rat.cast_nonneg.2 (padicNorm.nonneg _)) ?_
          rw [smul_vecMul, ← mul_apply_eq_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, padicNorm.mul,
            padicNorm.padicNorm_p_of_prime]
          have := h_padic_norm_bound l'
          have h_log_height_nonneg_2 : (0 : ℚ) < (Q : ℕ) := by exact_mod_cast Q.2.pos
          exact_mod_cast (inv_mul_le_iff₀ h_log_height_nonneg_2).2 (by linarith)) l
      have e1 : ((Rat.cast ∘ (((Q : ℕ) : ℚ) • C a)) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l) =
          ((Q : ℕ) : F) * (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) := by
        have : (Rat.cast ∘ (((Q : ℕ) : ℚ) • C a) : β → F) = ((Q : ℕ) : F) • (Rat.cast ∘ C a) := by funext b; simp
        rw [this, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      change w _ ≤ _ at key
      rw [e1, map_mul] at key
      change w ((n.factorial ^ k : ℕ) * (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))) ≤ 1
      have hB0 := apply_nonneg w (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))
      have hk : k = (k - 1) + 1 := by omega
      calc w ((n.factorial ^ k : ℕ) * (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)))
          ≤ w ((Q : ℕ) : F) ^ k * w (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) := by
            rw [map_mul]; exact mul_le_mul_of_nonneg_right (h_factorial_bound_2 h_intro_59) hB0
        _ = w ((Q : ℕ) : F) ^ (k - 1) *
            (w ((Q : ℕ) : F) * w (((Rat.cast ∘ C a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))) := by
            conv_lhs => rw [hk]
            ring
        _ ≤ w ((Q : ℕ) : F) ^ (k - 1) * M ^ (m + 1) :=
            mul_le_mul_of_nonneg_left key (pow_nonneg (apply_nonneg _ _) _)
        _ ≤ 1 := weighted_power_bound_padic_norm_log_bounds (apply_nonneg _ _) hW hm hM1 square_le_pow_log
    ·
      have hpQ : p = (Q : ℕ) := by
        by_contra kernel_nonzero
        have := Fact.mk hp
        have h1 : padicNorm Q p = 1 := padicNorm.padicNorm_of_prime_of_ne (fun h => kernel_nonzero h.symm)
        rw [logHeight_nat_bound, h1] at hwp
        simp at hwp
      subst hpQ
      have n_lt_q : n < (Q : ℕ) := by
        by_contra hc
        have h1 := h_factorial_bound_2 (not_lt.mp hc)
        rw [hN] at h1
        exact absurd h1 (not_le.mpr (pow_lt_one₀ (apply_nonneg _ _) q_val_lt_one (by omega)))
      cases s with
      | zero => exact ⟨1, none, by simp, fun a => a.elim0⟩
      | succ s =>
        obtain ⟨C', a₀, det_bound_divisibility, h_det_bound_2, hint⟩ :=
          hL μ s Q y (C * U) 1 Q.2 (fun a => by rw [Matrix.one_mul]; exact hball (some Q) a)
        rw [Matrix.det_one] at det_bound_divisibility
        have hcU : ∀ a, (C' * C) a ᵥ* U = (C' * (C * U)) a := fun a => by
          rw [← mul_apply_eq_vecMul, Matrix.mul_assoc]
        have height_bound_bilinear : ∀ a, ((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.row_at_label u ξ) l) : ι → F) =
            (Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.row_at_label u ξ := by
          intro a; ext l
          simp only [vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Matrix.mul_apply, Rat.cast_sum,
            Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have main : ∀ a l, (some a ≠ some a₀ → w (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)) ≤ 1) ∧
            w ((Q : ℕ) * (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))) ≤ 1 ∧
            (w (𝒢.z.val (ξ l)) = 1 →
              w ((Q : ℕ) * (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))) < 1) := by
          intro a l
          obtain ⟨h_abs_bound_2, h2b⟩ := (absolute_value_bound_with_padic h_inj_result hy' hrows w.1 ((C' * C) a)).2 Q Q.2 n_lt_q h_nonarchimedean_2 q_val_lt_one
          by_cases ha : a = a₀
          · subst ha
            obtain ⟨ρ, hρ, rho_witness⟩ := h_det_bound_2
            have h3 := h2b ρ (by
                change w _ ≤ 1
                rw [show ((Q : ℕ) : F) * (ρ : F) = ((((Q : ℕ) : ℚ) * ρ : ℚ) : F) by push_cast; ring]
                exact padic_val_bound _ hρ) (fun l' => ⟨padicValRat Q (y l'), by
                  change w _ = w _ ^ _
                  rw [hw, hwq, padicNorm.eq_zpow_of_nonzero (hy l').1]
                  push_cast
                  rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, _root_.inv_zpow']
                  congr 1; ring, by
                  change w _ ≤ 1
                  rw [hcU, show (((((C' * (C * U)) a l' / y l') : ℚ)) : F) - (ρ : F) * ((padicValRat Q (y l') : ℤ) : F) =
                    ((((C' * (C * U)) a l' / y l') - ρ * (padicValRat Q (y l') : ℚ) : ℚ) : F) by push_cast; ring]
                  exact padic_val_bound _ (rho_witness l')⟩) l
            refine ⟨fun h => absurd rfl h, h3.1, fun h1 => ?_⟩
            have h4 := h3.2 0 (by rw [zpow_zero]; exact h1)
            rw [Int.cast_zero, mul_zero, sub_zero] at h4
            exact h4
          · have hb1 := h_abs_bound_2 (fun l' => by rw [hcU]; exact padic_val_bound _ (hint a ha l')) l
            have hb2 : w ((Q : ℕ) * (((Rat.cast ∘ (C' * C) a) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l))) < 1 := by
              rw [map_mul]
              calc _ ≤ w ((Q : ℕ) : F) * 1 := mul_le_mul_of_nonneg_left hb1 (apply_nonneg _ _)
                _ < 1 := by rw [mul_one]; exact q_val_lt_one
            exact ⟨fun _ => hb1, hb2.le, fun _ => hb2⟩
        refine ⟨C'.map (Rat.cast : ℚ → F), some a₀, ?_, fun a l => ?_⟩
        · rw [show C'.map (Rat.cast : ℚ → F) = (Rat.castHom F).mapMatrix C' from rfl, ← RingHom.map_det, det_bound_divisibility,
            map_one, map_one]
        · change (some a ≠ some a₀ →
              w (((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.row_at_label u ξ) l) : ι → F) l / 𝒢.z.val (ξ l)) ≤ 1) ∧
            w ((Q : ℕ) * (((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.row_at_label u ξ) l) : ι → F) l / 𝒢.z.val (ξ l))) ≤ 1 ∧
            (w (𝒢.z.val (ξ l)) = 1 →
              w ((Q : ℕ) * (((Rat.cast ∘ C' a) ᵥ* (Matrix.of fun j l => ((Rat.cast ∘ C j) ᵥ* 𝒢.row_at_label u ξ) l) : ι → F) l / 𝒢.z.val (ξ l))) < 1)
          rw [height_bound_bilinear a]
          exact main a l

end bounded_height_framework.V.height_bound_roth_theorem
