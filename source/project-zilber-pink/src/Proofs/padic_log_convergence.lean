import Mathlib
import Proofs.semisimple_lie_structure

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Filter Topology

theorem padic_inverse_norm_bound (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    ‖((n : ℚ_[l]))⁻¹‖ ≤ n := by
  have hn' : (n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [norm_inv]
  rw [Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hn pow_padicValNat_dvd

theorem padic_matrix_power_norm_bound {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ∀ i j, ‖X i j‖ ≤ r) :
    ∀ n : ℕ, ∀ i j, ‖(X ^ (n + 1)) i j‖ ≤ r ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun k _ => ?_
    rw [norm_mul, pow_succ]
    exact mul_le_mul (ih i k) (hX k j) (norm_nonneg _) (pow_nonneg hr _)

theorem near_identity_has_log {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) : ∃ A, auxiliary_structure_hypotheses_transcendence_flatness_framework g A := by
  refine ⟨_, hg, Summable.hasSum ?_⟩
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_def_3
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [h_def_3]; apply inv_lt_one_of_one_lt₀; nlinarith
  have log_height_bound_2 : ∀ k : ℕ, ∀ i j, ‖(((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) i j‖ ≤
      ((k : ℝ) + 1) * r ^ (k + 1) := by
    intro k i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hc : ‖((-1) ^ k / (k + 1) : ℚ_[l])‖ ≤ (k : ℝ) + 1 := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := padic_inverse_norm_bound l (k + 1) (Nat.succ_pos k)
      push_cast at this
      exact this
    exact mul_le_mul hc (padic_matrix_power_norm_bound _ hr0 hg k i j) (norm_nonneg _) (by positivity)
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * r ^ (k + 1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k => ?_
    simp [Function.comp]
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun k => log_height_bound_2 k i j) hlim

theorem binomial_coefficient_padic_bound (l : ℕ) [Fact l.Prime] (k : ℕ) :
    ∀ i : ℕ, i < l ^ k → ‖((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l])) - 1‖ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
  have l_ne_one : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  have hN : ‖((l : ℚ_[l]) ^ k)‖ = ((l : ℝ) ^ k)⁻¹ := by
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < l ^ k := by omega
    have hb := ih hi'
    set b : ℚ_[l] := (-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) with b_def_3
    set ε : ℚ_[l] := ((l : ℚ_[l]) ^ k) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ with set_eps
    have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hrec : ((-1) ^ (i + 1) * ((l ^ k - 1).choose (i + 1) : ℚ_[l])) = b * (1 - ε) := by
      have hc := Nat.choose_succ_right_eq (l ^ k - 1) i
      have hsub : ((l ^ k - 1 - i : ℕ) : ℚ_[l]) = (l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l]) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast; ring
      have hc' : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) := by
        rw [← hsub]; exact_mod_cast hc
      have h_constant_bound : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹ := by
        rw [← hc', mul_assoc, mul_inv_cancel₀ hi1, mul_one]
      rw [h_constant_bound, b_def_3, set_eps]
      field_simp
      ring
    have h_epsilon_bound_4 : ‖ε‖ ≤ ((i : ℝ) + 1) * ((l : ℝ) ^ k)⁻¹ := by
      rw [set_eps, norm_mul, hN, mul_comm]
      have := padic_inverse_norm_bound l (i + 1) (Nat.succ_pos i)
      exact mul_le_mul_of_nonneg_right (this.trans_eq (by push_cast; ring)) (by positivity)
    have epsilon_minus_one_mem : ‖ε‖ ≤ 1 := by
      refine h_epsilon_bound_4.trans ?_
      have hlk : ((i : ℝ) + 1) ≤ (l : ℝ) ^ k := by exact_mod_cast hi.le
      have hpos : (0 : ℝ) < (l : ℝ) ^ k := by positivity
      rw [← div_eq_mul_inv, div_le_one hpos]; exact hlk
    have h_aeval_invariance : ‖1 - ε‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      simp [epsilon_minus_one_mem]
    rw [hrec]
    have hsplit : b * (1 - ε) - 1 = (b - 1) * (1 - ε) + (-ε) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖b - 1‖ * ‖1 - ε‖ ≤ ‖b - 1‖ * 1 := mul_le_mul_of_nonneg_left h_aeval_invariance (norm_nonneg _)
        _ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by rw [mul_one]; exact hb
        _ ≤ ((i + 1 : ℕ) : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); push_cast; linarith
    · rw [norm_neg]; push_cast; exact h_epsilon_bound_4

theorem scaled_binomial_matrix_power_identity {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) (N : ℕ) (hN : 0 < N) :
    ((N : ℚ_[l]))⁻¹ • ((X + 1) ^ N - 1) =
      ∑ i ∈ Finset.range N, (((N - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [(Commute.one_right X).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Nat.add_sub_cancel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul]
  congr 1
  have h := Nat.add_one_mul_choose_eq n i
  have hn1 : ((n + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have h' : ((n + 1 : ℕ) : ℚ_[l]) * (n.choose i : ℚ_[l]) =
      ((n + 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) := by exact_mod_cast h
  field_simp
  linear_combination h'.symm

theorem quadratic_times_geometric_decay (i : ℕ) : ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ (2 ^ (i + 1)) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) := by
        gcongr
    _ = 1 := by rw [sq, ← mul_pow, ← mul_pow]; norm_num

theorem linear_times_geometric_decay (i : ℕ) : ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ 2 ^ (i + 1) * (1 / 4 : ℝ) ^ (i + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (i + 1) := by rw [← mul_pow]; norm_num

theorem padic_log_convergence {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g A) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (nhds A) := by
  obtain ⟨hg, hA⟩ := h
  set X := g - 1 with hX
  have h_g_le_x : g = X + 1 := by rw [hX, sub_add_cancel]
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have l_ne_one : 1 < l := (Fact.out : l.Prime).one_lt
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_def_3
  have hr0 : 0 ≤ r := by positivity
  have h_r_le_r_pow4 : r ≤ 1 / 4 := by
    rw [h_def_3, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun i => (-1) ^ i / (i + 1) with hc
  set t : ℕ → ℕ → Matrix ι ι ℚ_[l] := fun k i =>
    (((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) with ht
  have hT : ∀ k, ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) = ∑ i ∈ Finset.range (l ^ k), t k i := by
    intro k
    rw [h_g_le_x]
    have := scaled_binomial_matrix_power_identity X (l ^ k) (pow_pos (Fact.out : l.Prime).pos k)
    rw [Nat.cast_pow] at this
    exact this
  have h_has_good_limit_4 : ∀ k, HasSum (t k) (∑ i ∈ Finset.range (l ^ k), t k i) := by
    intro k
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
    have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [ht, h0]
  have hdiff : ∀ k, HasSum (fun i => (c i • X ^ (i + 1)) - t k i)
      (A - ∑ i ∈ Finset.range (l ^ k), t k i) := fun k => hA.sub (h_has_good_limit_4 k)
  have hbound : ∀ k i a b, ‖((c i • X ^ (i + 1)) - t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k i a b
    have h_pow_bound_27 : ‖(X ^ (i + 1)) a b‖ ≤ (1 / 4 : ℝ) ^ (i + 1) :=
      (padic_matrix_power_norm_bound X hr0 hg i a b).trans (pow_le_pow_left₀ hr0 h_r_le_r_pow4 _)
    have hinv : ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ ≤ (i : ℝ) + 1 :=
      (padic_inverse_norm_bound l (i + 1) (Nat.succ_pos i)).trans_eq (by push_cast; ring)
    have hsq : ((-1 : ℚ_[l]) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    have h_deg : ‖c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹‖ =
        ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ := by
      rw [← norm_mul]
      have h1 : c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ =
          -(-1) ^ i * (((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹) := by
        simp only [hc]
        push_cast
        rw [div_eq_mul_inv]
        linear_combination (((l ^ k - 1).choose i : ℚ_[l]) * ((i : ℚ_[l]) + 1)⁻¹) * hsq
      rw [h1, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have he : ((c i • X ^ (i + 1)) - t k i) a b =
        (c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) * (X ^ (i + 1)) a b := by
      simp only [ht, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [he, norm_mul, h_deg]
    by_cases hik : i < l ^ k
    · have hb := binomial_coefficient_padic_bound l k i hik
      have hlk : ((l : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hl k)
      have hb' : ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ :=
        hb.trans (mul_le_mul (by linarith) hlk (by positivity) (by positivity))
      calc ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ *
            ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ * ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul (mul_le_mul hb' hinv (norm_nonneg _) (by positivity)) h_pow_bound_27 (norm_nonneg _)
              (by positivity)
        _ = (((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1)) * ((2 : ℝ) ^ k)⁻¹ := by ring
        _ ≤ 1 * ((2 : ℝ) ^ k)⁻¹ := by gcongr; exact quadratic_times_geometric_decay i
        _ = ((2 : ℝ) ^ k)⁻¹ := one_mul _
    · have hki : k ≤ i + 1 := by
        have := Nat.lt_pow_self (n := k) l_ne_one
        omega
      have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
      have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, mul_zero, zero_sub, norm_neg, norm_one, one_mul]
      calc ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ * ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul hinv h_pow_bound_27 (norm_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) := linear_times_geometric_decay i
        _ = ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [one_div, inv_pow]
        _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hki)
  have h_p_divides : ∀ k a b, ‖(A - ∑ i ∈ Finset.range (l ^ k), t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k a b
    have hs : HasSum (fun i => ((c i • X ^ (i + 1)) - t k i) a b)
        ((A - ∑ i ∈ Finset.range (l ^ k), t k i) a b) :=
      Pi.hasSum.mp (Pi.hasSum.mp (hdiff k) a) b
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs.tendsto_sum_nat) fun n => ?_
    simp only [Function.comp]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun i _ => hbound k i a b
  rw [show (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) =
      fun k => ∑ i ∈ Finset.range (l ^ k), t k i from funext hT]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  have := h_p_divides k a b
  rw [Matrix.sub_apply, norm_sub_rev] at this
  exact this

theorem matrix_product_norm_bound {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℚ_[l]) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hP : ∀ i j, ‖P i j‖ ≤ s)
    (hQ : ∀ i j, ‖Q i j‖ ≤ t) : ∀ i j, ‖(P * Q) i j‖ ≤ s * t := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hs ht) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hP i k) (hQ k j) (norm_nonneg _) hs

theorem power_preserves_close_to_identity {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    ∀ m : ℕ, ∀ i k, ‖(g ^ m - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_def_3
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [h_def_3]; apply inv_le_one_of_one_le₀; nlinarith
  intro m
  induction m with
  | zero => intro i k; simp [hr0]
  | succ m ih =>
    intro i k
    have he : g ^ (m + 1) - 1 = (g ^ m - 1) + (g ^ m - 1) * (g - 1) + (g - 1) := by
      rw [pow_succ]; noncomm_ring
    rw [he, Matrix.add_apply, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih i k) ?_)) (hg i k))
    exact (matrix_product_norm_bound _ _ hr0 hr0 ih hg i k).trans (by nlinarith)

theorem log_of_power_scales {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g A) (m : ℕ) : auxiliary_structure_hypotheses_transcendence_flatness_framework (g ^ m) (m • A) := by
  obtain ⟨B, hB⟩ := near_identity_has_log (g ^ m) (power_preserves_close_to_identity g h.1 m)
  have h1 := padic_log_convergence _ _ hB
  set L : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hL
  set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (L k)⁻¹ • (g ^ l ^ k - 1) with hY
  have y_in_z_set : Tendsto Y atTop (nhds A) := padic_log_convergence g A h
  have l_pos : ∀ k, L k ≠ 0 := fun k =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have h_g_le_n : ∀ k, g ^ l ^ k = 1 + L k • Y k := by
    intro k; simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (l_pos k), one_smul, add_sub_cancel]
  have fiber_product_construction : ∀ k, (L k)⁻¹ • ((g ^ m) ^ l ^ k - 1) =
      ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) • Y k ^ (i + 1) := by
    intro k
    rw [show (g ^ m) ^ l ^ k = (g ^ l ^ k) ^ m by rw [← pow_mul, ← pow_mul, mul_comm], h_g_le_n k,
      add_comm, (Commute.one_right (L k • Y k)).add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_pow, smul_smul, smul_smul]
    congr 1
    field_simp [l_pos k]
    ring
  have h_exp_growth : Tendsto L atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun k => ‖L k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
      funext k; simp only [hL]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [this]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  have h2 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0)) := by
    apply tendsto_finsetSum
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [if_true, pow_zero, mul_one, zero_add, pow_one, Nat.choose_one_right]
      exact y_in_z_set.const_smul _
    · rw [if_neg hi.ne']
      have hs : Tendsto (fun k => (m.choose (i + 1) : ℚ_[l]) * L k ^ i) atTop (nhds 0) := by
        have := (h_exp_growth.pow i).const_mul (m.choose (i + 1) : ℚ_[l])
        rwa [zero_pow hi.ne', mul_zero] at this
      have := hs.smul (y_in_z_set.pow (i + 1))
      rwa [zero_smul] at this
  have sum_swap : (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0) = m • A := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_ite_eq' (Finset.range m) 0, if_pos (Finset.mem_range.mpr hm),
        Nat.cast_smul_eq_nsmul]
  rw [sum_swap] at h2
  have h_coeff_eq_15 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds B) := by
    refine h1.congr fun k => ?_
    exact fiber_product_construction k
  have hBA : B = m • A := tendsto_nhds_unique h_coeff_eq_15 h2
  exact ⟨power_preserves_close_to_identity g h.1 m, hBA ▸ hB.2⟩

theorem log_in_adjoin_of_g {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g A) : A ∈ Algebra.adjoin ℚ_[l] {g} := by
  set S := Algebra.adjoin ℚ_[l] ({g} : Set (Matrix ι ι ℚ_[l])) with hS
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have log_height_bound_2 : ∀ k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1) ∈ S := fun k =>
    S.smul_mem (S.pow_mem (S.sub_mem (Algebra.self_mem_adjoin_singleton _ _) S.one_mem) _) _
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.mem_of_tendsto h.2.tendsto_sum_nat
    (Eventually.of_forall fun n => S.sum_mem fun k _ => log_height_bound_2 k)

def inverse_adjoin_property : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (g A : Matrix ι ι ℚ_[l]), auxiliary_structure_hypotheses_transcendence_flatness_framework g A → g ∈ Algebra.adjoin ℚ_[l] {A}

def valuation_bound_transfer_lie_adjoint_and_bilinear_forms_2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (j : ℚ_[l] →+* ℂ) (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, spectrum_ncard (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, auxiliary_structure_hypotheses_transcendence_flatness_framework g A ∧ B = A.map j}, spectrum_ncard A ≤ m

theorem main_result_from_adjoin_and_valuation (hadj : inverse_adjoin_property) (kernel_nonzero : valuation_bound_transfer_lie_adjoint_and_bilinear_forms_2) : p_adic_log_spectrum_bound := by
  intro l _ ι _ _ j
  refine ⟨fun g hg => near_identity_has_log g hg, fun g A h => ⟨?_, fun m => log_of_power_scales g A h m, padic_log_convergence g A h⟩,
    kernel_nonzero l ι j⟩
  exact le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hadj l ι g A h)))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (log_in_adjoin_of_g g A h)))

theorem k_plus_one_times_quarter_pow_k_bound (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 1 / 2 := by
  have two_pow_k_bound : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 2 ^ k * (1 / 4 : ℝ) ^ k := by gcongr
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 2 := pow_one _

theorem padic_log_series_has_sum {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℚ_[l]) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1))
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) := by
  obtain ⟨B, -, hB⟩ := near_identity_has_log (1 + Z) (by simpa using one_point_weighted_sum_probabilistic_independence_bounds)
  simp only [add_sub_cancel_left] at hB
  exact hB.summable.hasSum

theorem power_difference_bound_lie_adjoint_and_bilinear_forms {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, ‖Z i j‖ ≤ r)
    (hW : ∀ i j, ‖W i j‖ ≤ r) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ n : ℕ, ∀ i j, ‖(Z ^ (n + 1) - W ^ (n + 1)) i j‖ ≤ r ^ n * δ := by
  intro n
  induction n with
  | zero => simpa using hZW
  | succ n ih =>
    intro i j
    have he : Z ^ (n + 1 + 1) - W ^ (n + 1 + 1) =
        Z * (Z ^ (n + 1) - W ^ (n + 1)) + (Z - W) * W ^ (n + 1) := by
      rw [pow_succ' Z (n + 1), pow_succ' W (n + 1)]; noncomm_ring
    rw [he, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (matrix_product_norm_bound _ _ hr (by positivity) one_point_weighted_sum_probabilistic_independence_bounds ih i j).trans_eq ?_
      ring
    · refine (matrix_product_norm_bound _ _ hδ (pow_nonneg hr _) hZW (padic_matrix_power_norm_bound W hr hW n) i j).trans_eq ?_
      ring

theorem log_series_difference_bound {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {δ : ℝ} (hδ : 0 ≤ δ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹)
    (hW : ∀ i j, ‖W i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ i j, ‖((∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) -
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • W ^ (k + 1)) - (Z - W)) i j‖ ≤ δ / 2 := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_def_3
  have hr0 : 0 ≤ r := by positivity
  have h_r_le_r_pow4 : r ≤ 1 / 4 := by
    rw [h_def_3, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun k => (-1) ^ k / (k + 1) with hc
  have hs := ((padic_log_series_has_sum Z one_point_weighted_sum_probabilistic_independence_bounds).sub (padic_log_series_has_sum W hW)).sub
    (hasSum_ite_eq (0 : ℕ) (Z - W))
  intro a b
  have hs' := Pi.hasSum.mp (Pi.hasSum.mp hs a) b
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs'.tendsto_sum_nat) fun n => ?_
  simp only [Function.comp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; positivity
  · rw [if_neg hk.ne', sub_zero, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h_deg : ‖c k‖ ≤ (k : ℝ) + 1 := by
      simp only [hc]
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := padic_inverse_norm_bound l (k + 1) (Nat.succ_pos k)
      exact (le_of_eq (by push_cast; ring)).trans (this.trans_eq (by push_cast; ring))
    have hd := power_difference_bound_lie_adjoint_and_bilinear_forms Z W hr0 hδ one_point_weighted_sum_probabilistic_independence_bounds hW hZW k a b
    calc ‖c k‖ * ‖(Z ^ (k + 1) - W ^ (k + 1)) a b‖ ≤ ((k : ℝ) + 1) * (r ^ k * δ) :=
          mul_le_mul h_deg hd (norm_nonneg _) (by positivity)
      _ ≤ ((k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k * δ) := by gcongr
      _ = (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) * δ := by ring
      _ ≤ (1 / 2) * δ := by gcongr; exact k_plus_one_times_quarter_pow_k_bound k hk
      _ = δ / 2 := by ring

theorem inverse_adjoin_property_holds : inverse_adjoin_property := by
  intro l _ ι _ _ g A h
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with h_def_3
  have hr0 : 0 ≤ r := by positivity
  set X := g - 1 with h_ratio_quantity_eq
  have hX : ∀ i j, ‖X i j‖ ≤ r := h.1
  set T : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] :=
    fun Z => ∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1) with hT
  have mul_support_subset : T X = A := (padic_log_series_has_sum X hX).unique h.2
  set S := Algebra.adjoin ℚ_[l] ({A} : Set (Matrix ι ι ℚ_[l])) with hS
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have analytic_bound : A ∈ S := Algebra.self_mem_adjoin_singleton _ _
  have hTS : ∀ Z, (∀ i j, ‖Z i j‖ ≤ r) → Z ∈ S → T Z ∈ S := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds hZS
    exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.mem_of_tendsto (padic_log_series_has_sum Z one_point_weighted_sum_probabilistic_independence_bounds).tendsto_sum_nat
      (Eventually.of_forall fun n => S.sum_mem fun k _ => S.smul_mem (S.pow_mem hZS _) _)
  set F : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] := fun Z => A + Z - T Z with hF
  have h_bound_105 : F X = X := by simp only [hF, mul_support_subset]; abel
  have key : ∀ n : ℕ, F^[n] 0 ∈ S ∧ ∀ i j, ‖(F^[n] 0 - X) i j‖ ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨S.zero_mem, fun i j => ?_⟩
      simpa using hX i j
    | succ n ih =>
      obtain ⟨hmem, hb⟩ := ih
      set Z := F^[n] 0 with z_def_3
      have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, ‖Z i j‖ ≤ r := by
        intro i j
        have : Z i j = (Z - X) i j + X i j := by simp
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb i j).trans ?_) (hX i j))
        calc r * (1 / 2) ^ n ≤ r * 1 := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = r := mul_one r
      rw [Function.iterate_succ_apply']
      refine ⟨S.sub_mem (S.add_mem analytic_bound hmem) (hTS Z one_point_weighted_sum_probabilistic_independence_bounds hmem), fun i j => ?_⟩
      have hc := log_series_difference_bound Z X (by positivity) one_point_weighted_sum_probabilistic_independence_bounds hX hb i j
      have he : (F Z - X) = -((T Z - T X) - (Z - X)) := by
        simp only [hF]; rw [mul_support_subset]; abel
      rw [he, Matrix.neg_apply, norm_neg]
      refine hc.trans_eq ?_
      ring
  have htend : Tendsto (fun n => F^[n] 0) atTop (nhds X) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have := (key n).2 a b
    rwa [Matrix.sub_apply] at this
  have h_step_cond : X ∈ S := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation.mem_of_tendsto htend (Eventually.of_forall fun n => (key n).1)
  have : g = X + 1 := by rw [h_ratio_quantity_eq, sub_add_cancel]
  rw [this]
  exact S.add_mem h_step_cond S.one_mem

theorem adjoin_generator_from_valuation_bound (kernel_nonzero : valuation_bound_transfer_lie_adjoint_and_bilinear_forms_2) : p_adic_log_spectrum_bound := main_result_from_adjoin_and_valuation inverse_adjoin_property_holds kernel_nonzero

theorem frobenius_product_convergence {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l])) (hL : ∀ p ∈ L, auxiliary_structure_hypotheses_transcendence_flatness_framework p.1 p.2) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1))
      atTop (nhds (L.map Prod.snd).sum) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : auxiliary_structure_hypotheses_transcendence_flatness_framework p.1 p.2 := hL p (List.mem_cons_self)
    have ih' := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    set c : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hc
    have hc0 : ∀ k, c k ≠ 0 := fun k =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
    set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • (p.1 ^ l ^ k - 1) with hY
    set Q : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1)
      with hQ
    have h_stabilizes_eventually : Tendsto Y atTop (nhds p.2) := padic_log_convergence p.1 p.2 hp
    have hct : Tendsto c atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun k => ‖c k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
        funext k; simp only [hc]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
      rw [this]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
        (by exact_mod_cast (Fact.out : l.Prime).one_lt))
    have fiber_product_construction : ∀ k, (c k)⁻¹ • (((p :: L).map fun p => p.1 ^ l ^ k).prod - 1) =
        Y k + Q k + c k • (Y k * Q k) := by
      intro k
      have h1 : p.1 ^ l ^ k = 1 + c k • Y k := by
        simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      have h2 : (L.map fun p => p.1 ^ l ^ k).prod = 1 + c k • Q k := by
        simp only [hQ]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      rw [List.map_cons, List.prod_cons, h1, h2]
      have e : ∀ (a : ℚ_[l]) (U V : Matrix ι ι ℚ_[l]),
          (1 + a • U) * (1 + a • V) - 1 = a • (U + V + a • (U * V)) := by
        intro a U V
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
        abel
      rw [e (c k) (Y k) (Q k), smul_smul, inv_mul_cancel₀ (hc0 k), one_smul]
    have hlim : Tendsto (fun k => Y k + Q k + c k • (Y k * Q k)) atTop
        (nhds (p.2 + (L.map Prod.snd).sum + (0 : ℚ_[l]) • (p.2 * (L.map Prod.snd).sum))) :=
      (h_stabilizes_eventually.add ih').add (hct.smul (h_stabilizes_eventually.mul ih'))
    rw [zero_smul, add_zero] at hlim
    rw [List.map_cons, List.sum_cons]
    refine hlim.congr fun k => ?_
    rw [fiber_product_construction k]

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
