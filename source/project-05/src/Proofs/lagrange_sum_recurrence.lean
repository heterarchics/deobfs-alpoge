module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
namespace algebraic_cocycle_data

open Finset

variable {ι : Type*} [DecidableEq ι]

def lagrange_sum (x : ι → ℝ) (S : Finset ι) (N : ℕ) : ℝ :=
  ∑ i ∈ S, x i ^ N / ∏ j ∈ S.erase i, (x i - x j)

theorem lagrange_sum_recurrence (x : ι → ℝ) (S : Finset ι) (hx : Set.InjOn x S) {a : ι} (ha : a ∈ S) (N : ℕ) :
    lagrange_sum x S (N + 1) = x a * lagrange_sum x S N + lagrange_sum x (S.erase a) N := by
  have key : ∀ i ∈ S.erase a, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) =
      x i ^ N / ∏ j ∈ (S.erase a).erase i, (x i - x j) := by
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have haS : a ∈ S.erase i := Finset.mem_erase.2 ⟨hia.symm, ha⟩
    have kernel_nonzero : x i - x a ≠ 0 := sub_ne_zero.2 fun h => hia (hx hiS ha h)
    rw [← Finset.mul_prod_erase (S.erase i) (fun j => x i - x j) haS, Finset.erase_right_comm,
      mul_div_mul_left _ _ kernel_nonzero]
  have h1 : lagrange_sum x S (N + 1) - x a * lagrange_sum x S N =
      ∑ i ∈ S, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) := by
    unfold lagrange_sum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← Finset.add_sum_erase S _ ha, sub_self, zero_mul, zero_div, zero_add,
    Finset.sum_congr rfl key] at h1
  unfold lagrange_sum at h1 ⊢
  linarith

theorem lagrange_sum_vanishing (x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k + 1 → Set.InjOn x S →
    (∀ N < k, lagrange_sum x S N = 0) ∧ lagrange_sum x S k = 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    refine ⟨fun N hN => absurd hN (Nat.not_lt_zero N), ?_⟩
    simp [lagrange_sum]
  | succ k ih =>
    intro S hS hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    have hca : (S.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    have hcb : (S.erase b).card = k + 1 := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨ha0, imaginary_part_inequality⟩ := ih (S.erase a) hca (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    obtain ⟨corollary_Q, hb1⟩ := ih (S.erase b) hcb (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    have kernel_nonzero : x a - x b ≠ 0 := sub_ne_zero.2 fun h => hab (hx ha hb h)
    have low : ∀ N < k + 1, lagrange_sum x S N = 0 := by
      intro N hN
      have e1 := lagrange_sum_recurrence x S hx ha N
      have e2 := lagrange_sum_recurrence x S hx hb N
      have h_c_prime_3 : lagrange_sum x (S.erase a) N = lagrange_sum x (S.erase b) N := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h | h
        · rw [ha0 N h, corollary_Q N h]
        · rw [h, imaginary_part_inequality, hb1]
      have : (x a - x b) * lagrange_sum x S N = 0 := by rw [sub_mul]; linarith
      exact (mul_eq_zero.1 this).resolve_left kernel_nonzero
    refine ⟨low, ?_⟩
    rw [lagrange_sum_recurrence x S hx ha k, low k (Nat.lt_succ_self k), imaginary_part_inequality, mul_zero, zero_add]

theorem lagrange_sum_bounds (x : ι → ℝ) {a b : ℝ} (ha : 0 < a) : ∀ (k d : ℕ) (S : Finset ι),
    S.card = k + 1 →
    Set.InjOn x S → (∀ i ∈ S, a ≤ x i ∧ x i ≤ b) →
      a ^ d ≤ lagrange_sum x S (k + d) ∧ lagrange_sum x S (k + d) ≤ ((k : ℝ) + 1) ^ d * b ^ d := by
  intro k
  induction k with
  | zero =>
    intro d S hS _ hab
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    have hi := hab i (Finset.mem_singleton_self i)
    simp only [lagrange_sum, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, div_one,
        zero_add,
      Nat.cast_zero, one_pow, one_mul]
    exact ⟨pow_le_pow_left₀ ha.le hi.1 d, pow_le_pow_left₀ (ha.le.trans hi.1) hi.2 d⟩
  | succ k ih =>
    intro d
    induction d with
    | zero =>
      intro S hS hx _
      simp [(lagrange_sum_vanishing x (k + 1) S hS hx).2]
    | succ d h1_2 =>
      intro S hS hx hab
      obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hci : (S.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi]; omega
      have e1 := lagrange_sum_recurrence x S hx hi (k + 1 + d)
      rw [show k + 1 + (d + 1) = k + 1 + d + 1 by omega, e1]
      obtain ⟨l1, u1⟩ := h1_2 S hS hx hab
      obtain ⟨q_times_H1_times_exp_le_H1_pi, primrec_snd_unpair⟩ := ih (d + 1) (S.erase i) hci
        (hx.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
        (fun j hj => hab j (Finset.mem_of_mem_erase hj))
      rw [show k + (d + 1) = k + 1 + d by omega] at q_times_H1_times_exp_le_H1_pi primrec_snd_unpair
      have hxi := hab i hi
      have hb : 0 ≤ b := ha.le.trans (hxi.1.trans hxi.2)
      have block_sign_matrix : 0 ≤ a ^ d := pow_nonneg ha.le d
      have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : 0 ≤ b ^ d := pow_nonneg hb d
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos : 0 ≤ lagrange_sum x S (k + 1 + d) := block_sign_matrix.trans l1
      constructor
      · have : a * a ^ d ≤ x i * lagrange_sum x S (k + 1 + d) :=
          mul_le_mul hxi.1 l1 block_sign_matrix (ha.le.trans hxi.1)
        have : 0 ≤ a * a ^ d := mul_nonneg ha.le block_sign_matrix
        have : 0 ≤ a ^ (d + 1) := pow_nonneg ha.le _
        rw [pow_succ']
        nlinarith
      · have h3 : x i * lagrange_sum x S (k + 1 + d) ≤ b * (((k + 1 : ℕ) : ℝ) + 1) ^ d * b ^ d := by
          rw [mul_assoc]; exact mul_le_mul hxi.2 u1 hpos hb
        have h4 : ((k : ℝ) + 1) ^ (d + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
              (by linarith)
        push_cast at h3 ⊢
        have h5 : ((k : ℝ) + 1) ^ (d + 1) * b ^ (d + 1) ≤ ((k : ℝ) + 1) *
            ((k : ℝ) + 2) ^ d * b ^ (d + 1) :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hb _)
        have reduction_coordinate_height_dichotomy : ((k : ℝ) + 1 + 1) ^ (d + 1) * b ^ (d + 1) =
            b * ((k : ℝ) + 1 + 1) ^ d * b ^ d + ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d * b ^
                (d + 1) := by
          ring
        rw [reduction_coordinate_height_dichotomy]
        linarith

def inv_nat (l : ℕ) : ℝ := 1 / (l : ℝ)

theorem inv_nat_injective : Function.Injective inv_nat := by
  intro l l' h
  simpa [inv_nat] using h

theorem inv_nat_separation {n W l l' : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hl : l ∈ Finset.Icc n (n + W))
    (hl' : l' ∈ Finset.Icc n (n + W)) (kernel_nonzero : l ≠ l') :
    1 / (4 * (n : ℝ) ^ 2) ≤ |inv_nat l - inv_nat l'| := by
  rw [Finset.mem_Icc] at hl hl'
  have h_last_bound : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h_z_2 : (0 : ℝ) < l' := by exact_mod_cast (show 0 < l' by omega)
  have h1 : inv_nat l - inv_nat l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    unfold inv_nat; field_simp
  have h2 : (1 : ℝ) ≤ |(l' : ℝ) - l| := by
    have h := Int.one_le_abs (sub_ne_zero.2 (show (l' : ℤ) ≠ l by exact_mod_cast Ne.symm kernel_nonzero))
    exact_mod_cast h
  have h3 : (l : ℝ) * l' ≤ 4 * (n : ℝ) ^ 2 := by
    have a1 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    have a2 : (l' : ℝ) ≤ 2 * n := by exact_mod_cast (show l' ≤ 2 * n by omega)
    nlinarith
  rw [h1, abs_div, abs_of_pos (mul_pos h_last_bound h_z_2)]
  exact div_le_div₀ (abs_nonneg _) h2 (mul_pos h_last_bound h_z_2) h3

theorem inv_nat_lagrange_rewrite {T : Finset ℕ} {e D l : ℕ} (hT : T.card = e + 2) (h0 : ∀ l ∈ T, l ≠ 0) (hl : l ∈ T)
    (hD : 0 < D) (m : ℝ) :
    m / (D * (l : ℝ) ^ e) / ∏ l' ∈ T.erase l, (inv_nat l - inv_nat l') =
      (∏ l' ∈ T, (l' : ℝ)) / D * (m / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)) := by
  have h_last_bound : (l : ℝ) ≠ 0 := by exact_mod_cast h0 l hl
  have log_height_bound : ∀ l' ∈ T.erase l, inv_nat l - inv_nat l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    intro l' hl'
    have : (l' : ℝ) ≠ 0 := by exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
    unfold inv_nat; field_simp
  have hP : ∏ l' ∈ T.erase l, (inv_nat l - inv_nat l') =
      (∏ l' ∈ T.erase l, ((l' : ℝ) - l)) / ((l : ℝ) ^ (e + 1) * ∏ l' ∈ T.erase l, (l' : ℝ)) := by
    rw [Finset.prod_congr rfl log_height_bound, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const,
      Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega]
  have hπ : ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hQ : ∏ l' ∈ T.erase l, (l' : ℝ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hP, ← Finset.mul_prod_erase T (fun l' => (l' : ℝ)) hl]
  field_simp
  ring

theorem integer_lagrange_lower_bound {T : Finset ℕ} {n W e : ℕ} (hT : T.card = e + 2) (h_kernel_bound_3 : T ⊆ Finset.Icc n
    (n + W))
    (m : ℕ → ℤ) (hs : ∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0) :
    1 ≤ |∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)| * ((W : ℝ) + 1) ^ ((e + 1) *
        (e + 2)) := by
  set q : ℕ → ℝ := fun l => ∏ l' ∈ T.erase l, ((l' : ℝ) - l) with hq
  have zero_character_bounded_denominator : ∀ l ∈ T, q l ≠ 0 := by
    intro l _
    rw [hq, Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hint : (∑ l ∈ T, (m l : ℝ) / q l) * ∏ l ∈ T, q l =
      ((∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'') : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_prod_erase T q hl]
    field_simp [zero_character_bounded_denominator l hl]
    rfl
  have sieve_nonzero_cond : ∀ l ∈ T, ∀ l' ∈ T, |(l' : ℝ) - l| ≤ (W : ℝ) + 1 := by
    intro l hl l' hl'
    have a := Finset.mem_Icc.1 (h_kernel_bound_3 hl)
    have b := Finset.mem_Icc.1 (h_kernel_bound_3 hl')
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast a.1
    have a2 : (l : ℝ) ≤ n + W := by exact_mod_cast a.2
    have exponential_size_bound : (n : ℝ) ≤ l' := by exact_mod_cast b.1
    have product_le_exponential : (l' : ℝ) ≤ n + W := by exact_mod_cast b.2
    rw [abs_le]
    constructor <;> linarith
  have H_product_rule : |∏ l ∈ T, q l| ≤ ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by
    rw [Finset.abs_prod]
    calc ∏ l ∈ T, |q l| ≤ ∏ _l ∈ T, ((W : ℝ) + 1) ^ (e + 1) := by
          refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l hl => ?_
          rw [hq, Finset.abs_prod]
          calc ∏ l' ∈ T.erase l, |(l' : ℝ) - l| ≤ ∏ _l' ∈ T.erase l, ((W : ℝ) + 1) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                  fun l' hl' => sieve_nonzero_cond l hl l' (Finset.mem_of_mem_erase hl')
            _ = ((W : ℝ) + 1) ^ (e + 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem hl, hT,
                    show e + 2 - 1 = e + 1 by omega]
      _ = ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by rw [Finset.prod_const, hT, ← pow_mul]
  have h_c_times_e_ne_zero : ∏ l ∈ T, q l ≠ 0 := Finset.prod_ne_zero_iff.2 zero_character_bounded_denominator
  set z : ℤ := ∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'')
  have hz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hint
    exact mul_ne_zero hs h_c_times_e_ne_zero hint
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [← hint, abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left H_product_rule (abs_nonneg _))

theorem complex_lagrange_bound {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (h_kernel_bound_3 : T ⊆ Finset.Icc n (n + W)) (f : ℕ → ℂ) {E : ℝ} (hf : ∀ l ∈ T, ‖f l‖ ≤ E) :
    ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (inv_nat l - inv_nat l') : ℝ) : ℂ)‖ ≤
      ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : ∀ l ∈ T, ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ ≤ |∏ l' ∈ T.erase l, (inv_nat l - inv_nat l')| := by
    intro l hl
    have h : ∏ _l' ∈ T.erase l, (1 / (4 * (n : ℝ) ^ 2)) ≤ ∏ l' ∈ T.erase l, |inv_nat l - inv_nat l'| :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l' hl' =>
        inv_nat_separation hn hW (h_kernel_bound_3 hl) (h_kernel_bound_3 (Finset.mem_of_mem_erase hl'))
            (Finset.ne_of_mem_erase hl').symm
    rwa [Finset.prod_const, Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega,
        one_div,
      inv_pow, ← Finset.abs_prod] at h
  have hpos : 0 < ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ := by positivity
  calc ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (inv_nat l - inv_nat l') : ℝ) : ℂ)‖
      ≤ ∑ l ∈ T, ‖f l / ((∏ l' ∈ T.erase l, (inv_nat l - inv_nat l') : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ T, E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← div_inv_eq_mul]
      exact div_le_div₀ ((norm_nonneg _).trans (hf l hl)) (hf l hl) hpos (hP l hl)
    _ = ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      rw [Finset.sum_const, hT, nsmul_eq_mul]
      push_cast
      ring

theorem power_series_lagrange_identity (η : PowerSeries ℂ) {M : ℕ} (hM : 0 < M) (T : Finset ℕ) :
    ∑ l ∈ T, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) /
        ((∏ l' ∈ T.erase l, (inv_nat l - inv_nat l') : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (lagrange_sum inv_nat T j : ℂ) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z : ℂ, (PowerSeries.trunc (M + 1) η).eval z =
      ∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j η * z ^ j := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt η M)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [PowerSeries.coeff_trunc, Finset.mem_range.1 hj]
  simp only [homogeneous_form_eval_diophantine_approximation_main_2, lagrange_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [inv_nat]
  push_cast
  ring

theorem inv_nat_lagrange_bounds {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (h_kernel_bound_3 : T ⊆ Finset.Icc n (n + W)) (j : ℕ) :
    |lagrange_sum inv_nat T j| ≤ ((e : ℝ) + 2) ^ j * (1 / (n : ℝ)) ^ (j - (e + 1)) ∧
      (e + 1 ≤ j → (1 / (2 * (n : ℝ))) ^ (j - (e + 1)) ≤ lagrange_sum inv_nat T j) := by
  have hinj : Set.InjOn inv_nat T := inv_nat_injective.injOn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  have hab : ∀ l ∈ T, 1 / (2 * (n : ℝ)) ≤ inv_nat l ∧ inv_nat l ≤ 1 / n := by
    intro l hl
    have h := Finset.mem_Icc.1 (h_kernel_bound_3 hl)
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast h.1
    have a2 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    unfold inv_nat
    exact ⟨one_div_le_one_div_of_le (by linarith) a2, one_div_le_one_div_of_le quadratic_form_real_part_nonnegativity a1⟩
  rcases lt_or_ge j (e + 1) with hj | hj
  · rw [(lagrange_sum_vanishing inv_nat (e + 1) T (by omega) hinj).1 j hj, abs_zero]
    exact ⟨by positivity, fun h => absurd h (not_le.2 hj)⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨lo, up⟩ := lagrange_sum_bounds inv_nat (a := 1 / (2 * (n : ℝ))) (b := 1 / n) (by positivity)
        (e + 1) d T
      (by omega) hinj hab
    rw [show e + 1 + d - (e + 1) = d by omega]
    have h0 : 0 ≤ lagrange_sum inv_nat T (e + 1 + d) := (pow_nonneg (by positivity) d).trans lo
    refine ⟨?_, fun _ => lo⟩
    rw [abs_of_nonneg h0]
    refine up.trans ?_
    have h2 : (((e + 1 : ℕ) : ℝ) + 1) ^ d ≤ ((e : ℝ) + 2) ^ (e + 1 + d) := by
      push_cast
      rw [show (e : ℝ) + 1 + 1 = e + 2 by ring]
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) (by omega)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

end algebraic_cocycle_data

open algebraic_cocycle_data in
theorem min_formula : algebraic_cocycle_data := by
  classical
  intro η e D W hD hj
  obtain ⟨find_spec_2, hc0⟩ := Nat.find_spec hj
  set ring_int_embedding := Nat.find hj with hj0
  refine ⟨e + ring_int_embedding + 2, fun M hM B => ?_⟩
  set d0 := ring_int_embedding - (e + 1) with moller_character_formula
  set multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 := ‖PowerSeries.coeff ring_int_embedding η‖ with hcj
  have nonzero_element : 0 < multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 := norm_pos_iff.2 hc0
  set C1 : ℝ := ∑ j ∈ Finset.range M, ‖PowerSeries.coeff j η‖ * ((e : ℝ) + 2) ^ j with spectrum_map_comp
  set ring_hom_commutes : ℝ := ((e : ℝ) + 2) * |B| * 4 ^ (e + 1) with valuation_bound_3
  have h_nonneg_10 : 0 ≤ C1 := Finset.sum_nonneg fun j _ => by positivity
  have ring_hom_nonneg : 0 ≤ ring_hom_commutes := by positivity
  set K := (e + 1) * (e + 2) with hK
  obtain ⟨N, hN⟩ := exists_nat_gt ((C1 + ring_hom_commutes) * 2 ^ d0 / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 + (C1 + ring_hom_commutes) * D * ((W : ℝ) + 1) ^ K)
  refine ⟨max N (max W 1), fun n hn T h_kernel_bound_3 hT => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have h_det_norm_eq : W ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  by_contra hcard
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (show e + 2 ≤ T.card by omega)
  have h_holomorphic_inv : S ⊆ Finset.Icc n (n + W) := hST.trans h_kernel_bound_3
  have hS0 : ∀ l ∈ S, l ≠ 0 := fun l hl => by have := (Finset.mem_Icc.1 (h_holomorphic_inv hl)).1; omega
  choose! m hm using hT
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  set u : ℝ := 1 / (n : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one quadratic_form_real_part_nonnegativity]; exact hnR
  have h_product_bound_5 : u * n = 1 := by rw [hu]; field_simp
  set P : ℕ → ℝ := fun l => ∏ l' ∈ S.erase l, (inv_nat l - inv_nat l') with hP
  set structure_compatibility_and_submodule_decomposition : ℝ := ∑ l ∈ S, (m l : ℝ) / (D * (l : ℝ) ^ e) / P l with coproduct_pair_prop
  set mv_poly_with_list_vars_type : ℂ := ∑ l ∈ S, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) / (P l : ℂ) with h_divisor_2
  set err : ℕ → ℂ := fun l =>
    (m l : ℂ) / (D * (l : ℂ) ^ e) - (PowerSeries.trunc M η).eval (1 / (l : ℂ)) with h_sum_bound_3
  set h_triple_2 : ℂ := ∑ l ∈ S, err l / (P l : ℂ) with hDE
  set S0 : ℝ := ∑ l ∈ S, (m l : ℝ) / ∏ l' ∈ S.erase l, ((l' : ℝ) - l) with s0_def
  have hsplit : (structure_compatibility_and_submodule_decomposition : ℂ) = mv_poly_with_list_vars_type + h_triple_2 := by
    rw [coproduct_pair_prop, h_divisor_2, hDE, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_div]
    simp only [h_sum_bound_3]
    ring
  have derivation_eval_eq : structure_compatibility_and_submodule_decomposition = (∏ l ∈ S, (l : ℝ)) / D * S0 := by
    rw [coproduct_pair_prop, s0_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => inv_nat_lagrange_rewrite hS hS0 hl hD (m l)
  have h_norm_bound_16 : ‖h_triple_2‖ ≤ ring_hom_commutes * u ^ (d0 + 1) := by
    have hE : ∀ l ∈ S, ‖err l‖ ≤ |B| * u ^ M := by
      intro l hl
      have h1 := hm l (hST hl)
      have l_ne_one : (n : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 (h_holomorphic_inv hl)).1
      have h2 : (1 / (l : ℝ)) ^ M ≤ u ^ M :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le quadratic_form_real_part_nonnegativity l_ne_one) M
      calc ‖err l‖ ≤ B * (1 / (l : ℝ)) ^ M := h1
        _ ≤ |B| * (1 / (l : ℝ)) ^ M := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
        _ ≤ |B| * u ^ M := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
    have h3 := complex_lagrange_bound hn1 h_det_norm_eq hS h_holomorphic_inv err hE
    have h4 : u ^ M * (n : ℝ) ^ (2 * (e + 1)) ≤ u ^ (d0 + 1) := by
      obtain ⟨R, hR⟩ : ∃ R, M = R + 2 * (e + 1) := ⟨M - 2 * (e + 1), by omega⟩
      rw [hR, pow_add, mul_assoc, ← mul_pow, h_product_bound_5, one_pow, mul_one]
      exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    calc ‖h_triple_2‖ ≤ ((e : ℝ) + 2) * (|B| * u ^ M) * (4 * (n : ℝ) ^ 2) ^ (e + 1) := h3
      _ = ring_hom_commutes * (u ^ M * (n : ℝ) ^ (2 * (e + 1))) := by rw [valuation_bound_3]; ring
      _ ≤ ring_hom_commutes * u ^ (d0 + 1) := mul_le_mul_of_nonneg_left h4 ring_hom_nonneg
  have coefficients_realizable_as_mvpolynomials : mv_poly_with_list_vars_type = ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (lagrange_sum inv_nat S j : ℂ) :=
    power_series_lagrange_identity η (by omega) S
  have mv_poly_norm_bound : ‖mv_poly_with_list_vars_type‖ ≤ C1 := by
    rw [coefficients_realizable_as_mvpolynomials, spectrum_map_comp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (inv_nat_lagrange_bounds hn1 h_det_norm_eq hS h_holomorphic_inv j).1.trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0.le hu1)
  have weighted_lower_bound : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (u ^ d0 * (1 / 2) ^ d0) - C1 * u ^ (d0 + 1) ≤ ‖mv_poly_with_list_vars_type‖ := by
    have h_mem_range : ring_int_embedding ∈ Finset.range M := Finset.mem_range.2 (by omega)
    rw [coefficients_realizable_as_mvpolynomials, ← Finset.add_sum_erase _ _ h_mem_range]
    set a : ℂ := PowerSeries.coeff ring_int_embedding η * (lagrange_sum inv_nat S ring_int_embedding : ℂ) with a_norm_sq
    set b : ℂ := ∑ j ∈ (Finset.range M).erase ring_int_embedding, PowerSeries.coeff j η *
        (lagrange_sum inv_nat S j : ℂ) with b_def_2
    have ha : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (u ^ d0 * (1 / 2) ^ d0) ≤ ‖a‖ := by
      have h := (inv_nat_lagrange_bounds hn1 h_det_norm_eq hS h_holomorphic_inv ring_int_embedding).2 (by omega)
      have hpos : 0 ≤ lagrange_sum inv_nat S ring_int_embedding := (pow_nonneg (by positivity) _).trans h
      rw [a_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (norm_nonneg _)
      rw [hu, moller_character_formula]
      ring
    have hb : ‖b‖ ≤ C1 * u ^ (d0 + 1) := by
      rw [b_def_2]
      refine (norm_sum_le _ _).trans ?_
      rw [spectrum_map_comp, Finset.sum_mul]
      refine (Finset.sum_le_sum fun j hjm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hjm) with hlt | hgt
      · rcases lt_or_ge j (e + 1) with poly_subst_rename | poly_subst_rename
        · rw [(lagrange_sum_vanishing inv_nat (e + 1) S (by omega) inv_nat_injective.injOn).1 j poly_subst_rename, abs_zero,
            mul_zero]
          positivity
        · have hc : PowerSeries.coeff j η = 0 := by
            have exists_orthogonal_nilpotent_element := Nat.find_min hj hlt
            by_contra kernel_nonzero
            exact exists_orthogonal_nilpotent_element ⟨by omega, kernel_nonzero⟩
          rw [hc, norm_zero, zero_mul]
          positivity
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (inv_nat_lagrange_bounds hn1 h_det_norm_eq hS h_holomorphic_inv j).1.trans (mul_le_mul_of_nonneg_left ?_
            (by positivity))
        exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    have hab := norm_add_le (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at hab
    linarith
  have h_reduction_bound : (C1 + ring_hom_commutes) * 2 ^ d0 / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 + (C1 + ring_hom_commutes) * D * ((W : ℝ) + 1) ^ K < n :=
    hN.trans_le (by exact_mod_cast hnN)
  have hX1 : 0 ≤ (C1 + ring_hom_commutes) * 2 ^ d0 / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 := by positivity
  have hX2 : 0 ≤ (C1 + ring_hom_commutes) * D * ((W : ℝ) + 1) ^ K := by positivity
  by_cases hz : S0 = 0
  · have h_deriv_eval_zero : structure_compatibility_and_submodule_decomposition = 0 := by rw [derivation_eval_eq, hz, mul_zero]
    rw [h_deriv_eval_zero, Complex.ofReal_zero] at hsplit
    have heq : ‖mv_poly_with_list_vars_type‖ = ‖h_triple_2‖ := by rw [eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
    have key : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (u ^ d0 *    (1 / 2) ^ d0) ≤ (C1 + ring_hom_commutes) * (u ^ d0 * u) := by
      have h := weighted_lower_bound.trans (heq.le.trans h_norm_bound_16)
      rw [pow_succ] at h
      linarith
    have hw : 0 < u ^ d0 := pow_pos   hu0 _
    have degree_formula_local_embedding_approximation : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (1 / 2) ^ d0 ≤ (C1 + ring_hom_commutes) * u := by
      have h : u ^ d0 * (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 *    (1 / 2) ^ d0) ≤ u ^ d0 * ((C1 + ring_hom_commutes) * u) := by linarith
      exact le_of_mul_le_mul_left     h hw
    have unit_shift_lemma : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (1 / 2) ^ d0 * n ≤ C1 + ring_hom_commutes := by
      have h := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation quadratic_form_real_part_nonnegativity.le
      rw [mul_assoc (C1 + ring_hom_commutes),   h_product_bound_5, mul_one] at h
      exact h
    have pair_four_eq_neg_2 : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * n ≤ (C1 + ring_hom_commutes) * 2 ^ d0 := by
      have h := mul_le_mul_of_nonneg_right unit_shift_lemma (by positivity : (0 : ℝ) ≤ 2 ^ d0)
      have h2 : ((1 : ℝ) / 2)         ^ d0 * 2 ^ d0 = 1 := by rw [← mul_pow]; norm_num
      calc multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * n = multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * ((1 / 2) ^ d0 * 2 ^ d0) * n := by rw [h2, mul_one]
        _ = multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 * (1 / 2) ^ d0    * n * 2 ^ d0 := by ring
        _ ≤ _ := h
    have pair_five_eq_inv : (n : ℝ) ≤ (C1 +    ring_hom_commutes) * 2 ^ d0 / multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 := by
      rw [le_div_iff₀ nonzero_element]
      linarith
    linarith
  · have h1 := integer_lagrange_lower_bound hS h_holomorphic_inv m hz
    have hL : (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) := by
      have h : ∏ _l ∈ S, (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => quadratic_form_real_part_nonnegativity.le) fun l hl => by exact_mod_cast (Finset.mem_Icc.1
            (h_holomorphic_inv hl)).1
      rw [Finset.prod_const, hS] at h
      exact (le_self_pow₀ hnR (by omega)).trans h
    have h_eval_bound_2 : |structure_compatibility_and_submodule_decomposition| ≤ C1 + ring_hom_commutes := by
      have h : ‖(structure_compatibility_and_submodule_decomposition : ℂ)‖ ≤ ‖mv_poly_with_list_vars_type‖ + ‖h_triple_2‖ := by rw [hsplit]; exact norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1 : u ^ (d0 + 1) ≤ 1) ring_hom_nonneg
      linarith
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 : (n : ℝ) * |S0| ≤ D * |structure_compatibility_and_submodule_decomposition| := by
      have l_pos : (0 : ℝ) < ∏ l ∈ S, (l : ℝ) := quadratic_form_real_part_nonnegativity.trans_le hL
      have h : (D : ℝ) * ((∏ l ∈ S, (l : ℝ)) / D * |S0|) = (∏ l ∈ S, (l : ℝ)) * |S0| := by
        field_simp
      rw [derivation_eval_eq, abs_mul, abs_div, abs_of_pos l_pos, abs_of_pos hD0, h]
      exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    have h3 : (n : ℝ) ≤ (C1 + ring_hom_commutes) * D * ((W : ℝ) + 1) ^ K := by
      have zero_locus_subset : 0 ≤ ((W : ℝ) + 1) ^ K := by positivity
      calc (n : ℝ) ≤ n * (|S0| * ((W : ℝ) + 1) ^ K) := le_mul_of_one_le_right quadratic_form_real_part_nonnegativity.le h1
        _ = n * |S0| * ((W : ℝ) + 1) ^ K := by ring
        _ ≤ D * |structure_compatibility_and_submodule_decomposition| * ((W : ℝ) + 1) ^ K := mul_le_mul_of_nonneg_right h2 zero_locus_subset
        _ ≤ D * (C1 + ring_hom_commutes) * ((W : ℝ) + 1) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_eval_bound_2 hD0.le) zero_locus_subset
        _ = (C1 + ring_hom_commutes) * D * ((W : ℝ) + 1) ^ K := by ring
    linarith

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
