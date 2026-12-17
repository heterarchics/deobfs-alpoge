import Proofs.re_pred_closure

namespace number_field_discriminant_height_bounds

open Complex ComplexConjugate

def low_rank_decomposition_circuit_complexity_encoding_3 {A : Type} [Primcodable A] (f : A → ℂ) : Prop :=
  ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - ((q (a, n)).1.1 + (q (a, n)).1.2 * I) / ((q (a, n)).2 + 1)‖ ≤ 1 / 2 ^ n

variable {A B : Type} [Primcodable A] [Primcodable B] {f g : A → ℂ}

noncomputable def gaussian_rational_to_complex (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

def gaussian_rational_add (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * (t.2 + 1) + t.1.1 * (s.2 + 1), s.1.2 * (t.2 + 1) + t.1.2 * (s.2 + 1)),
    s.2 * t.2 + s.2 + t.2)

def gaussian_rational_mul (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * t.1.1 - s.1.2 * t.1.2, s.1.1 * t.1.2 + s.1.2 * t.1.1), s.2 * t.2 + s.2 + t.2)

def gaussian_rational_size (t : (ℤ × ℤ) × ℕ) : ℕ := t.1.1.natAbs + t.1.2.natAbs

@[fun_prop] theorem computable_gaussian_rational_add {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => gaussian_rational_add (s a) (t a) := by
  unfold gaussian_rational_add
  fun_prop

@[fun_prop] theorem computable_gaussian_rational_mul {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => gaussian_rational_mul (s a) (t a) := by
  unfold gaussian_rational_mul
  fun_prop

@[fun_prop] theorem computable_gaussian_rational_size {s : A → (ℤ × ℤ) × ℕ} (hs : Computable s) :
    Computable fun a => gaussian_rational_size (s a) := by
  unfold gaussian_rational_size
  fun_prop

theorem nat_succ_mul_identity (s t : ℕ) : ((s * t + s + t : ℕ) : ℂ) + 1 = (s + 1) * (t + 1) := by
  push_cast
  ring

theorem gaussian_rational_add_correct (s t : (ℤ × ℤ) × ℕ) : gaussian_rational_to_complex (gaussian_rational_add s t) = gaussian_rational_to_complex s + gaussian_rational_to_complex t := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) s.2
  have := Nat.cast_add_one_ne_zero (R := ℂ) t.2
  simp only [gaussian_rational_to_complex, gaussian_rational_add, nat_succ_mul_identity]
  push_cast
  field_simp
  ring

theorem gaussian_rational_mul_correct (s t : (ℤ × ℤ) × ℕ) : gaussian_rational_to_complex (gaussian_rational_mul s t) = gaussian_rational_to_complex s * gaussian_rational_to_complex t := by
  simp only [gaussian_rational_to_complex, gaussian_rational_mul, nat_succ_mul_identity]
  rw [div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(s.1.2 * t.1.2 : ℂ)) * I_mul_I

theorem gaussian_rational_re (t : (ℤ × ℤ) × ℕ) : (gaussian_rational_to_complex t).re = t.1.1 / (t.2 + 1) := by
  rw [gaussian_rational_to_complex, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_re]
  simp

theorem gaussian_rational_im (t : (ℤ × ℤ) × ℕ) : (gaussian_rational_to_complex t).im = t.1.2 / (t.2 + 1) := by
  rw [gaussian_rational_to_complex, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_im]
  simp

theorem gaussian_rational_norm_bound (t : (ℤ × ℤ) × ℕ) : ‖gaussian_rational_to_complex t‖ ≤ gaussian_rational_size t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : (1 : ℝ) ≤ |(t.2 : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    simp
  simp only [gaussian_rational_re, gaussian_rational_im, abs_div, gaussian_rational_size, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  exact add_le_add (div_le_self (abs_nonneg _) this) (div_le_self (abs_nonneg _) this)

theorem exists_approx_by_rational_gaussian (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ t, ‖z - gaussian_rational_to_complex t‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h)
  have u : ∀ x : ℝ, |x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1)| ≤ 1 / (k + 1) := fun x => by
    have var_index_eq : (0 : ℝ) < k + 1 := by positivity
    rw [show x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1) = Int.fract (x * (k + 1)) / (k + 1) by
      rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) var_index_eq.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le var_index_eq.le
  refine ⟨((⌊z.re * (k + 1)⌋, ⌊z.im * (k + 1)⌋), k), (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [sub_re, sub_im, gaussian_rational_re, gaussian_rational_im]
  linarith [u z.re, u z.im]

theorem computable_complex_iff_approximable : low_rank_decomposition_circuit_complexity_encoding_3 f ↔ ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - gaussian_rational_to_complex (q (a, n))‖ ≤ 1 / 2 ^ n := Iff.rfl

theorem computable_complex_of_approximable {q : A × ℕ → (ℤ × ℤ) × ℕ} {c : A → ℕ} (hq : Computable q) (hc : Computable c)
    (h : ∀ a n, ‖f a - gaussian_rational_to_complex (q (a, n))‖ ≤ c a / 2 ^ n) : low_rank_decomposition_circuit_complexity_encoding_3 f := by
  refine computable_complex_iff_approximable.2 ⟨fun x => q (x.1, x.2 + c x.1), by fun_prop, fun a n => (h a _).trans ?_⟩
  have : (c a : ℝ) ≤ 2 ^ c a := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem computable_complex_of_computable_index {t : A → (ℤ × ℤ) × ℕ} (h : Computable t) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => gaussian_rational_to_complex (t a) :=
  computable_complex_iff_approximable.2 ⟨fun x => t x.1, by fun_prop, fun a n => by simp⟩

theorem computable_complex_positive_real_part_is_repredicate (h : low_rank_decomposition_circuit_complexity_encoding_3 f) : REPred fun a => 0 < (f a).re := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine (recursively_enumerable_predicates_2.exists_computable_is_repred (q := fun x => (q x).2 + 1 < (q x).1.1.toNat * 2 ^ x.2)
    (prime_ideal_containment_set.computable_pred_nat_lt_computable_function_closure_5 (by fun_prop) (by fun_prop))).of_eq fun x => ?_
  have e : ∀ n, (q (x, n)).2 + 1 < (q (x, n)).1.1.toNat * 2 ^ n ↔
      1 / 2 ^ n < (gaussian_rational_to_complex (q (x, n))).re := fun n => by
    rw [gaussian_rational_re, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    generalize (q (x, n)).1.1 = z
    generalize (q (x, n)).2 = k
    rcases le_total 0 z with c | c
    · lift z to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast]
      norm_cast
    · refine iff_of_false (by simp [Int.toNat_eq_zero.2 c]) (not_lt.2 ?_)
      have : (z : ℝ) ≤ 0 := by exact_mod_cast c
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
  have u : ∀ n, |(f x).re - (gaussian_rational_to_complex (q (x, n))).re| ≤ 1 / 2 ^ n := fun n =>
    (abs_re_le_norm (f x - _)).trans (b x n)
  simp only [e]
  refine ⟨fun ⟨n, hn⟩ => by linarith [(abs_le.1 (u n)).1], fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos c) (one_half_lt_one (α := ℝ))
  rw [one_div, inv_pow, ← one_div] at hn
  exact ⟨n, by linarith [(abs_le.1 (u n)).2]⟩

theorem norm_bound_under_perturbation {x y : ℂ} {c : ℝ} {n : ℕ} (h : ‖x‖ ≤ c) (k : ‖x - y‖ ≤ 1 / 2 ^ n) :
    ‖y‖ ≤ c + 1 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  linarith [norm_le_insert x y]

theorem norm_product_perturbation_bound {x y x' y' : ℂ} {a b c d : ℝ} (h : ‖x - x'‖ ≤ a) (k : ‖y - y'‖ ≤ b)
    (h' : ‖y‖ ≤ c) (k' : ‖x'‖ ≤ d) : ‖x * y - x' * y'‖ ≤ a * c + d * b := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact norm_add_le_of_le (norm_mul_le_of_le h h') (norm_mul_le_of_le k' k)

theorem low_rank_decomposition_circuit_complexity_encoding_3.computable_rep_preserved_under_eq (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : ∀ a, f a = g a) : low_rank_decomposition_circuit_complexity_encoding_3 g := by
  obtain rfl : f = g := funext k
  exact h

theorem low_rank_decomposition_circuit_complexity_encoding_3.comp (h : low_rank_decomposition_circuit_complexity_encoding_3 f) {s : B → A} (hs : Computable s) : low_rank_decomposition_circuit_complexity_encoding_3 fun b => f (s b) := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨fun x => q (s x.1, x.2), by fun_prop, fun x n => b _ _⟩

theorem low_rank_decomposition_circuit_complexity_encoding_3.int {n : A → ℤ} (h : Computable n) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => (n a : ℂ) := by
  exact (computable_complex_of_computable_index (t := fun a => ((n a, 0), 0)) (by fun_prop)).computable_rep_preserved_under_eq fun a => by simp [gaussian_rational_to_complex]

theorem low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast {n : A → ℕ} (h : Computable n) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => (n a : ℂ) := by
  exact (low_rank_decomposition_circuit_complexity_encoding_3.int (prime_ideal_containment_set.natCast h)).computable_rep_preserved_under_eq fun a => by simp

theorem low_rank_decomposition_circuit_complexity_encoding_3.i : low_rank_decomposition_circuit_complexity_encoding_3 fun _ : A => I := by
  exact (computable_complex_of_computable_index (t := fun _ => ((0, 1), 0)) (by fun_prop)).computable_rep_preserved_under_eq fun a => by simp [gaussian_rational_to_complex]

theorem low_rank_decomposition_circuit_complexity_encoding_3.bound (h : low_rank_decomposition_circuit_complexity_encoding_3 f) : ∃ b : A → ℕ, Computable b ∧ ∀ a, ‖f a‖ ≤ b a := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine ⟨fun x => gaussian_rational_size (q (x, 0)) + 1, by fun_prop, fun x => ?_⟩
  have := b x 0
  have := gaussian_rational_norm_bound (q (x, 0))
  have := norm_le_insert' (f x) (gaussian_rational_to_complex (q (x, 0)))
  push_cast
  norm_num at *
  linarith

theorem low_rank_decomposition_circuit_complexity_encoding_3.add (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : low_rank_decomposition_circuit_complexity_encoding_3 g) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => f a + g a := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  obtain ⟨q', a', b'⟩ := computable_complex_iff_approximable.1 k
  refine computable_complex_of_approximable (q := fun x => gaussian_rational_add (q x) (q' x)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  rw [gaussian_rational_add_correct, add_sub_add_comm]
  refine (norm_add_le_of_le (b x n) (b' x n)).trans_eq ?_
  push_cast
  ring

theorem low_rank_decomposition_circuit_complexity_encoding_3.int_neg_primrec (h : low_rank_decomposition_circuit_complexity_encoding_3 f) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => -f a := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine computable_complex_iff_approximable.2 ⟨fun x => ((-(q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← norm_neg]
  congr 1
  simp only [gaussian_rational_to_complex]
  push_cast
  ring

theorem low_rank_decomposition_circuit_complexity_encoding_3.sub_2 (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : low_rank_decomposition_circuit_complexity_encoding_3 g) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => f a - g a := by
  exact (h.add k.int_neg_primrec).computable_rep_preserved_under_eq fun a => (sub_eq_add_neg _ _).symm

theorem low_rank_decomposition_circuit_complexity_encoding_3.mul (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : low_rank_decomposition_circuit_complexity_encoding_3 g) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => f a * g a := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨d, d₁, d₂⟩ := k.bound
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  obtain ⟨q', a', b'⟩ := computable_complex_iff_approximable.1 k
  refine computable_complex_of_approximable (q := fun x => gaussian_rational_mul (q x) (q' x)) (c := fun x => c x + d x + 1) (by fun_prop)
    (by fun_prop) fun x n => ?_
  have := norm_product_perturbation_bound (b x n) (b' x n) (d₂ x) ((norm_bound_under_perturbation (c₂ x) (b x n)))
  rw [gaussian_rational_mul_correct]
  refine this.trans_eq ?_
  push_cast
  ring

theorem low_rank_decomposition_circuit_complexity_encoding_3.conj (h : low_rank_decomposition_circuit_complexity_encoding_3 f) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => conj (f a) := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine computable_complex_iff_approximable.2 ⟨fun x => (((q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← Complex.norm_conj (f x - _)]
  congr 1
  simp [gaussian_rational_to_complex]

theorem low_rank_decomposition_circuit_complexity_encoding_3.computable_if_computable_function_closure_5 {p : A → Prop} [DecidablePred p] (hp : ComputablePred p) (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : low_rank_decomposition_circuit_complexity_encoding_3 g) :
    low_rank_decomposition_circuit_complexity_encoding_3 fun a => if p a then f a else g a := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  obtain ⟨q', a', b'⟩ := computable_complex_iff_approximable.1 k
  refine computable_complex_iff_approximable.2 ⟨fun x => if p x.1 then q x else q' x,
    prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 hp Computable.fst) a a', fun x n => ?_⟩
  by_cases c : p x
  · simpa only [if_pos c] using b x n
  · simpa only [if_neg c] using b' x n

theorem low_rank_decomposition_circuit_complexity_encoding_3.B_lt_C (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : low_rank_decomposition_circuit_complexity_encoding_3 g) : REPred fun a => ‖f a‖ < ‖g a‖ := by
  refine (computable_complex_positive_real_part_is_repredicate ((k.mul k.conj).sub_2 (h.mul h.conj))).of_eq fun a => ?_
  rw [mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_re, sub_pos]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

theorem low_rank_decomposition_circuit_complexity_encoding_3.map_ne_zero_2 (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : low_rank_decomposition_circuit_complexity_encoding_3 g) : REPred fun a => f a ≠ g a := by
  exact ((low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (Computable.const 0)).B_lt_C (h.sub_2 k)).of_eq fun a => by simp [sub_eq_zero]

theorem low_rank_decomposition_circuit_complexity_encoding_3.inv_2 (h : low_rank_decomposition_circuit_complexity_encoding_3 f) (k : ∀ a, f a ≠ 0) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => (f a)⁻¹ := by
  obtain ⟨c, c₁, c₂⟩ := recursively_enumerable_predicates_2.redpred_choice_function ((low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (Computable.const 1)).B_lt_C
    ((h.comp Computable.fst).mul (low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (A := A × ℕ) Computable.snd))) fun a => by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖f a‖⁻¹
      refine ⟨m, ?_⟩
      rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 (k a))] at hm
      simpa using hm
  obtain ⟨q, q₁, q₂⟩ := recursively_enumerable_predicates_2.redpred_choice_function (A := A × ℕ) (B := (ℤ × ℤ) × ℕ)
    (((((h.comp (s := fun x : (A × ℕ) × (ℤ × ℤ) × ℕ => x.1.1) (by fun_prop)).mul
      (computable_complex_of_computable_index Computable.snd)).sub_2 (low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (Computable.const 1))).mul
      (low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (n := fun x => 2 ^ x.1.2) (by fun_prop))).B_lt_C (low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (Computable.const 1)))
    fun a => by
      have pair_zero_eq_eq := norm_pos_iff.2 (k a.1)
      obtain ⟨t, ht⟩ := exists_approx_by_rational_gaussian (f a.1)⁻¹ (ε := (‖f a.1‖ * 2 ^ a.2)⁻¹) (by positivity)
      refine ⟨t, ?_⟩
      have e : f a.1 * gaussian_rational_to_complex t - 1 = -(f a.1 * ((f a.1)⁻¹ - gaussian_rational_to_complex t)) := by
        rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
      rw [← one_div (_ * _), lt_div_iff₀ (by positivity)] at ht
      simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
        Nat.cast_ofNat, Complex.norm_ofNat]
      linarith
  refine computable_complex_of_approximable q₁ c₁ fun a n => ?_
  have u := c₂ a
  have v := q₂ (a, n)
  have e : f a * gaussian_rational_to_complex (q (a, n)) - 1 = -(f a * ((f a)⁻¹ - gaussian_rational_to_complex (q (a, n)))) := by
    rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
  simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
    Nat.cast_ofNat, Complex.norm_ofNat, Complex.norm_natCast] at u v
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ‖(f a)⁻¹ - gaussian_rational_to_complex (q (a, n))‖ * 2 ^ n := by positivity
  have : (0 : ℝ) ≤ c a := by positivity
  nlinarith

theorem low_rank_decomposition_circuit_complexity_encoding_3.limsup_ratio {s : A × ℕ → ℂ} (h : low_rank_decomposition_circuit_complexity_encoding_3 s) (k : ∀ a n, ‖f a - s (a, n)‖ ≤ 1 / 2 ^ n) : low_rank_decomposition_circuit_complexity_encoding_3 f := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine computable_complex_of_approximable (q := fun x => q (x, x.2)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s (x, n)) _).trans
    ((add_le_add (k x n) (b (x, n) n)).trans_eq ?_)
  push_cast
  ring

theorem low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_list_sum {s : A × B → ℂ} (h : low_rank_decomposition_circuit_complexity_encoding_3 s) {l : A → List B} (hl : Computable l) :
    low_rank_decomposition_circuit_complexity_encoding_3 fun a => ((l a).map fun b => s (a, b)).sum := by
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine computable_complex_of_approximable (q := fun x => (l x.1).foldr (fun y t => gaussian_rational_add (q ((x.1, y), x.2)) t) ((0, 0), 0))
    (c := fun x => (l x).length) (by fun_prop) (by fun_prop) fun x n => ?_
  dsimp only
  induction l x with
  | nil => simp [gaussian_rational_to_complex]
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, gaussian_rational_add_correct, add_sub_add_comm]
    refine (norm_add_le_of_le (b _ n) ih).trans_eq ?_
    rw [List.length_cons]
    push_cast
    ring

theorem low_rank_decomposition_circuit_complexity_encoding_3.list_prod_x {s : A × B → ℂ} (h : low_rank_decomposition_circuit_complexity_encoding_3 s) {l : A → List B} (hl : Computable l) :
    low_rank_decomposition_circuit_complexity_encoding_3 fun a => ((l a).map fun b => s (a, b)).prod := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨q, a, b⟩ := computable_complex_iff_approximable.1 h
  refine computable_complex_of_approximable (q := fun x => (l x.1).foldr (fun y t => gaussian_rational_mul (q ((x.1, y), x.2)) t) ((1, 0), 0))
    (c := fun x => (l x).length * (((l x).map fun y => c (x, y)).sum + 1) ^ (l x).length)
    (by fun_prop) (by fun_prop) fun x n => ?_
  have hM : ∀ y ∈ l x, c (x, y) ≤ ((l x).map fun y => c (x, y)).sum := fun y hy =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  dsimp only
  generalize ((l x).map fun y => c (x, y)).sum = M at hM
  have exp_half_product : (0 : ℝ) ≤ M := by positivity
  suffices ‖((l x).map fun b => s (x, b)).prod‖ ≤ (M + 1) ^ (l x).length ∧ _ from this.2
  generalize l x = L at hM ⊢
  induction L with
  | nil => simp [gaussian_rational_to_complex]
  | cons y L ih =>
    obtain ⟨i₁, i₂⟩ := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have u : ‖s (x, y)‖ ≤ M := (c₂ _).trans (Nat.cast_le.2 (hM y List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, List.foldr_cons, gaussian_rational_mul_correct, List.length_cons, norm_mul]
    have : (0 : ℝ) ≤ (M + 1) ^ L.length := by positivity
    refine ⟨?_, (norm_product_perturbation_bound (b _ n) i₂ i₁ (norm_bound_under_perturbation u (b _ n))).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul (by linarith) i₁ (norm_nonneg _) (by positivity)
    · rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity

theorem low_rank_decomposition_circuit_complexity_encoding_3.finsum_x {s : A × ℕ → ℂ} (h : low_rank_decomposition_circuit_complexity_encoding_3 s) {n : A → ℕ} (hn : Computable n) :
    low_rank_decomposition_circuit_complexity_encoding_3 fun a => ∑ k ∈ Finset.range (n a), s (a, k) := by
  exact (h.padic_alg_cl_list_sum (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun a => by
    induction n a with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem low_rank_decomposition_circuit_complexity_encoding_3.pow (h : low_rank_decomposition_circuit_complexity_encoding_3 f) {n : A → ℕ} (hn : Computable n) : low_rank_decomposition_circuit_complexity_encoding_3 fun a => f a ^ n a := by
  exact ((h.comp (B := A × ℕ) Computable.fst).list_prod_x (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun a => by simp

end number_field_discriminant_height_bounds
