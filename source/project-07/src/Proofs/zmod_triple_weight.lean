module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open Complex Finset Matrix Real

namespace modular_character_sum

def zmod3_to_int (a : ZMod 3) : ℤ := ![0, 1, -1] a

def zmod3_triple_weight (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then zmod3_to_int (u 0 - u 1) else 0

def zmod8_to_int_a (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def zmod8_to_int_b (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def zmod8_to_int_c (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def zmod8_to_zmod16 (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def zmod8_triple_product (a b c : ZMod 8) : ℤ :=
  zmod8_to_int_a a * if c = 0 ∨ c = 4 then zmod8_to_int_c c else zmod8_to_int_b a * zmod8_to_int_b b * zmod8_to_int_c c

def zmod8_triple_weight (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      zmod8_to_zmod16 (w 0) + zmod8_to_zmod16 (w 1) + zmod8_to_zmod16 (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then zmod8_triple_product (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then zmod8_triple_product (w 1) (w 2) (w 0) else zmod8_triple_product (w 2) (w 0) (w 1)
  else 0

def combined_mod3_mod8_product (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  zmod3_triple_weight (fun i => (v i : ZMod 3)) * zmod8_triple_weight n (fun i => (v i : ZMod 8))

def basic_open_set (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def index_permutation_modular_character_sum : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def mod8_offset_vector : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def index_selection_matrix (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def mod8_sign_factor (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def global_sign_factor (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem fin3_vec_cons_eq_id {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem mod3_character_squared (a b c : ZMod 3) :
    zmod3_triple_weight ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem mod8_character_squared {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    zmod8_triple_weight n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      zmod8_to_zmod16 a + zmod8_to_zmod16 b + zmod8_to_zmod16 c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem lift_mod8_square_to_mod16 (r : ZMod 16) : zmod8_to_zmod16 (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem int_square_mod16_via_mod8 (z : ℤ) : zmod8_to_zmod16 (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, lift_mod8_square_to_mod16]; push_cast; rfl

theorem mod8_character_double_decomposition {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * zmod8_triple_weight n ![a, b, c] = ∑ j, mod8_sign_factor n j * ∏ i, basic_open_set (index_selection_matrix n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mod8_character_permuted_decomposition {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, mod8_sign_factor n j * ∏ i, basic_open_set (index_permutation_modular_character_sum (index_selection_matrix n j i)) (![a, b, c] i) =
      2 * global_sign_factor n * zmod8_triple_weight n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mod8_sum_shift_invariance (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), basic_open_set c a) -
        basic_open_set (index_permutation_modular_character_sum c) x * ∑ a ∈ univ.filter (fun a => s * mod8_offset_vector c * a = k + 4), basic_open_set c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), basic_open_set c a) -
        basic_open_set (index_permutation_modular_character_sum c) x * ∑ a ∈ univ.filter (fun a => s * mod8_offset_vector c * a = k), basic_open_set c a := by
  revert c s x k; decide +kernel

theorem mod3_sum_shift_invariance (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        zmod3_triple_weight ![u.1, u.2.1, u.2.2]) - zmod3_triple_weight ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          zmod3_triple_weight ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        zmod3_triple_weight ![u.1, u.2.1, u.2.2]) - zmod3_triple_weight ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          zmod3_triple_weight ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem fin24_crt_injective : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem period_24 (n : ℕ) (v w : Fin 3 → ℤ) : combined_mod3_mod8_product n (v + 24 • w) = combined_mod3_mod8_product n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have z_sub_x_ne_zero : (24 : ZMod 8) = 0 := by decide
  simp [combined_mod3_mod8_product, h3, z_sub_x_ne_zero]

theorem squared_formula {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    combined_mod3_mod8_product n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have eval_rename_sum_inr_eq_aeval_map : zmod3_triple_weight (fun i => (v i : ZMod 3)) ^ 2 = _ := mod3_character_squared (v 0) (v 1) (v 2)
  have opaque_ten_hypothesis_implication_chain : zmod8_triple_weight n (fun i => (v i : ZMod 8)) ^ 2 = _ := mod8_character_squared hn (v 0) (v 1) (v 2)
  have choice_I2_lower_bound := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have choice_alpha_exponential_bound := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have choice_lower_bound := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have choice_K_times_bound_choice_cardinality_bounds_2 := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2
  rw [combined_mod3_mod8_product, mul_pow, eval_rename_sum_inr_eq_aeval_map, opaque_ten_hypothesis_implication_chain, int_square_mod16_via_mod8, int_square_mod16_via_mod8, int_square_mod16_via_mod8]
  push_cast
  simp only [choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem std_add_char_group_by_fiber {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem std_add_char_sum_period4_vanishes (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h4 : (ZMod.stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
    rw [ZMod.stdAddChar_apply, show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num, ZMod.toCircle_intCast,
      show 2 * (π : ℂ) * I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h := Fintype.sum_equiv (Equiv.addRight (4 : ZMod 8))
    (fun k => (d (k + 4) : ℂ) * ZMod.stdAddChar (k + 4)) (fun k => (d k : ℂ) * ZMod.stdAddChar k)
    (fun _ => by simp only [Equiv.coe_addRight])
  simp only [hd, AddChar.map_add_eq_mul, h4, mul_neg, mul_one, sum_neg_distrib] at h
  linear_combination -h / 2

theorem std_add_char_sum_constant_vanishes (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem fiber_diff_equality_implies_char_sum_equality {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, std_add_char_group_by_fiber f e, std_add_char_group_by_fiber f' e', mul_sum, ← sum_sub_distrib]
  convert std_add_char_sum_period4_vanishes (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem fiber_diff_equality_implies_char_sum_equality_mod3 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, std_add_char_group_by_fiber f e, std_add_char_group_by_fiber f' e', mul_sum, ← sum_sub_distrib]
  convert std_add_char_sum_constant_vanishes (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem fin3_arrow_sum_reindex {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => fin3_vec_cons_eq_id u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (fin3_vec_cons_eq_id u).symm

noncomputable def zmod3_twisted_character_sum (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (zmod3_triple_weight u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem zmod3_dot_product_factorization (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (zmod3_triple_weight u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      zmod3_triple_weight x * zmod3_twisted_character_sum t := by
  have key := fiber_diff_equality_implies_char_sum_equality_mod3 (fun u : ZMod 3 × ZMod 3 × ZMod 3 => zmod3_triple_weight ![u.1, u.2.1, u.2.2])
    (fun u => zmod3_triple_weight ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (zmod3_triple_weight ![x 0, x 1, x 2])
    (mod3_sum_shift_invariance t (x 0) (x 1) (x 2) ht)
  rw [fin3_vec_cons_eq_id] at key
  rw [zmod3_twisted_character_sum, fin3_arrow_sum_reindex, fin3_arrow_sum_reindex]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def zmod8_twisted_character_sum (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (basic_open_set c a : ℂ) * ZMod.stdAddChar (s * mod8_offset_vector c * a)

theorem zmod8_dot_product_factorization (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (basic_open_set c a : ℂ) * ZMod.stdAddChar (s * x * a) = basic_open_set (index_permutation_modular_character_sum c) x * zmod8_twisted_character_sum c s :=
  fiber_diff_equality_implies_char_sum_equality (basic_open_set c) (basic_open_set c) (fun a => s * x * a) (fun a => s * mod8_offset_vector c * a)
    (basic_open_set (index_permutation_modular_character_sum c) x) (mod8_sum_shift_invariance c s x hs)

theorem product_character_sum_separates (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem product_independent_of_j {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, zmod8_twisted_character_sum (index_selection_matrix n j i) s = ∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [index_selection_matrix, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem character_sum_closed_form {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (zmod8_triple_weight n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      zmod8_triple_weight n x * (global_sign_factor n * ∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (zmod8_triple_weight n w : ℂ) =
      ∑ j, (mod8_sign_factor n j : ℂ) / 2 * ∏ i, (basic_open_set (index_selection_matrix n j i) (w i) : ℂ) := by
    intro w
    have h := mod8_character_double_decomposition hn (w 0) (w 1) (w 2)
    rw [fin3_vec_cons_eq_id] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (mod8_sign_factor n j : ℂ) / 2 * ∏ i, (basic_open_set (index_selection_matrix n j i) (w i) : ℂ) =
        (∑ j, (mod8_sign_factor n j : ℂ) * ∏ i, (basic_open_set (index_selection_matrix n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (basic_open_set (index_selection_matrix n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (basic_open_set (index_permutation_modular_character_sum (index_selection_matrix n j i)) (x i) : ℂ)) * ∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) s := by
    intro j
    rw [product_character_sum_separates]
    simp only [zmod8_dot_product_factorization _ s hs]
    rw [prod_mul_distrib, product_independent_of_j hn]
  have h := mod8_character_permuted_decomposition hn (x 0) (x 1) (x 2)
  rw [fin3_vec_cons_eq_id] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (zmod8_triple_weight n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (mod8_sign_factor n j : ℂ) / 2 *
          ((∏ i, (basic_open_set (index_selection_matrix n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (mod8_sign_factor n j : ℂ) / 2 * ((∏ i, (basic_open_set (index_permutation_modular_character_sum (index_selection_matrix n j i)) (x i) : ℂ)) *
          ∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (mod8_sign_factor n j : ℂ) * ∏ i, (basic_open_set (index_permutation_modular_character_sum (index_selection_matrix n j i)) (x i) : ℂ)) *
          (∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = zmod8_triple_weight n x * (global_sign_factor n * ∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) s) := by
        rw [h']
        ring

theorem exp_factorization_via_std_add_char (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def reduce_mod_3_and_8 (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem reduce_mod_3_and_8_bijective : Function.Bijective reduce_mod_3_and_8 := by
  refine (Fintype.bijective_iff_injective_and_card reduce_mod_3_and_8).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact fin24_crt_injective (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem dft_eigenvalue_for_coprime_t {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (combined_mod3_mod8_product n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * combined_mod3_mod8_product n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have z_sub_x_ne_zero : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨zmod3_twisted_character_sum t * (global_sign_factor n * ∏ i, zmod8_twisted_character_sum (index_selection_matrix n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (combined_mod3_mod8_product n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((zmod3_triple_weight (reduce_mod_3_and_8 y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (reduce_mod_3_and_8 y).1))) *
        ((zmod8_triple_weight n (reduce_mod_3_and_8 y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (reduce_mod_3_and_8 y).2))) := by
    intro y
    rw [exp_factorization_via_std_add_char]
    simp only [combined_mod3_mod8_product, reduce_mod_3_and_8, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := reduce_mod_3_and_8_bijective.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((zmod3_triple_weight p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((zmod8_triple_weight n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, zmod3_dot_product_factorization _ h3, character_sum_closed_form hn _ z_sub_x_ne_zero]
  simp only [combined_mod3_mod8_product]
  push_cast
  ring

end modular_character_sum

open modular_character_sum in
theorem main_theorem_21 : modular_character_sum := fun _ hn =>
  ⟨combined_mod3_mod8_product _, squared_formula hn, period_24 _, dft_eigenvalue_for_coprime_t hn⟩

end valuation_height_bounds_4
