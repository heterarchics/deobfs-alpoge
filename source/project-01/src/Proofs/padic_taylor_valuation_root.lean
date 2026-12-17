import Proofs.valuation_order_extension

namespace number_field_discriminant_height_bounds.padic_valuation_properties

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] {w : Valuation L Γ}
  {g : L[X]} {z s u ε : L}

variable (w g z s) in
def bounded_integral_family_bilinear_form_shift_operator : Prop := ∀ i, w ((taylor z g).coeff (i + 1) * s ^ (i + 1)) < w (g.eval z)

theorem bounded_integral_family_bilinear_form_shift_operator.disjunction_bound_unification (h : bounded_integral_family_bilinear_form_shift_operator w g z s) (e0 : ε ≠ 0) (e1 : w ε ≤ 1) (hu : w (u - z) ≤ w (ε * s)) :
    w (g.eval u - g.eval z) < w (ε * g.eval z) := by
  rw [← taylor_eval_sub z, eval_eq_sum_range, Finset.sum_range_succ', taylor_coeff_zero, pow_zero,
    mul_one, add_sub_cancel_right]
  refine w.map_sum_lt (w.ne_zero_iff.2 (mul_ne_zero e0 (valuation_lt_implies_ne_zero (h 0)))) fun i _ => ?_
  rw [mul_comm ε (eval z g), pow_succ]
  refine (valuation_mul_mono le_rfl (valuation_mul_mono (two_pow_q_le_C (hu.trans (valuation_mul_le_of_le_one_padic_valuation_properties e1 s)) i) hu)).trans_lt ?_
  convert (valuation_mul_lt_iff_of_ne_zero e0).2 (h i) using 2
  ring

theorem bounded_integral_family_bilinear_form_shift_operator.shift (h : bounded_integral_family_bilinear_form_shift_operator w g z s) (hu : w (u - z) ≤ w s) : bounded_integral_family_bilinear_form_shift_operator w g u s := by
  intro i
  have e := h.disjunction_bound_unification one_ne_zero w.map_one.le (by rwa [one_mul])
  rw [one_mul] at e
  rw [w.map_eq_of_sub_lt e, ← sub_add_cancel u z, ← taylor_taylor, taylor_coeff, eval_eq_sum_range,
    Finset.sum_mul]
  refine w.map_sum_lt (w.ne_zero_iff.2 (valuation_lt_implies_ne_zero (h 0))) fun j _ => ?_
  rw [hasseDeriv_coeff, mul_assoc, mul_assoc]
  refine ((valuation_mul_le_of_le_one_padic_valuation_properties (absval_nat_le_self _ _) _).trans (valuation_mul_mono le_rfl (valuation_mul_mono (two_pow_q_le_C hu j) le_rfl))).trans_lt ?_
  rw [← pow_add]
  exact h (j + i)

variable (w) in
structure nesting_shrink_structure (s : L → L) : Prop where
  nest : ∀ a b, w (s b) ≤ w (s a) → w (b - a) ≤ w (s a)
  shrink : ∀ a (N : ℕ), N ≠ 0 → ∃ b, w (s b) < w (N * s a)

theorem nesting_shrink_structure.unit_vector_list {s : L → L} (hn : nesting_shrink_structure w s) {q : ℕ} (q0 : (q : L) ≠ 0) (field_extension_valuation_closure : w q < 1)
    (h1 : ∃ a, bounded_integral_family_bilinear_form_shift_operator w (derivative g) a (s a)) (h2 : ¬ ∃ a, bounded_integral_family_bilinear_form_shift_operator w g a (s a)) :
    ∃ a₀, ∀ a, w (s a) ≤ w (s a₀) → w (g.eval a) < w ((taylor a g).coeff 1 * (s a / q)) ∧
      ∀ i, w ((taylor a g).coeff (i + 1) * (s a / q) ^ i) ≤ w ((taylor a g).coeff 1) := by
  obtain ⟨a₁, h1⟩ := h1
  obtain ⟨a₀, h0⟩ := hn.shrink a₁ (g.natDegree.factorial * q)
    (mul_ne_zero (Nat.factorial_ne_zero _) (by rintro rfl; simp at q0))
  refine ⟨a₀, fun a ha => ?_⟩
  have h3 := ha.trans h0.le
  have h4 := h1.shift (hn.nest _ _ (h3.trans (valuation_mul_le_of_le_one_padic_valuation_properties (absval_nat_le_self _ _) _)))
  obtain ⟨b, hb⟩ := hn.shrink a 1 one_ne_zero
  have h5 := mt (Exists.intro a) h2
  obtain ⟨t, ht⟩ : ∃ t, s a = t * q := ⟨s a / q, (div_mul_cancel₀ _ q0).symm⟩
  rw [ht] at h3 h5 hb ⊢
  rw [mul_div_cancel_right₀ _ q0]
  rw [Nat.cast_mul, mul_right_comm, mul_pow_two_le q0] at h3
  have hd : taylor a (derivative g) = derivative (taylor a g) := by
    simp [taylor_apply, derivative_comp]
  have reduction_coordinate_height_dichotomy : ∀ i, w ((taylor a g).coeff (i + 1) * t ^ i) ≤ w ((taylor a g).coeff 1) := by
    rintro (_ | i)
    · simp
    rcases lt_or_ge g.natDegree (i + 1 + 1) with l | l
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]; simp
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.succ_pos _) l
    have h7 := h4 i
    rw [hd, coeff_derivative, ← taylor_coeff_one] at h7
    have z_sub_x_ne_zero := h3.trans (valuation_mul_le_of_le_one_padic_valuation_properties (absval_nat_le_self _ _) _)
    rw [hm, Nat.cast_mul, mul_comm _ (m : L), mul_assoc] at h3
    rw [pow_succ]
    refine (valuation_mul_mono le_rfl (valuation_mul_mono (two_pow_q_le_C z_sub_x_ne_zero i) (h3.trans (valuation_mul_le_of_le_one_padic_valuation_properties (absval_nat_le_self _ _) _)))).trans ?_
    convert h7.le using 2
    push_cast; ring
  refine ⟨?_, reduction_coordinate_height_dichotomy⟩
  obtain ⟨i, hi⟩ := not_forall.1 h5
  refine (not_lt.1 hi).trans_lt (LE.le.trans_lt ?_ (valuation_mul_lt_of_lt_one field_extension_valuation_closure (mul_ne_zero
    (taylor_coeff_one a g ▸ valuation_lt_implies_ne_zero (h4 0)) (left_ne_zero_of_mul (right_ne_zero_of_mul (valuation_lt_implies_ne_zero hb))))))
  convert (valuation_mul_le_of_le_one_padic_valuation_properties (valuation_nat_pow_le_one w q i) _).trans (valuation_mul_mono (reduction_coordinate_height_dichotomy i) (le_refl (w (t * q)))) using 2 <;> ring

end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u : Valuation k Γ} {s : k → k} {g : k[X]}
  (h : henselian_valuation_ring p O)
  (he : ∀ c d, u c < u d ↔ O.valuation (algebraMap k K c) < O.valuation (algebraMap k K d))
include h he

omit hp in
theorem aeval_valuation_bound_padic_valuation_properties {a t : k} {N : ℕ} (hN : N ≠ 0) (h1 : bounded_integral_family_bilinear_form_shift_operator u g a t) (h2 : u (s a) < u (N * t))
    {z : K} (hz : ∀ a, v (z - ι a) ≤ v (ι (s a))) :
    v (aeval z g - ι (g.eval a)) < v (N * ι (g.eval a)) := by
  have h3 : bounded_integral_family_bilinear_form_shift_operator v (g.map ι) (ι a) (ι t) := fun i => by
    rw [← map_taylor, coeff_map, eval_map_apply, ← map_pow, ← map_mul, ← he]
    exact h1 i
  have := h3.disjunction_bound_unification (small_int_nonzero_mod_p h hN) (absval_nat_le_self _ _) ((hz a).trans (by
    rw [← map_natCast ι, ← map_mul, ← not_lt, ← he]; exact h2.not_gt))
  rwa [eval_map_algebraMap, eval_map_apply] at this

theorem hensel_root_existence_padic_valuation_properties (hn : nesting_shrink_structure u s) (g_at_base : g ≠ 0) (h1 : ∃ a, bounded_integral_family_bilinear_form_shift_operator u (derivative g) a (s a))
    (h2 : ¬ ∃ a, bounded_integral_family_bilinear_form_shift_operator u g a (s a)) : ∃ b : K, aeval b g = 0 ∧ ∀ a, v (b - ι a) ≤ v (ι (s a)) := by
  classical
  have le : ∀ {c d}, u c ≤ u d → v (ι c) ≤ v (ι d) := fun h => by rwa [← not_lt, ← he, not_lt]
  obtain ⟨a₀, H⟩ := hn.unit_vector_list (q := p) (fun e => p_ne_zero_padic_valuation_properties h (by rw [← map_natCast ι, e, map_zero]))
    (by rw [← u.map_one, he, map_natCast, map_one, map_one]; exact valuation_of_p_lt_one_padic_valuation_properties h) h1 h2
  by_contra h3
  simp only [not_exists, not_and, not_forall] at h3
  have := Nonempty.intro a₀
  choose! A hA using h3
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image (insert a₀ ((g.aroots K).toFinset.image A))
    (fun a => u (s a)) (Finset.insert_nonempty _ _)
  obtain ⟨H1, H2⟩ := H a (ha _ (Finset.mem_insert_self _ _))
  obtain ⟨b, box_power, box_scalar_multiple⟩ := coeff_val_strict_bound h (a := ι a) (g := g.map ι) (s := ι (s a / p))
    (by rwa [← map_taylor, coeff_map, eval_map_apply, ← map_mul, ← he]) fun i => by
      rw [← map_taylor, coeff_map, coeff_map, ← map_pow, ← map_mul]
      exact le (H2 i)
  rw [eval_map_algebraMap] at box_scalar_multiple
  have card_le_two_pow_threshold := field_sum_sq_bound h box_power
  rw [map_div₀ ι, map_natCast, mul_div_cancel₀ _ (p_ne_zero_padic_valuation_properties h)] at card_le_two_pow_threshold
  have complex_expression_le_bound := ha (A b) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨g_at_base, box_scalar_multiple⟩))))
  have := (v).map_add_le (card_le_two_pow_threshold.trans (le complex_expression_le_bound)) (le (hn.nest _ _ complex_expression_le_bound))
  rw [map_sub, sub_add_sub_cancel] at this
  exact hA b box_scalar_multiple this

end

variable (h : henselian_valuation_ring p O) (h' : henselian_valuation_ring p O')
  (hs : ∀ c : k, equiv_valuation_padic_valuation_properties (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], equiv_valuation_padic_valuation_properties (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : tarski_check_condition O') [Countable k]
include h h' hs hmax hr

theorem index_type_constructor (x : K) : ∃ x' : K', ∀ g : k[X], equiv_valuation_padic_valuation_properties (aeval x g) (aeval x' g) := by
  classical
  by_cases hx : ∃ a, x = ι a
  · obtain ⟨a, rfl⟩ := hx
    exact ⟨ι' a, fun g => by simpa only [aeval_algebraMap_apply] using hs _⟩
  by_cases h1 : ∃ a, ∀ c, v (x - ι a) ≠ v (ι c)
  · obtain ⟨a, h1⟩ := h1
    obtain ⟨y', hy⟩ := valuation_polynomial_evaluation_preservation h h' hs hmax hr h1
    exact ⟨y' + ι' a, fun g => by
      have := hy (g.comp (X + C a))
      simp only [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel] at this
      exact this⟩
  push Not at hx h1
  choose s e using h1
  have s0 : ∀ a, ι (s a) ≠ 0 := fun a e0 => hx a (by simpa [e0, sub_eq_zero] using e a)
  have hn : nesting_shrink_structure ((v).comap ι) s := by
    constructor
    · intro a b h1
      have := (v).map_sub_le (e a).le ((e b).trans_le h1)
      rwa [sub_sub_sub_cancel_left, ← map_sub] at this
    · intro a N hN
      obtain ⟨c, hc⟩ := approx h hN (a := (x - ι a) / ι (s a))
        (by rw [map_div₀, e, div_self ((v).ne_zero_iff.2 (s0 a))])
      refine ⟨a + c * s a, (e _).symm.trans_lt ?_⟩
      rw [← valuation_mul_lt_iff_of_ne_zero (s0 a), sub_mul, div_mul_cancel₀ _ (s0 a), sub_sub] at hc
      simpa only [Valuation.comap_apply, map_add ι, map_mul ι, map_natCast] using hc
  have he : ∀ c d, (v).comap ι c < (v).comap ι d ↔ v (ι c) < v (ι d) := fun _ _ => Iff.rfl
  have coroot_commutes_with_other_e : ∀ c d, (v).comap ι c < (v).comap ι d ↔ _ := valuation_lt_iff_embedding h h' hs
  have sum_is_type_fn : ∀ {g : k[X]} {z : K} {z' : K'}, (g ≠ 0 → ∃ a, bounded_integral_family_bilinear_form_shift_operator ((v).comap ι) g a (s a)) →
      (∀ a, v (z - ι a) ≤ v (ι (s a))) → (∀ a, v' (z' - ι' a) ≤ v' (ι' (s a))) →
      equiv_valuation_padic_valuation_properties (aeval z g) (aeval z' g) := by
    intro g z z' hg hz hz'
    rcases eq_or_ne g 0 with rfl | g_at_base
    · simpa using equiv_valuation_zero
    obtain ⟨a, ha⟩ := hg g_at_base
    refine equiv_valuation_approximation h h' fun N hN => ?_
    have N2 := pow_ne_zero 2 hN
    obtain ⟨b, hb⟩ := hn.shrink a _ N2
    have h2 := ha.shift (hn.nest _ _ (hb.le.trans (valuation_mul_le_of_le_one_padic_valuation_properties (absval_nat_le_self _ _) _)))
    simp only [← Nat.cast_pow]
    exact ⟨_, _, hs _, aeval_valuation_bound_padic_valuation_properties h he N2 h2 hb hz, aeval_valuation_bound_padic_valuation_properties h' coroot_commutes_with_other_e N2 h2 hb hz'⟩
  have all : ∀ (n : ℕ) (g : k[X]), g.natDegree = n → g ≠ 0 → ∃ a, bounded_integral_family_bilinear_form_shift_operator ((v).comap ι) g a (s a) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih
    rintro g rfl g_at_base
    by_cases d0 : g.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero d0] at g_at_base ⊢
      exact ⟨0, fun i => by simpa [zero_lt_iff] using g_at_base⟩
    have := h.char
    have := (ι).charZero
    have h1 := ih _ (natDegree_derivative_lt d0) _ rfl
      (mt natDegree_eq_zero_of_derivative_eq_zero d0)
    by_contra h2
    obtain ⟨b, box_power, box_scalar_multiple⟩ := hensel_root_existence_padic_valuation_properties h he hn g_at_base h1 h2
    obtain ⟨b', b_ge_one, padic_valuation_prop⟩ := hensel_root_existence_padic_valuation_properties h' coroot_commutes_with_other_e hn g_at_base h1 h2
    obtain ⟨a, rfl⟩ := hmax b b' ⟨g, g_at_base, box_power⟩ fun q => by
      rw [← EuclideanDomain.div_add_mod q g, map_add, map_add, map_mul, map_mul, box_power, b_ge_one, zero_mul,
        zero_mul, zero_add, zero_add]
      exact sum_is_type_fn (ih _ (natDegree_mod_lt q d0) _ rfl) box_scalar_multiple padic_valuation_prop
    obtain ⟨c, hc⟩ := hn.shrink a 1 one_ne_zero
    have := (v).map_sub_le (e c).le (box_scalar_multiple c)
    rw [sub_sub_sub_cancel_right, e] at this
    rw [Nat.cast_one, one_mul] at hc
    exact hc.not_ge this
  obtain ⟨x', H⟩ := truncated_pattern_sum hr (I := k) (fun a => X - C (ι' a)) (fun a => C (ι' (s a) / p))
    (fun _ => 1) (fun _ => 1) fun S => by
      obtain ⟨a, -, ha⟩ := Finset.exists_min_image (insert 0 S) (fun a => (v).comap ι (s a))
        (Finset.insert_nonempty _ _)
      refine ⟨ι' a, fun i hi => ⟨?_, _, pow_one _⟩⟩
      rw [eval_sub, eval_X, eval_C, eval_C, ← map_sub]
      refine ((top_le_preimage_iff_mem h h' hs _ _).1 (hn.nest _ _ (ha i (Finset.mem_insert_of_mem hi)))).trans_lt ?_
      have := valuation_of_p_mul_b_lt_v_b h' (div_ne_zero (mt (hs _).1.2 (s0 i)) (p_ne_zero_padic_valuation_properties h'))
      rwa [mul_div_cancel₀ _ (p_ne_zero_padic_valuation_properties h')] at this
  refine ⟨x', fun g => sum_is_type_fn (all _ g rfl) (fun a => (e a).le) fun a => ?_⟩
  have := field_sum_sq_bound h' (H a).1
  rwa [eval_sub, eval_X, eval_C, eval_C, mul_div_cancel₀ _ (p_ne_zero_padic_valuation_properties h')] at this

end number_field_discriminant_height_bounds.padic_valuation_properties
