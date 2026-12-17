import Proofs.equiv_valuation_properties

namespace number_field_discriminant_height_bounds.padic_valuation_properties

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

theorem truncated_pattern_sum (hr : tarski_check_condition O) {I : Type} [Countable I] [Nonempty I] (g h : I → K[X]) (n : I → ℕ)
    (c : I → K) (H : ∀ S : Finset I, ∃ x, ∀ i ∈ S, v ((g i).eval x) < v ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) :
    ∃ x, ∀ i, v ((g i).eval x) < v ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨x, hx⟩ := hr (g ∘ e) (h ∘ e) (n ∘ e) (c ∘ e) fun m => (H ((Finset.range m).image e)).imp
    fun x hx i hi => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  exact ⟨x, he.forall.2 hx⟩

variable (h : henselian_valuation_ring p O) (h' : henselian_valuation_ring p O')
  (hs : ∀ c : k, equiv_valuation_padic_valuation_properties (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], equiv_valuation_padic_valuation_properties (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : tarski_check_condition O') [Countable k]
include h h' hs hmax hr

theorem shift_symmetric_diff_formula {y : K} (hy : ∀ c, v y ≠ v (ι c)) (h1 : v (ι 1) < v y) : ∃ y', equiv_valuation_padic_valuation_properties y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  classical
  have residual_vector := valuation_lt_implies_ne_zero h1
  choose d t d0 e using fun N : ℕ => equiv_family_existence h (Nat.add_one_ne_zero N) y
  obtain ⟨y', H⟩ := truncated_pattern_sum hr (I := k × ℕ) (fun i => if v (ι i.1) < v y then C (ι' i.1) else X)
    (fun i => if v (ι i.1) < v y then X else C (ι' i.1)) (fun i => i.2 + 1)
    (fun i => (d i.2 : K')⁻¹) fun S => by
      have M0 : ∏ i ∈ S, (i.2 + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.succ_ne_zero _
      obtain ⟨c, s, c0, e_operator_linear_combination⟩ := equiv_family_existence h M0 y
      obtain ⟨α, h_alpha_le_one, h_max_image_2⟩ := Finset.exists_max_image
        ((insert 1 (S.image Prod.fst)).filter fun c => v (ι c) < v y) (fun c => v (ι c))
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
      have α0 : ι α ≠ 0 := fun e => by
        simpa [e] using h_max_image_2 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
      obtain ⟨j, -, w, hw⟩ := valuation_decomposition_power h h' hs hmax M0 (α / (c * p))
      obtain ⟨b, hb⟩ : ∃ b, b = c * w ^ ∏ i ∈ S, (i.2 + 1) := ⟨_, rfl⟩
      have box_power : v (ι α) = v (p ^ (j + 1) * ι b) := by
        rw [map_div₀, map_div₀, div_eq_iff ((v).ne_zero_iff.2 (by
          simpa using ⟨small_int_nonzero_mod_p h c0, p_ne_zero_padic_valuation_properties h⟩)), ← map_mul] at hw
        rw [hw, hb]
        congr 1
        simp only [map_mul, map_pow, map_natCast]
        ring
      have box_scalar_multiple : v (ι α) < v (ι b) := by
        have := right_ne_zero_of_mul ((v).ne_zero_iff.1 (box_power ▸ (v).ne_zero_iff.2 α0))
        rw [box_power, pow_succ, mul_assoc]
        exact (valuation_mul_le_of_le_one_padic_valuation_properties (valuation_nat_pow_le_one _ _ _) _).trans_lt (valuation_of_p_mul_b_lt_v_b h this)
      have card_le_two_pow_threshold : v (ι b) < v y := by
        by_contra h2
        obtain ⟨i, hi⟩ := valuation_power_decomposition h (box_power ▸ (Finset.mem_filter.1 h_alpha_le_one).2.le) (not_lt.1 h2)
        exact hy (p ^ i * b) (by rw [hi, map_mul ι, map_pow, map_natCast])
      refine ⟨ι' b, fun i hi => ⟨?_, ?_⟩⟩
      · split_ifs with h2
        · rw [eval_C, eval_X, ← valuation_lt_iff_embedding h h' hs]
          exact (h_max_image_2 _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), h2⟩)).trans_lt box_scalar_multiple
        · rw [eval_C, eval_X, ← valuation_lt_iff_embedding h h' hs]
          exact card_le_two_pow_threshold.trans_le (not_lt.1 h2)
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : k × ℕ => i.2 + 1) hi
        have := (hs ((d i.2 : k)⁻¹ * b)).exists_root_extending_independent_tuple h h' i.2.succ_ne_zero ⟨t i.2 * (ι w / s) ^ q, by
          have s0 := right_ne_zero_of_mul (e_operator_linear_combination ▸ residual_vector)
          have := small_int_nonzero_mod_p h (d0 i.2)
          rw [mul_pow, ← pow_mul, mul_comm q, Nat.succ_eq_add_one, ← hq, hb, div_pow]
          simp only [map_mul, map_pow, map_natCast, map_inv₀]
          field_simp
          linear_combination ι w ^ (∏ i ∈ S, (i.2 + 1)) * ((e i.2).symm.trans e_operator_linear_combination)⟩
        simpa using this
  have cut : ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) :=
    fun c => ⟨fun h2 => by simpa [h2] using (H (c, 0)).1,
      fun h2 => by simpa [h2.not_gt] using (H (c, 0)).1⟩
  refine ⟨y', ⟨iff_of_false residual_vector (valuation_lt_implies_ne_zero ((cut 1).1 h1)), fun n hn => ?_⟩, cut⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz⟩ := (H (0, n)).2
  exact ⟨d n, t n, z, d0 n, e n, by rw [hz, mul_inv_cancel_left₀ (small_int_nonzero_mod_p h' (d0 n))]⟩

omit hp h h' hs hmax hr in
theorem valuation_inverse_inequality {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w a⁻¹ < w b⁻¹ ↔ w b < w a := by
  rw [map_inv₀, map_inv₀,
    inv_lt_inv₀ (zero_lt_iff.2 (w.ne_zero_iff.2 ha)) (zero_lt_iff.2 (w.ne_zero_iff.2 hb))]

theorem valuation_order_preserving_extension_weakened {y : K} (hy : ∀ c, v y ≠ v (ι c)) : ∃ y', equiv_valuation_padic_valuation_properties y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  have residual_vector : y ≠ 0 := by rintro rfl; simpa using hy 0
  rcases (hy 1).lt_or_gt with h1 | h1
  swap
  · exact shift_symmetric_diff_formula h h' hs hmax hr hy h1
  obtain ⟨z, s, cut⟩ := shift_symmetric_diff_formula h h' hs hmax hr (y := y⁻¹)
    (fun c e => hy c⁻¹ (by rw [map_inv₀, map_inv₀, ← e, map_inv₀, inv_inv]))
    (by rwa [← inv_one, map_inv₀ ι, valuation_inverse_inequality _ (by simp) residual_vector])
  obtain ⟨z, rfl⟩ : ∃ w, z = w⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have s' : equiv_valuation_padic_valuation_properties y z := by simpa using s.inv_2 h h'
  have z0 := mt s'.1.2 residual_vector
  refine ⟨z, s', fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | c0
  · simp [zero_lt_iff, z0]
  have c1 := (_root_.map_ne_zero ι).2 c0
  have c2 := (_root_.map_ne_zero ι').2 c0
  have := cut c⁻¹
  rw [map_inv₀ ι, map_inv₀ ι', valuation_inverse_inequality _ c1 residual_vector, valuation_inverse_inequality _ residual_vector c1, valuation_inverse_inequality _ c2 z0, valuation_inverse_inequality _ z0 c2] at this
  exact this.symm

theorem valuation_polynomial_evaluation_preservation {y : K} (hy : ∀ c, v y ≠ v (ι c)) :
    ∃ y' : K', ∀ g : k[X], equiv_valuation_padic_valuation_properties (aeval y g) (aeval y' g) := by
  have residual_vector : y ≠ 0 := by rintro rfl; simpa using hy 0
  obtain ⟨y', s, cut⟩ := valuation_order_preserving_extension_weakened h h' hs hmax hr hy
  refine ⟨y', fun g => affine_set h h' hs s residual_vector (fun m m0 _ c e =>
    (translated_set_property h h' hs hmax ⟨m, m0, c, e⟩).elim hy) (fun m m0 c => ?_) g.natDegree.lt_succ_self⟩
  obtain ⟨i, hi, w, e⟩ := valuation_decomposition_power h h' hs hmax m0 c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have l1 : v (ι c) ≤ v (ι (w ^ (i + j))) := by
    rw [e, map_mul ι, map_pow, map_natCast]; exact valuation_mul_le_of_le_one_padic_valuation_properties (valuation_nat_pow_le_one _ _ _) _
  have sum_type_cardinality_bound : v (ι ((p * w) ^ (i + j))) ≤ v (ι c) := by
    rw [e, show (p * w) ^ (i + j) = p ^ j * (p ^ i * w ^ (i + j)) by ring, map_mul ι, map_pow,
      map_natCast]
    exact valuation_mul_le_of_le_one_padic_valuation_properties (valuation_nat_pow_le_one _ _ _) _
  have h_one_le_l_2 := (top_le_preimage_iff_mem h h' hs _ _).1 l1
  have order_preserved := (top_le_preimage_iff_mem h h' hs _ _).1 sum_type_cardinality_bound
  rw [map_pow (algebraMap k _)] at l1 sum_type_cardinality_bound h_one_le_l_2 order_preserved
  have H1_pi_plus_terms_le_exp_T : v y < v (ι w) → v y < v (ι (p * w)) := fun h2 =>
    ((field_sum_sq_bound h h2).trans_eq (by rw [map_mul ι, map_natCast])).lt_of_ne (hy _)
  refine ⟨fun h2 => h_one_le_l_2.trans_lt ((valuation_pow_lt_iff m0).2 ((cut w).1 ?_)),
    fun h2 => ((valuation_pow_lt_iff m0).2 ((cut _).2 (H1_pi_plus_terms_le_exp_T ((valuation_pow_lt_iff m0).1 (h2.trans_le l1))))).trans_le order_preserved⟩
  exact (hy w).lt_or_gt.resolve_left fun h3 => (H1_pi_plus_terms_le_exp_T h3).not_gt ((valuation_pow_lt_iff m0).1 (sum_type_cardinality_bound.trans_lt h2))

end number_field_discriminant_height_bounds.padic_valuation_properties
