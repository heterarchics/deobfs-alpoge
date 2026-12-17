import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace height_bounds_via_places

lemma valuation_natCast_le_one {F : Type} [Field F] [NumberField F] (l : FinitePlace F) (n : ℕ) :
    l (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (l.add_le _ _).trans (max_le ih (by simp))

lemma infinite_place_nat_eq_self_height_bounds_via_places {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← v.mk_embedding, InfinitePlace.apply, map_natCast, Complex.norm_natCast]

lemma finsupp_prod_le_one_height_bounds_via_places {α : Type} (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ a, f a ≤ 1 := by
  by_cases hs : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod f hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

lemma log_height_upper_bound_matrix_quadratic_forms_5 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (w : ι → F)
    (hw : w ≠ 0) (B : ℝ) (hB : 0 < B) (hfin : ∀ (l : FinitePlace F) i, l (w i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (w i) ≤ B) :
    Height.logHeight w ≤ finrank ℚ F * Real.log B := by
  have kernel_nonzero : Nonempty ι := (Function.ne_iff.mp hw).nonempty
  have h1 : (∏ v : InfinitePlace F, (⨆ i, v (w i)) ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => ?_) (fun v _ => ?_)
    · exact pow_nonneg (Real.iSup_nonneg fun i => by positivity) _
    · exact pow_le_pow_left₀ (Real.iSup_nonneg fun i => by positivity) (ciSup_le (hinf v)) _
  have h2 : ∏ᶠ v : FinitePlace F, ⨆ i, v (w i) ≤ 1 :=
    finsupp_prod_le_one_height_bounds_via_places _ (fun v => Real.iSup_nonneg fun i => by positivity)
      (fun v => ciSup_le (hfin v))
  have h3 : Height.mulHeight w ≤ B ^ finrank ℚ F := by
    rw [NumberField.mulHeight_eq hw]
    calc _ ≤ B ^ finrank ℚ F * 1 := by
          refine mul_le_mul h1 h2 ?_ (by positivity)
          exact finprod_nonneg fun v => Real.iSup_nonneg fun i => by positivity
      _ = _ := mul_one _
  rw [Height.logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (Height.mulHeight_pos w) h3

end height_bounds_via_places

namespace height_bounds_via_places

lemma prime_power_exp_bound_height_bounds_via_places {F : Type} [Field F] [NumberField F] (P : minkowski_data F) (l : FinitePlace F) (κ : ℝ)
    (hκ : 0 ≤ κ) :
    l ((P.p l : F) ^ (⌊κ / Real.log (P.p l)⌋₊ + 1)) < Real.exp (-κ) ∧
      ((⌊κ / Real.log (P.p l)⌋₊ + 1 : ℕ) : ℝ) * Real.log (P.p l) ≤ κ + index_shift_fn l := by
  have hp1 : (1 : ℝ) < P.p l := by exact_mod_cast (P.prime l).one_lt
  have nonvanishing_log_representation : 0 < Real.log (P.p l) := Real.log_pos hp1
  set k := ⌊κ / Real.log (P.p l)⌋₊ + 1 with hk
  have hlt : κ < k * Real.log (P.p l) := by
    rw [← div_lt_iff₀ nonvanishing_log_representation, hk]
    push_cast
    exact Nat.lt_floor_add_one _
  constructor
  · have hle : l (P.p l : F) ≤ Real.exp (-Real.log (P.p l)) := by
      calc l (P.p l : F) ≤ l (P.π l) := P.top l _ (P.lt l)
        _ = Real.exp (-index_shift_fn l) := P.size l
        _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg (P.le l))
    rw [map_pow]
    calc l (P.p l : F) ^ k ≤ Real.exp (-Real.log (P.p l)) ^ k :=
          pow_le_pow_left₀ (by positivity) hle _
      _ = Real.exp (-(k * Real.log (P.p l))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ < Real.exp (-κ) := Real.exp_lt_exp.2 (neg_lt_neg hlt)
  · have hfl : (⌊κ / Real.log (P.p l)⌋₊ : ℝ) ≤ κ / Real.log (P.p l) :=
      Nat.floor_le (div_nonneg hκ nonvanishing_log_representation.le)
    rw [hk]
    push_cast
    calc ((⌊κ / Real.log (P.p l)⌋₊ : ℝ) + 1) * Real.log (P.p l)
        ≤ (κ / Real.log (P.p l) + 1) * Real.log (P.p l) := by gcongr
      _ = κ + Real.log (P.p l) := by field_simp
      _ ≤ κ + index_shift_fn l := by linarith [P.le l]

end height_bounds_via_places

theorem height_bounds_via_places : scheme_prop_f := by
  intro intro_context polynomial_evaluation_main_result prime_factors_finset h_intro_73 d
  obtain ⟨CA, hCA⟩ := h_intro_73 d
  refine ⟨2 + |CA|, by positivity, ?_⟩
  intro F _ _ _ hd ι _ S t κ hS
  obtain ⟨P⟩ := prime_factors_finset F
  have h_log_nonneg_16 : 0 ≤ safe_pair_index F := (intro_context F).2.2.2.1
  set k : FinitePlace F → ℕ := fun l => ⌊κ l / Real.log (P.p l)⌋₊ + 1 with hk
  set Q : ℕ := ∏ l ∈ S, P.p l ^ k l with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (P.prime l).ne_zero
  have hQF : (Q : F) ≠ 0 := Nat.cast_ne_zero.2 h_log_height_nonneg_2
  have q_pos_2 : ∀ l : FinitePlace F, 0 < l (Q : F) := fun l => FinitePlace.pos_iff.2 hQF
  have hQl : ∀ l ∈ S, l (Q : F) < Real.exp (-κ l) := by
    intro l hl
    have hsplit : l (Q : F) =
        l ((P.p l : F) ^ k l) * ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') := by
      rw [hQ, Nat.cast_prod, map_prod, ← Finset.mul_prod_erase S _ hl]
      push_cast
      rfl
    rw [hsplit]
    have h_prod_bound : ∏ l' ∈ S.erase l, l ((P.p l' : F) ^ k l') ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => by positivity) (fun l' _ => ?_)
      rw [map_pow]
      exact pow_le_one₀ (by positivity) (height_bounds_via_places.valuation_natCast_le_one l _)
    calc _ ≤ l ((P.p l : F) ^ k l) * 1 := mul_le_mul_of_nonneg_left h_prod_bound (by positivity)
      _ = _ := mul_one _
      _ < _ := (height_bounds_via_places.prime_power_exp_bound_height_bounds_via_places P l (κ l) (hS l hl).1).1
  have hT : ∀ i, ∀ l ∈ S, l ((Q : F) * t l i) ≤ 1 := by
    intro i l hl
    rw [map_mul]
    calc l (Q : F) * l (t l i) ≤ Real.exp (-κ l) * Real.exp (κ l) :=
          mul_le_mul (hQl l hl).le ((hS l hl).2 i) (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  choose z' h_z_exists_4 h_choose_10 h_z_prime using fun i =>
    hCA F hd S (fun l => (Q : F) * t l i) (Q ^ 2) (pow_ne_zero 2 h_log_height_nonneg_2) (hT i)
  refine ⟨fun i => z' i / Q, ?_, ?_⟩
  · intro l hl i
    have he : z' i / Q - t l i = (z' i - Q * t l i) / Q := by field_simp
    rw [he, map_div₀, div_lt_iff₀ (q_pos_2 l)]
    have h1 := h_choose_10 i l hl
    push_cast at h1
    rw [map_pow] at h1
    calc l (z' i - Q * t l i) ≤ l (Q : F) ^ 2 := h1
      _ = l (Q : F) * l (Q : F) := sq _
      _ < Real.exp (-κ l) * l (Q : F) := mul_lt_mul_of_pos_right (hQl l hl) (q_pos_2 l)
  · set n : ℝ := (finrank ℚ F : ℝ) with hn
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast Module.finrank_pos
    set a : Option ι → F := fun o => o.elim 1 (fun i => z' i / Q) with ha
    set w : Option ι → F := fun o => o.elim (Q : F) z' with hw
    have haw : a = (Q : F)⁻¹ • w := by
      funext o
      cases o with
      | none => simp [a, w, hQF]
      | some i => simp [a, w, div_eq_inv_mul]
    have hw0 : w ≠ 0 := fun h => hQF (by simpa [w] using congrFun h none)
    have bound_monotone_exponent : (fun o => up (a o)) = fun o : Option ι => o.elim 1 (fun i => up (z' i / Q)) := by
      funext o
      cases o <;> simp [a, up]
    have hrel := polynomial_evaluation_main_result F (Option ι) a
    rw [bound_monotone_exponent] at hrel
    have h_approx_bound_16 : ht (fun i => up (z' i / (Q : F))) = Height.logHeight w / n := by
      have h_log_height_10 : Height.logHeight a = Height.logHeight w := by
        rw [haw, Height.logHeight_eq_log_mulHeight, Height.mulHeight_smul_eq_mulHeight _
          (inv_ne_zero hQF), ← Height.logHeight_eq_log_mulHeight]
      rw [ht, ← h_log_height_10, hrel, ← hn, mul_div_cancel_left₀ _ hnpos.ne']
    set B : ℝ := (Q : ℝ) ^ 2 * Real.exp (|CA| * (safe_pair_index F + 1)) with hB
    have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_log_height_nonneg_2
    have fourier_parity : 1 ≤ Real.exp (|CA| * (safe_pair_index F + 1)) := Real.one_le_exp (by positivity)
    have b_pos_x : 0 < B := by positivity
    have hwB : Height.logHeight w ≤ n * Real.log B := by
      refine height_bounds_via_places.log_height_upper_bound_matrix_quadratic_forms_5 w hw0 B b_pos_x (fun l o => ?_) (fun v o => ?_)
      · cases o with
        | none => exact height_bounds_via_places.valuation_natCast_le_one l Q
        | some i => exact h_z_exists_4 i l
      · cases o with
        | none =>
          show v (Q : F) ≤ B
          rw [height_bounds_via_places.infinite_place_nat_eq_self_height_bounds_via_places]
          nlinarith
        | some i =>
          show v (z' i) ≤ B
          refine (h_z_prime i v).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_right (le_abs_self CA) (by linarith))) (by nlinarith [h_q_plus_one_bound])
    have h_log_eq : Real.log Q ≤ ∑ l ∈ S, (κ l + index_shift_fn l) := by
      rw [hQ, Nat.cast_prod, Real.log_prod (fun l _ => by simp [(P.prime l).ne_zero])]
      refine Finset.sum_le_sum fun l hl => ?_
      push_cast
      rw [Real.log_pow]
      exact (height_bounds_via_places.prime_power_exp_bound_height_bounds_via_places P l (κ l) (hS l hl).1).2
    have hsum : 0 ≤ ∑ l ∈ S, (κ l + index_shift_fn l) := by
      refine Finset.sum_nonneg fun l hl => ?_
      have hp1 : (1 : ℝ) < P.p l := by exact_mod_cast (P.prime l).one_lt
      linarith [(hS l hl).1, P.le l, Real.log_pos hp1]
    have log_b_nonneg : Real.log B = 2 * Real.log Q + |CA| * (safe_pair_index F + 1) := by
      rw [hB, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      push_cast
      ring
    rw [h_approx_bound_16, div_le_iff₀ hnpos]
    have hfin : Real.log B ≤ (2 + |CA|) * (∑ l ∈ S, (κ l + index_shift_fn l) + safe_pair_index F + 1) := by
      rw [log_b_nonneg]
      nlinarith [abs_nonneg CA, mul_nonneg (abs_nonneg CA) hsum]
    calc Height.logHeight w ≤ n * Real.log B := hwB
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfin hnpos.le

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
