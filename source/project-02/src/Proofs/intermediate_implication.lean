import Proofs.bounded_height_approximation
import Proofs.trivial_instance_facts
import Proofs.height_bound_via_places

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

theorem intermediate_result_2_proof : trivial_instances := by
  intro bounded_complexity_polynomial_closure
  have intro_context := bounded_complexity_polynomial_closure.plain
  have polynomial_evaluation_main_result := bounded_complexity_polynomial_closure.rel
  have prime_factors_finset := bounded_complexity_polynomial_closure.prime_count_in_range
  obtain ⟨c₀, matrix_product_identity_implication, h_intro_73⟩ := trivial_instances.trivial_instance_trivial_instances_3
  refine ⟨fun d => 2 + |c₀ d|, by fun_prop, fun d => ?_⟩
  obtain ⟨CA, h_divisibility_2, hCA⟩ := h_intro_73 d
  refine ⟨2 + |CA|, by rw [h_divisibility_2], by positivity, ?_⟩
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

end bounded_height_framework.algebraic_independence_bounding
