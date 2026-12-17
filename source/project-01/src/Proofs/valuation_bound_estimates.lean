import Proofs.iterated_directional_derivative
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E.base_case_prop
variable {K : Type} [Field K] {m p q : ℕ} {π : (Fin m → Fin p) → K} {t : Fin q → Fin p → K} {v : Fin m → Fin p → K}
  {r_log_bound : Fin m → Fin q → K} {w : AbsoluteValue K ℝ}

theorem ex (h : ∀ i a, v i a = ∑ l, t l a * r_log_bound i l) (x : K) :
    x * rel_prod_x π v = ∑ L : Fin m → Fin q, x * rel_prod_x π (t ∘ L) * ∏ i, r_log_bound i (L i) := by
  simp only [rel_prod_x, h, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc, Function.comp_apply]
  exact Finset.sum_comm

theorem probability_x {Λ : ℝ} {L : Fin m → Fin q} (h : ∀ i, w (r_log_bound i (L i)) ≤ Λ) : w (∏ i, r_log_bound i (L i)) ≤ Λ ^ m := by
  rw [map_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => w.nonneg _) fun i _ => h i).trans_eq (by simp)

theorem galois_sum_norm_bound (h : ∀ i a, v i a = ∑ l, t l a * r_log_bound i l) {x : K} {C Λ : ℝ} (b : ∀ L, w (x * rel_prod_x π (t ∘ L)) ≤ C)
    (hl : ∀ i l, w (r_log_bound i l) ≤ Λ) : w (x * rel_prod_x π v) ≤ (q ^ m : ℕ) * C * Λ ^ m := by
  rw [ex h]
  refine (w.sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C * Λ ^ m) fun L _ => ?_).trans_eq (by simp [mul_assoc]))
  rw [map_mul]
  exact mul_le_mul (b L) (probability_x fun i => hl _ _) (w.nonneg _) ((w.nonneg _).trans (b L))

theorem valuation_bound_unit (hw : IsNonarchimedean w) (h : ∀ i a, v i a = ∑ l, t l a * r_log_bound i l) {x : K} {Λ : ℝ} (h_nonneg_9 : 0 ≤ Λ)
    (b : ∀ L, w (x * rel_prod_x π (t ∘ L)) ≤ 1) (hl : ∀ i l, t l = 0 ∨ w (r_log_bound i l) ≤ Λ) : w (x * rel_prod_x π v) ≤ Λ ^ m := by
  have z : w 0 ≤ Λ ^ m := by rw [map_zero]; positivity
  rw [ex h]
  refine Finset.sum_induction _ (fun y => w y ≤ Λ ^ m) (fun a b ha hb => (hw a b).trans (max_le ha hb)) z fun L _ => ?_
  by_cases e : ∃ i, t (L i) = 0
  · obtain ⟨i, e⟩ := e
    have : rel_prod_x π (t ∘ L) = 0 := Finset.sum_eq_zero fun I _ =>
      mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (congrFun e _))
    rwa [this, mul_zero, zero_mul]
  · rw [map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) (b L)).trans (probability_x fun i => (hl _ _).resolve_left fun k => e ⟨i, k⟩)

theorem inv_2 {x : K} {_ : Decidable (x = 0)} {a C : ℝ} (C0 : 0 ≤ C) (h : a ≤ C * w (if x = 0 then 1 else x⁻¹)) :
    a * w x ≤ C := by
  split_ifs at h with e
  · rwa [e, map_zero, mul_zero]
  · rwa [map_inv₀, le_mul_inv_iff₀ (w.pos e)] at h

theorem padic_alg_cl_nat_cast (hw : IsNonarchimedean w) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih => exact (Nat.cast_succ (R := K) N).symm ▸ (hw _ _).trans (max_le ih w.map_one.le)

theorem adjugate_times_eval (hw : IsNonarchimedean w) {a c : ℕ} (h : a ∣ c) : w c ≤ w a := by
  obtain ⟨N, rfl⟩ := h
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (padic_alg_cl_nat_cast hw N)

theorem le_of_le_default {k q h m σ : ℕ} (s : k + q + h + m ≤ σ) : q ^ m * (h * k * (1 + 2 * h + 1) ^ k + 1) ≤
    σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) := by
  refine le_trans (Nat.mul_le_mul ?_ (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ?_)))
    (Nat.le_mul_of_pos_left _ σ.factorial_pos)
  · exact (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))

end ideal_saturation_main_theorems.E.base_case_prop
