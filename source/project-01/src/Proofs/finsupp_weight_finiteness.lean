module
public import Mathlib

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_bounded_set_finiteness

variable {σ : Type} {w : σ → ℝ}

theorem finsupp_weight_ge_single_coeff (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) (v : σ) : (a v : ℝ) * w v ≤ Finsupp.weight w a := by
  by_cases ratio_le_sum_cross : v ∈ a.support
  · rw [Finsupp.weight_apply, Finsupp.sum]
    simpa only [nsmul_eq_mul] using
      Finset.single_le_sum (f := fun u => a u • w u) (fun u _ => nsmul_nonneg (hw u).le _) ratio_le_sum_cross
  · rw [Finsupp.notMem_support_iff.mp ratio_le_sum_cross, Nat.cast_zero, zero_mul, Finsupp.weight_apply]
    exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

theorem nonneg_t_from_height_bound (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

theorem finsupp_weight_bounded_is_finite [Finite σ] (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈T / w v⌉₊ : σ →₀ ℕ)).subset fun a ha v => ?_
  have h : (a v : ℝ) ≤ T / w v := (le_div_iff₀ (hw v)).mpr ((finsupp_weight_ge_single_coeff hw a v).trans ha)
  have : (a v : ℝ) ≤ (⌈T / w v⌉₊ : ℕ) := h.trans (Nat.le_ceil _)
  simpa using this

variable (w) in
def matrix_factorization_consequence (s : Finset σ) (P : ℝ → Prop) : Set (σ →₀ ℕ) := {a | a.support ⊆ s ∧ P (Finsupp.weight w a)}

theorem weight_bounded_set_finite_weight_bounded_set_finiteness_2 [Finite σ] (hw : ∀ v, 0 < w v) (s : Finset σ) {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (matrix_factorization_consequence w s P).Finite :=
  (finsupp_weight_bounded_is_finite hw T).subset fun _ ha => hP _ ha.2

theorem weight_bounded_set_univ [Fintype σ] (P : ℝ → Prop) : matrix_factorization_consequence w Finset.univ P = {a | P (Finsupp.weight w a)} := by
  ext a; simp [matrix_factorization_consequence]

theorem weight_bounded_set_empty_weight_bounded_set_finiteness_2 {P : ℝ → Prop} (h : P 0) : matrix_factorization_consequence w ∅ P = {0} := by
  ext a
  constructor
  · intro ha
    simpa using ha.1
  · rintro rfl
    exact ⟨by simp, by simpa using h⟩

theorem weight_bounded_set_insert [DecidableEq σ] (s : Finset σ) (v : σ) (P : ℝ → Prop) :
    matrix_factorization_consequence w (insert v s) P = matrix_factorization_consequence w s P ∪ (· + Finsupp.single v 1) '' matrix_factorization_consequence w (insert v s) fun x => P (x + w v) := by
  have hwt : ∀ b : σ →₀ ℕ, Finsupp.weight w (b + Finsupp.single v 1) = Finsupp.weight w b + w v := fun b => by
    rw [map_add, Finsupp.weight_single, one_smul]
  ext a
  constructor
  · rintro ⟨hs, hP⟩
    by_cases ratio_le_sum_cross : a v = 0
    · refine Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hs hu)).resolve_left ?_, hP⟩
      rintro rfl
      exact Finsupp.mem_support_iff.mp hu ratio_le_sum_cross
    · have e := Finsupp.sub_add_single_one_cancel ratio_le_sum_cross
      refine Or.inr ⟨a - Finsupp.single v 1, ⟨Finsupp.support_tsub.trans hs, ?_⟩, e⟩
      show P _
      rwa [← hwt, e]
  · rintro (⟨hs, hP⟩ | ⟨b, ⟨hs, hP⟩, rfl⟩)
    · exact ⟨hs.trans (Finset.subset_insert _ _), hP⟩
    · refine ⟨Finsupp.support_add.trans (Finset.union_subset hs ?_), by rw [hwt]; exact hP⟩
      exact Finsupp.support_single_subset.trans (by simp)

theorem weight_bounded_set_ncard_insert_weight_bounded_set_finiteness_2 [Finite σ] [DecidableEq σ] (hw : ∀ v, 0 < w v) {s : Finset σ} {v : σ} (ratio_le_sum_cross : v ∉ s)
    {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (matrix_factorization_consequence w (insert v s) P).ncard = (matrix_factorization_consequence w s P).ncard + (matrix_factorization_consequence w (insert v s) fun x => P (x + w v)).ncard := by
  have h₂ : (matrix_factorization_consequence w (insert v s) fun x => P (x + w v)).Finite :=
    weight_bounded_set_finite_weight_bounded_set_finiteness_2 hw _ (T := T - w v) fun x hx => le_sub_iff_add_le.mpr (hP _ hx)
  rw [weight_bounded_set_insert s v P, Set.ncard_union_eq _ (weight_bounded_set_finite_weight_bounded_set_finiteness_2 hw s hP) (h₂.image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]
  rw [Set.disjoint_left]
  rintro _ ha ⟨b, -, rfl⟩
  exact ratio_le_sum_cross (ha.1 (by simp))

theorem weight_induction_step {c : ℝ} (hc : 0 < c) {Q : ℝ → Prop} (h : ∀ T, (0 ≤ T - c → Q (T - c)) → Q T) (T : ℝ) :
    Q T := by
  have key : ∀ m : ℕ, ∀ T : ℝ, T < m * c → Q T := by
    intro m
    induction m with
    | zero => exact fun T hT => h T fun h0 => absurd hT (by rw [Nat.cast_zero, zero_mul]; linarith)
    | succ m ih => exact fun T hT => h T fun _ => ih _ (by rw [Nat.cast_succ] at hT; linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (T / c)
  exact key m T ((div_lt_iff₀ hc).mp hm)

variable [Finite σ]

theorem weight_bounded_set_ncard_lower_bound (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 < T →
    T ^ s.card ≤ (s.card.factorial * ∏ v ∈ s, w v) * (matrix_factorization_consequence w s (· < T)).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [weight_bounded_set_empty_weight_bounded_set_finiteness_2 (w := w) (P := (· < T)) hT]
  | insert v s ratio_le_sum_cross ih =>
    have cons_le_sum_pairs := hw v
    have hP : 0 < ∏ u ∈ s, w u := Finset.prod_pos fun u _ => hw u
    rw [Finset.card_insert_of_notMem ratio_le_sum_cross, Finset.prod_insert ratio_le_sum_cross, Nat.factorial_succ]
    refine weight_induction_step cons_le_sum_pairs fun T hrec hT => ?_
    rw [weight_bounded_set_ncard_insert_weight_bounded_set_finiteness_2 hw ratio_le_sum_cross (T := T) fun _ hx => hx.le]
    simp only [← lt_sub_iff_add_lt]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : T ^ (s.card + 1) - (s.card + 1) * w v * T ^ s.card ≤
        (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) * (matrix_factorization_consequence w (insert v s) (· < T - w v)).ncard := by
      rcases lt_or_ge 0 (T - w v) with h | h
      · refine le_trans ?_ (hrec h.le h)
        have := pow_add_mul_le_add_pow hT.le (b := -w v) (by linarith) (s.card + 1)
        rw [← sub_eq_add_neg, Nat.add_sub_cancel, Nat.cast_succ] at this
        linarith
      · refine le_trans ?_ (by positivity)
        have : T ≤ (s.card + 1) * w v := by nlinarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)]
        rw [pow_succ', sub_nonpos]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at h₂ ⊢
    linarith

theorem weight_bounded_set_ncard_upper_bound (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (matrix_factorization_consequence w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [weight_bounded_set_empty_weight_bounded_set_finiteness_2 (w := w) (P := (· ≤ T)) hT]
  | insert v s ratio_le_sum_cross ih =>
    have cons_le_sum_pairs := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem ratio_le_sum_cross, Finset.prod_insert ratio_le_sum_cross, Finset.sum_insert ratio_le_sum_cross, Nat.factorial_succ]
    refine weight_induction_step cons_le_sum_pairs fun T hrec hT => ?_
    rw [weight_bounded_set_ncard_insert_weight_bounded_set_finiteness_2 hw ratio_le_sum_cross (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (matrix_factorization_consequence w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : matrix_factorization_consequence w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((nonneg_t_from_height_bound hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_bounded_set_finiteness
