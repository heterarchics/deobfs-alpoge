module

public import Proofs.multilinear_decomposition
public import Auxiliary.growth_bound_symmetric_distance

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.valuation_data_diophantine_approximation_framework_2

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : cone_color_count.indexed_function ℚ P → ℝ}

def evaluate_pushed_function (φ : cone_color_count.indexed_function ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (cone_color_count.mk_indexed_function (push y T))

variable (h : cone_color_count.multiplicative_submultiplicative φ) (y : V → P)
include h

theorem evaluate_zero_is_zero : evaluate_pushed_function φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem evaluate_nonzero_at_least_one {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ evaluate_pushed_function φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.lam_ge_1 _ (fun _ => t) ht

theorem evaluate_monotone_multilinear_evaluation_3 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : approximation_data_structure_inner_product_convergence S T) :
    evaluate_pushed_function φ y S ≤ evaluate_pushed_function φ y T :=
  h.lift_zmod_equidistribution_approximation (H.push y)

theorem evaluate_multiplicative_multilinear_evaluation_3 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    evaluate_pushed_function φ y (proj_second_component S T) = evaluate_pushed_function φ y S * evaluate_pushed_function φ y T := by
  rw [evaluate_pushed_function, evaluate_pushed_function, evaluate_pushed_function, ← h.mul']
  exact le_antisymm (h.sub_2 (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.sub_2 (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem evaluate_power_multilinear_evaluation_3 (T : (∀ v, X v) → ℚ) (n : ℕ) : evaluate_pushed_function φ y (nat_poly_bound_growth_bound_predicates n T) = evaluate_pushed_function φ y T ^ n := by
  rw [evaluate_pushed_function, evaluate_pushed_function, ← h.pow]
  exact le_antisymm (h.sub_2 (fun _ z i v => z v i) fun _ => rfl)
    (h.sub_2 (fun _ w v i => w i v) fun _ => rfl)

theorem evaluate_subadditive_multilinear_evaluation_3 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    evaluate_pushed_function φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, evaluate_pushed_function φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [evaluate_pushed_function, this]
  exact h.height_sum_le_bounded_arithmetic_instances_3 s _

omit y in
theorem evaluate_push_compatibility {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : evaluate_pushed_function φ y (push f T) = evaluate_pushed_function φ (y ∘ f) T :=
  le_antisymm (h.sub_2 (fun _ z v => z (f v) v) fun _ => rfl) (h.sub_2 (fun _ w _ => w) fun _ => rfl)

theorem evaluate_add_bound [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    evaluate_pushed_function φ y (S + T) ≤
      max (evaluate_pushed_function φ y S) (evaluate_pushed_function φ y T) *
        evaluate_pushed_function φ y (of_finset_x (A := Bool) (univ : Finset V)) := by
  set m := max (evaluate_pushed_function φ y S) (evaluate_pushed_function φ y T)
  set u := evaluate_pushed_function φ y (of_finset_x (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (evaluate_nonzero_at_least_one h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := evaluate_nonzero_at_least_one h y (basis_element_nonzero_entropy_decomposition_determinant _)
  refine cone_color_count.growth_bound_implies_base_inequality (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := sum_multilinear_decomposition S T n
  rw [← evaluate_power_multilinear_evaluation_3 h y, hW]
  refine (evaluate_subadditive_multilinear_evaluation_3 h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (evaluate_monotone_multilinear_evaluation_3 h y (hres k)).trans ?_
  rw [evaluate_multiplicative_multilinear_evaluation_3 h, evaluate_multiplicative_multilinear_evaluation_3 h, evaluate_power_multilinear_evaluation_3 h, evaluate_power_multilinear_evaluation_3 h]
  have h1 : evaluate_pushed_function φ y (of_finset_x (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (evaluate_monotone_multilinear_evaluation_3 h y (card_mono_eq (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).lift_zmod_equidistribution_approximation).trans
      ((evaluate_monotone_multilinear_evaluation_3 h y (fin_arrow_eq (A := Bool) univ n).2.lift_zmod_equidistribution_approximation).trans (evaluate_power_multilinear_evaluation_3 h y _ n).le)
  have valuation_subring_integral : 0 ≤ evaluate_pushed_function φ y T := h.s_nonneg _
  have hS0 : 0 ≤ evaluate_pushed_function φ y S := h.s_nonneg _
  have h2 : evaluate_pushed_function φ y S ^ k * evaluate_pushed_function φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ valuation_subring_integral (le_max_right _ _) _) (pow_nonneg valuation_subring_integral _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg valuation_subring_integral _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem evaluate_constant_zero_log (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (evaluate_pushed_function φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [evaluate_zero_is_zero h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (evaluate_nonzero_at_least_one h y hT))).trans Real.log_one
  rw [evaluate_pushed_function, this]
  exact h.log_height_bound_by_absolute_values p T

omit y in
noncomputable def log_evaluation_instance : valuation_class_entropy_decomposition_determinant_3 P where
  val x := Real.log (evaluate_pushed_function φ x.y x.T)
  zero y := by rw [evaluate_zero_is_zero h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (evaluate_nonzero_at_least_one h y hS)) (evaluate_monotone_multilinear_evaluation_3 h y H)
  mul S T y hS hT := by
    rw [evaluate_multiplicative_multilinear_evaluation_3 h, Real.log_mul (one_pos.trans_le (evaluate_nonzero_at_least_one h y hS)).ne'
      (one_pos.trans_le (evaluate_nonzero_at_least_one h y hT)).ne']
  push f T y _ := by rw [evaluate_push_compatibility h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [evaluate_constant_zero_log h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (evaluate_nonzero_at_least_one h y hS)
    have h2 := one_pos.trans_le (evaluate_nonzero_at_least_one h y hT)
    have h3 :=
      one_pos.trans_le (evaluate_nonzero_at_least_one h y (basis_element_nonzero_entropy_decomposition_determinant (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (evaluate_nonzero_at_least_one h y hST))
      (evaluate_add_bound h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (evaluate_pushed_function φ y S) (evaluate_pushed_function φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  main_conclusion_from_eleven_hypotheses_integral_section_main T y hy := evaluate_constant_zero_log h y T hy

end entropy_decomposition_determinant.valuation_data_diophantine_approximation_framework_2
