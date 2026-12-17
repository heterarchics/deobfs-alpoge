module

public import Proofs.multilinear_indicator
public import Auxiliary.witt_vector_growth_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.valuation_data_diophantine_approximation_framework_2

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : cone_color_count.indexed_function ℚ P → ℝ}

def evaluate_pushforward_functional (φ : cone_color_count.indexed_function ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (cone_color_count.mk_indexed_function (push y T))

variable (h : cone_color_count.multiplicative_submultiplicative φ) (y : V → P)
include h

theorem evaluate_nonneg (T : (∀ v, X v) → ℚ) : 0 ≤ evaluate_pushforward_functional φ y T := h.nonneg_s _

theorem evaluate_zero_is_zero : evaluate_pushforward_functional φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem evaluate_nonzero_at_least_one {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ evaluate_pushforward_functional φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.m_at_least_one _ (fun _ => t) ht

theorem evaluate_monotone_multilinear_evaluation_2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : approximation_data_structure_inner_product_convergence S T) : evaluate_pushforward_functional φ y S ≤ evaluate_pushforward_functional φ y T :=
  h.project_x (H.push y)

theorem evaluate_multiplicative_multilinear_evaluation_2 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    evaluate_pushforward_functional φ y (add_params S T) = evaluate_pushforward_functional φ y S * evaluate_pushforward_functional φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.sub_2 (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.sub_2 (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem evaluate_power_multilinear_evaluation_2 (T : (∀ v, X v) → ℚ) (n : ℕ) : evaluate_pushforward_functional φ y (power_2 n T) = evaluate_pushforward_functional φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.sub_2 (fun _ x i v => x v i) fun _ => rfl
  · exact h.sub_2 (fun _ x v i => x i v) fun _ => rfl

theorem evaluate_subadditive_multilinear_evaluation_2 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    evaluate_pushforward_functional φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, evaluate_pushforward_functional φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [evaluate_pushforward_functional, this]
  exact h.derivation_finite_sum_bound s _

omit y in
theorem push_eval_compose_eq {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    evaluate_pushforward_functional φ y (push f T) = evaluate_pushforward_functional φ (y ∘ f) T :=
  le_antisymm (h.sub_2 (fun _ x v => x (f v) v) fun _ => rfl) (h.sub_2 (fun _ x _ => x) fun _ => rfl)

theorem eval_constant_bound (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : evaluate_pushforward_functional φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [evaluate_pushforward_functional, this]
  exact h.multiplicative_coord_bound p T

theorem eval_sum_max_bound [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    evaluate_pushforward_functional φ y (S + T) ≤
      max (evaluate_pushforward_functional φ y S) (evaluate_pushforward_functional φ y T) * evaluate_pushforward_functional φ y (constant_on_finset_indicator (A := Bool) (univ : Finset V)) := by
  set u := evaluate_pushforward_functional φ y (constant_on_finset_indicator (A := Bool) (univ : Finset V)) with hu
  set m := max (evaluate_pushforward_functional φ y S) (evaluate_pushforward_functional φ y T) with hm
  have hu1 : 1 ≤ u := evaluate_nonzero_at_least_one h y (basis_element_nonzero_entropy_decomposition_determinant _)
  have hm1 : 1 ≤ m := (evaluate_nonzero_at_least_one h y hS).trans (le_max_left ..)
  refine cone_color_count.exponential_growth_implies_leq (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := sum_decomposition_multilinear S T n
  rw [← evaluate_power_multilinear_evaluation_2 h, hW]
  refine (evaluate_subadditive_multilinear_evaluation_2 h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : evaluate_pushforward_functional φ y (constant_on_finset_indicator (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← evaluate_power_multilinear_evaluation_2 h]
    refine evaluate_monotone_multilinear_evaluation_2 h y ((card_mono_eq (B := Fin n → Bool) _ ?_).trans (fin_arrow_eq _ n).2).project_x
    simpa using Nat.choose_le_two_pow n k
  refine (evaluate_monotone_multilinear_evaluation_2 h y (hres k)).trans ?_
  rw [evaluate_multiplicative_multilinear_evaluation_2 h, evaluate_multiplicative_multilinear_evaluation_2 h, evaluate_power_multilinear_evaluation_2 h, evaluate_power_multilinear_evaluation_2 h, mul_pow, mul_comm (m ^ n)]
  have hS0 := evaluate_nonneg h y S
  have valuation_subring_integral_2 := evaluate_nonneg h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem eval_constant_log_zero (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (evaluate_pushforward_functional φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, evaluate_zero_is_zero h, Real.log_zero]
  · rw [le_antisymm (eval_constant_bound h y T hy) (evaluate_nonzero_at_least_one h y hT), Real.log_one]

omit y in
noncomputable def log_eval_instance : valuation_class_entropy_decomposition_determinant_2 P where
  val x := Real.log (evaluate_pushforward_functional φ x.y x.T)
  zero y := by rw [evaluate_zero_is_zero h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (evaluate_nonzero_at_least_one h y hS)) (evaluate_monotone_multilinear_evaluation_2 h y H)
  mul S T y hS hT := by
    rw [evaluate_multiplicative_multilinear_evaluation_2 h, Real.log_mul (one_pos.trans_le (evaluate_nonzero_at_least_one h y hS)).ne'
      (one_pos.trans_le (evaluate_nonzero_at_least_one h y hT)).ne']
  push f T y _ := by rw [push_eval_compose_eq h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [eval_constant_log_zero h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (evaluate_nonzero_at_least_one h y hS)
    have h2 := one_pos.trans_le (evaluate_nonzero_at_least_one h y hT)
    have h3 := one_pos.trans_le (evaluate_nonzero_at_least_one h y (basis_element_nonzero_entropy_decomposition_determinant (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (evaluate_nonzero_at_least_one h y hST)) (eval_sum_max_bound h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (evaluate_pushforward_functional φ y S) (evaluate_pushforward_functional φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  main_conclusion_from_eleven_hypotheses_integral_section_main T y hy := eval_constant_log_zero h y T hy

end entropy_decomposition_determinant.valuation_data_diophantine_approximation_framework_2
