import Proofs.fast_growing_dominance

namespace bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds

variable {G G' : ℕ → ℕ}

theorem g_lower_bound_linear (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem strict_growth (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have := h.g_lower_bound_linear b
  omega

theorem nonstrict_growth (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := (h.strict_growth b).le

theorem sum_le_iterate_G_succ (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := h.strict_growth (G^[i] b)
    omega

theorem iterate_nonnegative (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b :=
  (Nat.le_add_right b i).trans (h.sum_le_iterate_G_succ i b)

theorem iterate_monotone_two_arg (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.iterate_nonnegative k b'))

theorem up (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (h.iterate_monotone_two_arg hij le_rfl)

theorem pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2)
    (hy : y ≤ G^[i] b + 2) : x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
        (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)
    _ ≤ G (G^[i] b) := h.2 _

theorem two_pow_q_le_C (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  h.pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds (by omega) (by omega)

theorem two_pow_le_iterate_succ (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    2 ^ x ≤ G^[i + 1] b :=
  h.pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds (by omega) (by omega)

theorem entropy_subadditive (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  calc x * y ≤ (G^[i] b + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hx hy]
    _ ≤ G^[i + 1] b := h.pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds        le_rfl (by omega)

theorem sum_two_bound (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  calc x + y ≤ (G^[i] b + 2) ^ 2 := by nlinarith
    _ ≤ G^[i + 1] b := h.pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds        le_rfl (by omega)

theorem factorial_bound_iterated_growth (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.two_pow_q_le_C hx hx)

theorem lift_one_step (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem iterate_apply_le_iterate_add_fast_growing_iterate_bounds_3 (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_monotone_two_arg le_rfl hx

theorem thousand_le_iterate_two (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := h.pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds (i := 0) (x := 2) (y := 2) (by omega) (by omega)
  exact le_trans (by norm_num) (h.pow_le_iterate_succ_plus_two_fast_growing_iterate_bounds (x := 6) (y := 6) (by omega) (by omega))

theorem ten_pow_nine_le_iterate_three (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.two_pow_q_le_C ((show 10 ≤ 1000 by norm_num).trans (h.thousand_le_iterate_two b))
    ((show 9 ≤ 1000 by norm_num).trans (h.thousand_le_iterate_two b))

theorem iterate (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : 0 < i) : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G^[i] :=
  ⟨h.1.iterate i, fun b ↦ (h.2 b).trans (h.iterate_monotone_two_arg (i := 1) hi le_rfl)⟩

theorem iterate_ninety_nine_le_diag_fast_growing_iterate_bounds (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {n b : ℕ} (hn : n ≤ G^[99] b) :
    G^[n] b ≤ bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G b :=
  h.iterate_monotone_two_arg hn le_rfl

theorem iterate_pow_ninety_nine_le_diag (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[99 ^ i] b ≤ bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G b :=
  h.iterate_ninety_nine_le_diag_fast_growing_iterate_bounds <| h.up (h.two_pow_q_le_C ((show 99 ≤ 1000 by norm_num).trans (h.thousand_le_iterate_two b))
    ((hi.trans (by norm_num)).trans (h.thousand_le_iterate_two b))) (by norm_num)

theorem apply_le_diag (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G b :=
  h.iterate_pow_ninety_nine_le_diag (i := 0) (by norm_num) b

protected theorem diag_is_fast_growing (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds (bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G) :=
  ⟨fun _ _ hb ↦ h.iterate_monotone_two_arg (h.iterate_monotone_two_arg le_rfl hb) hb, fun b ↦ (h.2 b).trans (h.apply_le_diag b)⟩

theorem iterate_diag_is_fast_growing (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i : ℕ) : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds (bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.diag_is_fast_growing

theorem iterate_monotone_in_exponent_fast_growing_iterate_bounds (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i j b : ℕ) :
    bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing^[i] G b ≤ bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing^[i + j] G b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.iterate_diag_is_fast_growing _).apply_le_diag b)

theorem iterate_bound_by_composition_fast_growing_iterate_bounds (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_add_one).trans
      (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_3 k (ih fun j hj ↦ hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem goodstein_iterate_ninety_nine_bound (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b)
    (h₀ : x 0 ≤ G^[99] b) (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) :
    G^[99] (x n) ≤ bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G b := by
  refine (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_3 99 (h.iterate_bound_by_composition_fast_growing_iterate_bounds 99 h₀ hx)).trans (h.iterate_ninety_nine_le_diag_fast_growing_iterate_bounds ?_)
  have h_iterate_lower (j : ℕ) (hj : 2 ≤ j) : 99 ≤ G^[j] b :=
    h.up ((show 99 ≤ 1000 by norm_num).trans (h.thousand_le_iterate_two b)) hj
  have h₁ : n + 2 ≤ G^[98] b := h.sum_two_bound hn ((by norm_num : 2 ≤ 99).trans (h_iterate_lower 97 (by norm_num)))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.entropy_subadditive (h_iterate_lower 98 (by norm_num)) h₁
  omega

theorem lift_via_iterate_power (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) :
    bounded_height_framework.V.algebraic_independence_bounding.Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b ↦ by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem degree_lower_bound_by_height (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_monotone_two_arg (Nat.pow_le_pow_right (by norm_num) hij) le_rfl

theorem hereditary_step {P : (ℕ → ℕ) → Prop} (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i : ℕ)
    (hP : ∀ G', bounded_height_framework.V.algebraic_independence_bounding.Lift G^[99 ^ i] G' → P G') : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G^[99 ^ (i + 1)] P :=
  fun _ h' ↦ hP _ (h.lift_via_iterate_power i h')

theorem hereditary_base_case {P : (ℕ → ℕ) → Prop} (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G)
    (hP : ∀ G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G^[99 ^ 0] G' → P G') :
    bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure (bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G)^[99 ^ 0] P :=
  fun _ h' ↦ hP _ ⟨h, h'⟩

end bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds

namespace bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem «at» {i : ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G^[99 ^ i] P) (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.degree_lower_bound_by_height hij)

theorem next {i : ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G^[99 ^ i] P) (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G)
    (hi : i ≤ 99 := by norm_num) : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure (bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G)^[99 ^ 0] P :=
  fun _ h' ↦ h _ fun b ↦ (hG.iterate_pow_ninety_nine_le_diag hi b).trans (by simpa using h' b)

end bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure

namespace bounded_height_framework.V.algebraic_independence_bounding.Lift

variable {G G' : ℕ → ℕ}

theorem le (h : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem lift_one_step (h : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (b : ℕ) : G b ≤ G' b :=
  h.le (i := 1) le_rfl (by norm_num)

end bounded_height_framework.V.algebraic_independence_bounding.Lift

namespace bounded_height_framework.V.algebraic_independence_bounding.level_relation

variable {G G' : ℕ → ℕ}

theorem succ_implies_lift {i : ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.level_relation (i + 1) G G') : bounded_height_framework.V.algebraic_independence_bounding.Lift G G' :=
  ⟨h.1, fun b ↦ (h.1.iterate_pow_ninety_nine_le_diag (i := 1) (by norm_num) b).trans
    ((h.1.iterate_monotone_in_exponent_fast_growing_iterate_bounds 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end bounded_height_framework.V.algebraic_independence_bounding.level_relation

namespace multivariate_polynomial_homogeneous.height_bound_main

theorem main_instance_exists : bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_algebraic_independence_bounding := fun _ h ↦
  ⟨h.strict_growth, fun i ↦ h.iterate i.succ_pos, h.diag_is_fast_growing, fun _ _ _ _ ↦ h.iterate_monotone_two_arg,
    fun _ _ _ _ hx hy ↦ ⟨h.sum_two_bound hx hy, h.entropy_subadditive hx hy, h.two_pow_q_le_C hx hy, h.two_pow_le_iterate_succ hx,
      h.factorial_bound_iterated_growth hx, h.lift_one_step hx⟩,
    h.ten_pow_nine_le_iterate_three, fun _ _ _ ↦ h.goodstein_iterate_ninety_nine_bound, fun i _ hij ↦ h.lift_via_iterate_power i (h.degree_lower_bound_by_height hij),
    fun _ hi ↦ h.iterate_pow_ninety_nine_le_diag hi, fun i j ↦ ⟨h, h.iterate_monotone_in_exponent_fast_growing_iterate_bounds i j⟩,
    fun _ _ hj ↦ ⟨hj.succ_implies_lift, h.diag_is_fast_growing, hj.2⟩⟩

private theorem computable_iterate_height_bound_main_2 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b ↦ G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b ↦ by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem main_result_instance_height_bound_main_2 : bounded_height_framework.V.algebraic_independence_bounding.computability_preservation_algebraic_independence_bounding := fun _ hG ↦
  computable_iterate_height_bound_main_2 hG (computable_iterate_height_bound_main_2 hG (Computable.const 99) Computable.id) Computable.id

end multivariate_polynomial_homogeneous.height_bound_main
