module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding
variable {G G' : ℕ → ℕ}

namespace good_function_structure_probabilistic_independence_bounds

theorem frame_growth_lower_bound (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem lower_tail_sup (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by have := h.frame_growth_lower_bound b; omega

theorem sum_le_iterate_bound (h : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.lower_tail_sup (G^[i] b); omega

theorem iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg (h : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.sum_le_iterate_bound i b)

theorem iterate_monotone_in_exponent_height_bounds_transfer (h : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k b'))

theorem up (h : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.iterate_monotone_in_exponent_height_bounds_transfer hij le_rfl)

theorem iterate_grow_power_bound (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem two_pow_q_le_C (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.iterate_grow_power_bound (by omega) (by omega)

theorem two_pow_le_next_iterate (h : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.iterate_grow_power_bound (by omega) (by omega)

theorem entropy_subadditive (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem c_plus_8_le_C (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorial_le_iterate_succ_iterate_growth_coefficient (h : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.two_pow_q_le_C hx hx)

theorem iterate_bound_apply_g (h : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (h : good_function_structure_probabilistic_independence_bounds G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hx

theorem thousand_le_double_iterate (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.iterate_grow_power_bound (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.iterate_grow_power_bound (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem billion_le_triple_iterate (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.two_pow_q_le_C (le_trans (by norm_num) (h.thousand_le_double_iterate b)) (le_trans (by norm_num) (h.thousand_le_double_iterate b))

theorem iterate (h : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : 0 < i) : good_function_structure_probabilistic_independence_bounds G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) hi le_rfl)⟩

theorem iterate_le_bounded_iterate (h : good_function_structure_probabilistic_independence_bounds G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ iterated_99_composition G b := h.iterate_monotone_in_exponent_height_bounds_transfer hn le_rfl

theorem pow_99_iterate_bounded_by_f_omega (h : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ iterated_99_composition G b :=
  h.iterate_le_bounded_iterate (h.up (h.two_pow_q_le_C (le_trans (by norm_num) (h.thousand_le_double_iterate b))
    (le_trans (by omega) (h.thousand_le_double_iterate b))) (by norm_num))

theorem G_le_f_omega (h : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ iterated_99_composition G b := h.pow_99_iterate_bounded_by_f_omega (i := 0) (by norm_num) b

theorem iterated_99_composition (h : good_function_structure_probabilistic_independence_bounds G) : good_function_structure_probabilistic_independence_bounds (iterated_99_composition G) :=
  ⟨fun _ _ hb => h.iterate_monotone_in_exponent_height_bounds_transfer (h.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hb) hb, fun b => (h.2 b).trans (h.G_le_f_omega b)⟩

theorem iterate_f_omega_is_fast_growing (h : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) : good_function_structure_probabilistic_independence_bounds (algebraic_independence_bounding.iterated_99_composition^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.iterated_99_composition

theorem iterate_f_omega_monotone (h : good_function_structure_probabilistic_independence_bounds G) (i j b : ℕ) : algebraic_independence_bounding.iterated_99_composition^[i] G b ≤ algebraic_independence_bounding.iterated_99_composition^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.iterate_f_omega_is_fast_growing _).G_le_f_omega b)

theorem iterate_bound_accumulation (h : good_function_structure_probabilistic_independence_bounds G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem iterate_bound_to_lift (h : good_function_structure_probabilistic_independence_bounds G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ algebraic_independence_bounding.iterated_99_composition G b := by
  refine (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 99 (h.iterate_bound_accumulation 99 h₀ hx)).trans (h.iterate_le_bounded_iterate ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.c_plus_8_le_C hn (h.up (le_trans (by norm_num) (h.thousand_le_double_iterate b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.entropy_subadditive (h.up (le_trans (by norm_num) (h.thousand_le_double_iterate b)) (by norm_num)) h₁
  omega

theorem lift_from_iterate_dominates (h : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem iterate_monotone_exponent (h : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.iterate_monotone_in_exponent_height_bounds_transfer (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end good_function_structure_probabilistic_independence_bounds

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem level_relation.lift {i : ℕ} (h : level_relation (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b).trans
    ((h.1.iterate_f_omega_monotone 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem growth_hierarchy_axioms_holds : growth_hierarchy_axioms_algebraic_independence_bounding := fun _ h =>
  ⟨h.lower_tail_sup, fun i => h.iterate i.succ_pos, h.iterated_99_composition, fun _ _ _ _ => h.iterate_monotone_in_exponent_height_bounds_transfer, fun _ _ _ _ hx hy =>
    ⟨h.c_plus_8_le_C hx hy, h.entropy_subadditive hx hy, h.two_pow_q_le_C hx hy, h.two_pow_le_next_iterate hx, h.factorial_le_iterate_succ_iterate_growth_coefficient hx, h.iterate_bound_apply_g hx⟩, h.billion_le_triple_iterate,
    fun _ _ _ => h.iterate_bound_to_lift, fun i _ hij => h.lift_from_iterate_dominates i (h.iterate_monotone_exponent hij), fun _ hi => h.pow_99_iterate_bounded_by_f_omega hi,
    fun i j => ⟨h, h.iterate_f_omega_monotone i j⟩, fun _ _ hj => ⟨hj.lift, h.iterated_99_composition, hj.2⟩⟩

end bounded_height_framework.V.algebraic_independence_bounding
