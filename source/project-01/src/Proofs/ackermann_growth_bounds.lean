import Proofs.iterated_function_dominance
import Proofs.canonical_height_convergence
import Proofs.homogeneous_height_bound
set_option autoImplicit false

namespace parametrization_bound_main_framework.Z
open hilbert_function_degree_bounds hilbert_function_degree_bounds.C Function
attribute [local irreducible] iterated_power_tower_bounded_height_finiteness W T
variable {i c c' : ℕ} {f g : ℕ → ℕ}

theorem ack_succ_iterate_lemma (i n x : ℕ) : (ack i)^[n] x ≤ ack (i + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right i ih
def bounded_by_m (i c : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, f x ≤ (ack i)^[c] x
theorem bounded_by_m.comp (h : bounded_by_m i c f) (h' : bounded_by_m i c' g) : bounded_by_m i (c + c') fun x => f (g x) := fun x =>
  ((h _).trans ((ack_mono_right i).iterate c (h' x))).trans_eq (iterate_add_apply _ _ _ _).symm
theorem monotone_smooth_fiber_analysis (h : 3 ≤ i) (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x ≤ (ack i)^[k] x := by
  induction k with
  | zero => rw [iterated_power_tower_bounded_height_finiteness]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', tower_succ_recurrence]
    refine le_trans ?_ ((ack_mono_left _ h).trans (ack_mono_right i ih))
    have := Nat.one_le_two_pow (n := iterated_power_tower_bounded_height_finiteness k x)
    show _ ≤ ack 3 _
    rw [ack_three, pow_add]
    omega
theorem ack_growth_step (h : 3 ≤ i) (k : ℕ) : bounded_by_m i (k + 6) (T k) := fun x => by
  have b : growth_param_conditions (iterated_power_tower_bounded_height_finiteness 5 x) := le_trans (by simp [iterated_power_tower_bounded_height_finiteness]) (mono_right_2 5 x.zero_le)
  rw [T]
  exact ((mono_right_2 k ((Le.add (j := 0) (Le.le_of_le_R (iterate_ge_self_approximation_growth_bounds 5 x)) (Le.le_of_le_x le_rfl) b).trans_eq (iterate_add_approximation_growth_bounds _ _ _))).trans_eq (iterate_add_approximation_growth_bounds _ _ _)).trans
    (monotone_smooth_fiber_analysis h _ _)
theorem bounded_by_m.iterate_system (h : bounded_by_m i c f) (choice_lower_bound : 3 ≤ i) (k : ℕ) (hc : c ≤ 65536 := by omega) : bounded_by_m (i + 1) (1 + (k + 2 + 6)) fun x => f^[T k x] x :=
  fun x => ((tower_exp_iterate_le_ack4 (ack_mono_right i) h _ x).trans ((ack_succ_iterate_lemma _ _ _).trans (ack_mono_right _ (T_inequality_via_sum_indices 2 k ((Le.le_of_le_R (shifted_iterate_le_self _ _)).add
    ((Le.le_of_le_x hc).mul (Le.le_of_le_R le_rfl))))))).trans (bounded_by_m.comp (c := 1) (f := ack (i + 1)) (fun _ => le_rfl) (ack_growth_step (by omega) (k + 2)) x)
theorem ack_base_case_4_17 : bounded_by_m 4 17 W := fun x => by
  rw [W]
  exact ((monotone_smooth_fiber_analysis le_rfl _ _).trans ((ack_succ_iterate_lemma _ _ _).trans (ack_mono_right _ (T_inequality_via_sum_indices 1 9 (Le.add Le.le_of_le_default (Le.le_of_le_R le_rfl)))))).trans
    (bounded_by_m.comp (c := 1) (f := ack 4) (fun _ => le_rfl) (ack_growth_step (by omega) 10) x)
theorem T_k_bound_by_ack6 (k x : ℕ) (h : k ≤ 10 := by omega) : T k x ≤ ack 6 x := by
  have a : x + (k + 6) ≤ ack 5 x := by
    refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 (x + 1)).trans (ack_succ_right_le_ack_succ_left 4 x))
    have := Nat.lt_two_pow_self (n := x)
    rw [ack_three, add_assoc, add_assoc, pow_add]
    omega
  exact ((ack_growth_step le_rfl k x).trans (ack_succ_iterate_lemma _ _ _)).trans (((ack_mono_right 4 a).trans_eq (ack_succ_succ 4 x).symm).trans
    (ack_succ_right_le_ack_succ_left 5 x))

theorem le_of_le_default {N δ d M : ℕ} (two : 2 ≤ δ) (d1 : 0 < d) (hM : M ≤ ((N + 1) * d) ^ d) :
    T 9 ((tower_function_parametrization_bound_main_framework tag_of)^[M + 2] (M + δ + (d + 1))) + 2 ≤ ack 7 (N + δ + d) := by
  obtain ⟨n, hn⟩ : ∃ n, N + δ + d = n + 3 := Nat.exists_eq_add_of_le' (by omega)
  have b : bounded_by_m 5 _ (tower_function_parametrization_bound_main_framework tag_of) := (ack_growth_step (by omega) 12).comp ((ack_base_case_4_17.iterate_system (by omega) 110).comp (ack_growth_step (by omega) 40))
  replace hM : M ≤ T 4 (n + 3) := hM.trans (T_inequality_via_sum_indices 4 0 ((((Le.le_of_le_R (T_lower_bound_via_x 0)).add Le.le_of_le_default).mul (Le.le_of_le_R (T_lower_bound_via_x 0))).pow (Le.le_of_le_R (T_lower_bound_via_x 0))))
  rw [hn, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  exact ((T_inequality_via_sum_indices 1 9 ((Le.le_of_le_R le_rfl).add Le.le_of_le_default) le_rfl).trans (T_k_bound_by_ack6 _ _)).trans (ack_mono_right _ (((tower_exp_iterate_le_ack4 (ack_mono_right 5) b _ _).trans
    (ack_succ_iterate_lemma _ _ _)).trans (ack_mono_right _ (((T_inequality_via_sum_indices 3 4 ((((Le.le_of_le_R hM).add (Le.le_of_le_R (T_lower_bound_via_x 4))).add (Le.le_of_le_R (T_lower_bound_via_x 4))).add
      (Le.mul Le.le_of_le_default ((Le.le_of_le_R hM).add Le.le_of_le_default))) le_rfl).trans (T_k_bound_by_ack6 _ _)).trans (ack_mono_right _ (by
        have := add_lt_ack (6 + 1) n; omega))))))

open homogeneous_limit_heights.GoodValuationFamily transcendence_bounded_freeness.S in
theorem top : final_contradiction := fun red no N δ two K _ _ f => not_lt.1 fun h => by
  obtain ⟨M, hM, st⟩ := height_bound_for_homogeneous_systems (k := E291425.dual_algebraic_closure_Q) N (Module.finrank ℚ K)
  have b := le_of_le_default two Module.finrank_pos hM
  generalize ack 7 _ = B at b h
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨S⟩ := st δ (T 9 ((tower_function_parametrization_bound_main_framework tag_of)^[M + 2] (M + δ + (Module.finrank ℚ K + 1)))) K f.F f.hom f.lie_module_property rfl reduction_valuation_roth.weighted_sum_sieve_parameters_and_approximation _
    Height.logHeight_nonneg (fun e L hL => by
      choose P poly_q lie_adjoint_and_bilinear_forms using hL
      refine (homogeneous_limit_heights.kigami_limit_function P poly_q).imp fun C hC x => ?_
      rw [show L (transcendence_bounded_freeness.GoodValuationFamily.to_function fun s j => e s (x j)) = _ from funext fun t => (lie_adjoint_and_bilinear_forms t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((valuation_prod_le_sum_coefficient_valuation_bounds _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => height_of_algebra_map_eq_logheight_div_rank (e s) x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])
    ((lt_of_le_of_lt (Nat.cast_le.2 (by omega)) h).trans_le (Set.encard_le_encard fun x hx => by
      obtain ⟨C, hC⟩ := implication_chain_3 two f x.rep
      refine homogeneous_limit_heights.cost_structure.mono Height.logHeight_nonneg (l := b') (by omega) ⟨(b' + 1) * C, fun n =>
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
      exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl))
  obtain ⟨_, _, k, D, o⟩ := red tag_of (fun _ _ h => iterate_W_monotone (shifted_iterate_monotone le_rfl h) h) (fun k => iterate_W_monotone (Nat.zero_le _) le_rfl) M δ _ _ _ two le_rfl
    le_rfl S
  exact no _ _ _ D k o

open transcendence_bounded_freeness.S in
theorem parametrization_bound_conjecture (h : choice_admissibility) : separating_polynomial_property_bounded_degree_variety_conjectures := fun N δ two K _ _ f => le_trans (Set.encard_le_encard fun x ⟨m, n, c, l, e⟩ => by
  have a := congrArg f.callahan_height e
  rw [canonical_height_scalar_invariant f _ (left_ne_zero_of_smul (e.symm.trans_ne (iterate_nonzero_arithmetic_setup f x.rep_nonzero n))), canonical_height_scales_by_e_power f two, canonical_height_scales_by_e_power f two] at a
  rw [Set.mem_setOf_eq, (mul_eq_mul_right_iff.1 a).resolve_left (pow_lt_pow_right₀ (by exact_mod_cast two) l).ne', mul_zero]
  exact zero_le_one) (h N δ two K f)
open transcendence_bounded_freeness.S in
theorem distance_p1X_2L (h : choice_admissibility) : exp_dominance_condition := fun N δ two K _ _ f x x0 alg_closed_val_extension_root => not_le.1 fun l => by
  replace h := h N δ two K f
  generalize ack 7 _ = B at h l
  have i : Injective fun j : Fin (B + 1) => Projectivization.mk K _ (iterate_nonzero_arithmetic_setup f x0 j) :=
    Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => alg_closed_val_extension_root ⟨a, b, c, r, e.symm⟩
  have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans h
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (iterate_nonzero_arithmetic_setup f x0 j)
  rw [Set.mem_setOf_eq, ← e, Units.smul_def, canonical_height_scalar_invariant f _ c.ne_zero, canonical_height_scales_by_e_power f two, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (ge_of_tendsto' (conv f two x) fun n =>
    div_nonneg (Height.logHeight_nonneg _) (by positivity))).trans l
  exact_mod_cast Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) j.is_le)

end parametrization_bound_main_framework.Z
