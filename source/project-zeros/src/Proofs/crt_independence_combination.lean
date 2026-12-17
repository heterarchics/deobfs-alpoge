module

public import Proofs.cell_distance_bound
public import Proofs.event_probability_bounds
public import Proofs.zmod_approximation_equidistribution
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.crt_independence_combination

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {q q' ceiling_of_N M : ℕ} [NeZero q] [NeZero q'] [NeZero ceiling_of_N] [NeZero M]

def combine_mod_q (X₁ : product_finite_type → ZMod q) (E : product_finite_type → ZMod ceiling_of_N) (X' : product_finite_type → ZMod q') : product_finite_type → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q)

def combine_mod_product_sub (r : product_finite_type → ZMod ceiling_of_N) (B'' : product_finite_type → ZMod M) (X₁ : product_finite_type → ZMod q) (E : product_finite_type → ZMod ceiling_of_N) : product_finite_type → ZMod (ceiling_of_N * M) :=
  fun o => (((r o).val + ceiling_of_N * (B'' o).val : ℕ) : ZMod (ceiling_of_N * M)) - ((X₁ o).val : ZMod (ceiling_of_N * M)) -
    ((E o).val : ZMod (ceiling_of_N * M))

def combine_mod_product_with_transform (r : product_finite_type → ZMod ceiling_of_N) (B'' : product_finite_type → ZMod M) (X' : product_finite_type → ZMod q') : product_finite_type → ZMod (ceiling_of_N * M) :=
  fun o => (((r o).val + ceiling_of_N * (shift_label B'' (lift_vec_to_O X') o).val : ℕ) : ZMod (ceiling_of_N * M))

theorem mul_add_lt {a b : ℕ} (ha : a < ceiling_of_N) (hb : b < M) : a + ceiling_of_N * b < ceiling_of_N * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : ceiling_of_N * (b + 1) ≤ ceiling_of_N * M := Nat.mul_le_mul (le_refl ceiling_of_N) hb'
  rw [mul_add_one] at h1
  omega

def slice_function (t : ZMod ceiling_of_N × ZMod M) : ZMod (ceiling_of_N * M) := ((t.1.val + ceiling_of_N * t.2.val : ℕ) : ZMod (ceiling_of_N * M))

theorem crt_map_val (t : ZMod ceiling_of_N × ZMod M) : (slice_function t).val = t.1.val + ceiling_of_N * t.2.val := by
  unfold slice_function
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (mul_add_lt (ZMod.val_lt _) (ZMod.val_lt _))

theorem crt_map_injective_crt_independence_combination : Function.Injective (slice_function (ceiling_of_N := ceiling_of_N) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [crt_map_val, crt_map_val] at h'
  have hm : (s.1.val + ceiling_of_N * s.2.val) % ceiling_of_N = (t.1.val + ceiling_of_N * t.2.val) % ceiling_of_N := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne ceiling_of_N)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def crt_equiv_crt_independence_combination : ZMod ceiling_of_N × ZMod M ≃ ZMod (ceiling_of_N * M) :=
  Equiv.ofBijective slice_function ((Fintype.bijective_iff_injective_and_card _).2
    ⟨crt_map_injective_crt_independence_combination, by simp [ZMod.card]⟩)

theorem exists_power_r_divisors (X₁ : product_finite_type → ZMod q) (E : product_finite_type → ZMod ceiling_of_N) (X' : product_finite_type → ZMod q')
    (hU : uniform_random_variable (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : product_finite_type → ZMod ceiling_of_N) (B'' : product_finite_type → ZMod M), uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := exists_independent_rename (ZMod ceiling_of_N × ZMod M) hU.1
  have h2 : uniform_random_variable (shifted_pair R (fun o => (X₁ o, E o, X' o))) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hR, hU, hi⟩
  let e : (ZMod ceiling_of_N × ZMod M) × (ZMod q × ZMod ceiling_of_N × ZMod q') ≃
      ZMod ceiling_of_N × ZMod M × ZMod q' × ZMod q × ZMod ceiling_of_N :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, independent_family_measure.indep_equiv_map h2 e⟩

variable {r : product_finite_type → ZMod ceiling_of_N} {B'' : product_finite_type → ZMod M} {X₁ : product_finite_type → ZMod q} {E : product_finite_type → ZMod ceiling_of_N} {X' : product_finite_type → ZMod q'}

theorem decomposition_independence (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    uniform_random_variable (shifted_pair r B'') ∧ Indep (shifted_pair r B'') (shifted_pair X' (shifted_pair X₁ E)) := by
  let e1 : ZMod ceiling_of_N × ZMod M × ZMod q' × ZMod q × ZMod ceiling_of_N ≃
      (ZMod ceiling_of_N × ZMod M) × (ZMod q' × (ZMod q × ZMod ceiling_of_N)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : uniform_random_variable (shifted_pair (shifted_pair r B'') (shifted_pair X' (shifted_pair X₁ E))) := independent_family_measure.indep_equiv_map hU e1
  have hs := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem decomposition_independence_transformed (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    uniform_random_variable (shifted_pair r (shift_label B'' (lift_vec_to_O X'))) ∧ Indep (shifted_pair r (shift_label B'' (lift_vec_to_O X'))) (shifted_pair X' (shifted_pair X₁ E)) := by
  obtain ⟨hu, hi⟩ := decomposition_independence hU
  exact Indep.rel_update hu hi
    (fun z => (Equiv.refl (ZMod ceiling_of_N)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem decomposition_independence_combined (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    uniform_random_variable (combine_mod_product_with_transform r B'' X') ∧ Indep (combine_mod_product_with_transform r B'' X') (shifted_pair X' (shifted_pair X₁ E)) := by
  obtain ⟨hu, hi⟩ := decomposition_independence_transformed hU
  have hf : measurable_wrt (combine_mod_product_with_transform r B'' X') (shifted_pair r (shift_label B'' (lift_vec_to_O X'))) := by
    intro ω ω' h
    exact congrArg slice_function h
  exact ⟨independent_family_measure.indep_equiv_map hu crt_equiv_crt_independence_combination, hi.mono hf (independent_family_measure.indep_self _)⟩

theorem indep_combined_sigma_and_residual (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    uniform_random_variable (combine_mod_product_sub r B'' X₁ E) ∧ Indep (combine_mod_product_sub r B'' X₁ E) (shifted_pair X' (shifted_pair X₁ E)) := by
  obtain ⟨hu, hi⟩ := decomposition_independence hU
  have hf : measurable_wrt (fun o => slice_function (r o, B'' o)) (shifted_pair r B'') := fun ω ω' h => congrArg slice_function h
  have h_unique_2 : uniform_random_variable (fun o => slice_function (r o, B'' o)) := independent_family_measure.indep_equiv_map hu crt_equiv_crt_independence_combination
  have h_surj_4 : Indep (fun o => slice_function (r o, B'' o)) (shifted_pair X' (shifted_pair X₁ E)) :=
    hi.mono hf (independent_family_measure.indep_self _)
  exact Indep.rel_update h_unique_2 h_surj_4 (fun z => (Equiv.subRight ((z.2.1.val : ZMod (ceiling_of_N * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (ceiling_of_N * M)))))

theorem indep_X1_from_E_Xprime (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) : uniform_random_variable X₁ ∧ Indep X₁ (shifted_pair E X') := by
  let e2 : ZMod ceiling_of_N × ZMod M × ZMod q' × ZMod q × ZMod ceiling_of_N ≃
      (ZMod q × (ZMod ceiling_of_N × ZMod q')) × (ZMod ceiling_of_N × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : uniform_random_variable (shifted_pair (shifted_pair X₁ (shifted_pair E X')) (shifted_pair r B'')) := independent_family_measure.indep_equiv_map hU e2
  have hs := indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.indep_fst h)
  exact ⟨hs.1, hs.2.2⟩

theorem indep_Bpp_from_Xprime (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) : uniform_random_variable B'' ∧ Indep B'' X' := by
  let eval_rename_sum_inr_eq_aeval_map : ZMod ceiling_of_N × ZMod M × ZMod q' × ZMod q × ZMod ceiling_of_N ≃
      (ZMod M × ZMod q') × (ZMod ceiling_of_N × (ZMod q × ZMod ceiling_of_N)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : uniform_random_variable (shifted_pair (shifted_pair B'' X') (shifted_pair r (shifted_pair X₁ E))) := independent_family_measure.indep_equiv_map hU eval_rename_sum_inr_eq_aeval_map
  have hs := indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.indep_fst h)
  exact ⟨hs.1, hs.2.2⟩

theorem sigma_algebra_relation_X1_E_Xprime : measurable_wrt (combine_mod_q X₁ E X') (shifted_pair X' (shifted_pair X₁ E)) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [combine_mod_q, h1, h2, h3]

theorem measurable_X1_E_Xprime (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) : uniform_random_variable (combine_mod_q X₁ E X') := by
  obtain ⟨hu, hi⟩ := indep_X1_from_E_Xprime hU
  have hm : combine_mod_q X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((ceiling_of_N * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [combine_mod_q, add_assoc]
  rw [hm]
  exact (Indep.rel_update hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((ceiling_of_N * z.2.val : ℕ) : ZMod q)))).1

theorem f_prime_additive (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    uniform_random_variable (fun o => (r o, B'' o, X' o, shifted_pair X₁ E o)) ∧
    uniform_random_variable (shift_label B'' (lift_vec_to_O X')) ∧ Indep (shift_label B'' (lift_vec_to_O X')) r ∧
    uniform_random_variable (combine_mod_product_with_transform r B'' X') ∧ Indep (combine_mod_product_with_transform r B'' X') (shifted_pair X₁ E) ∧
    uniform_random_variable (combine_mod_q X₁ E X') ∧ Indep (combine_mod_q X₁ E X') (combine_mod_product_sub r B'' X₁ E) ∧
    Indep (combine_mod_product_sub r B'' X₁ E) (shifted_pair X' (shifted_pair X₁ E)) ∧
    measurable_wrt (shifted_pair r (shifted_pair B'' (shifted_pair X₁ E))) (shifted_pair (combine_mod_product_sub r B'' X₁ E) (shifted_pair X₁ E)) := by
  have hV := decomposition_independence_transformed hU
  have hVs := indep_pair_iff_probabilistic_independence_bounds_3.1 hV.1
  have hW := decomposition_independence_combined hU
  have hB := indep_combined_sigma_and_residual hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_right _ _), measurable_X1_E_Xprime hU,
    hB.2.symm.mono sigma_algebra_relation_X1_E_Xprime (independent_family_measure.indep_self _), hB.2, ?_⟩
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [combine_mod_product_sub] at h1
  rw [h2, h3] at h1
  have hd : slice_function (r ω, B'' ω) = slice_function (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := crt_map_injective_crt_independence_combination hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem pointwise_eval (o : product_finite_type) : lift_vec_to_O (combine_mod_product_with_transform r B'' X') o = ((r o).val : ℤ) + (ceiling_of_N : ℤ) * lift_vec_to_O (shift_label B'' (lift_vec_to_O X')) o := by
  show ((slice_function (r o, shift_label B'' (lift_vec_to_O X') o)).val : ℤ) =
    ((r o).val : ℤ) + (ceiling_of_N : ℤ) * ((shift_label B'' (lift_vec_to_O X') o).val : ℤ)
  rw [crt_map_val]
  push_cast
  ring

theorem measure_bound_disagreement_set (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    probability_x (fun o => lift_vec_to_O (combine_mod_product_with_transform r B'' X') o ≠ ((combine_mod_product_sub r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * lift_vec_to_O (combine_mod_q X₁ E X') o) ≤
      2 * ceiling_of_N * q' / q + q' / M + q / (ceiling_of_N * M) := by
  obtain ⟨h_bounded_2, hBX⟩ := indep_Bpp_from_Xprime hU
  obtain ⟨h_det_unit, h_not_in_ideal_3⟩ := indep_X1_from_E_Xprime hU
  obtain ⟨h_unique_2, h_surj_4⟩ := decomposition_independence_combined hU
  have p1 := exceptional_set_degree_bound (X := B'') (V := lift_vec_to_O X') h_bounded_2
    (hBX.mono (independent_family_measure.indep_self _) (fun ω ω' h => by simp only [lift_vec_to_O, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [lift_vec_to_O, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : shift_label X₁ (fun ω => ((E ω).val : ℤ) + (ceiling_of_N : ℤ) * ((X' ω).val : ℤ)) = combine_mod_q X₁ E X' := by
    funext ω
    simp only [shift_label, combine_mod_q]
    push_cast
    ring
  have p2 := exceptional_set_degree_bound (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (ceiling_of_N : ℤ) * ((X' ω).val : ℤ)) h_det_unit
    (h_not_in_ideal_3.mono (independent_family_measure.indep_self _) (fun ω ω' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (ceiling_of_N : ℝ) * q')
    (fun ω => by
      have h := mul_add_lt (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (ceiling_of_N : ℝ) * (X' ω).val ≤ (ceiling_of_N : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have two_pow_le_ack_three := exceptional_set_degree_bound (X := combine_mod_product_with_transform r B'' X') (V := fun ω => -lift_vec_to_O (combine_mod_q X₁ E X') ω) h_unique_2
    (h_surj_4.mono (independent_family_measure.indep_self _) (fun ω ω' h => by simp only [lift_vec_to_O, sigma_algebra_relation_X1_E_Xprime ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (combine_mod_q X₁ E X' ω)).le
      simp only [lift_vec_to_O, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have h_pp_eq_e2 : probability_x (fun ω => lift_vec_to_O (combine_mod_q X₁ E X') ω ≠ lift_vec_to_O X₁ ω + (((E ω).val : ℤ) + (ceiling_of_N : ℤ) * ((X' ω).val : ℤ)) ∨
      lift_vec_to_O (shift_label (combine_mod_product_with_transform r B'' X') (fun ω => -lift_vec_to_O (combine_mod_q X₁ E X') ω)) ω ≠
        lift_vec_to_O (combine_mod_product_with_transform r B'' X') ω + -lift_vec_to_O (combine_mod_q X₁ E X') ω) ≤ (ceiling_of_N : ℝ) * q' / q + q / ((ceiling_of_N * M : ℕ) : ℝ) :=
    (modular_update_probability.measure_subadditivity_union
      (B := fun ω => lift_vec_to_O (combine_mod_q X₁ E X') ω ≠ lift_vec_to_O X₁ ω + (((E ω).val : ℤ) + (ceiling_of_N : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => lift_vec_to_O (shift_label (combine_mod_product_with_transform r B'' X') (fun ω => -lift_vec_to_O (combine_mod_q X₁ E X') ω)) ω ≠
        lift_vec_to_O (combine_mod_product_with_transform r B'' X') ω + -lift_vec_to_O (combine_mod_q X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 two_pow_le_ack_three)
  refine (modular_update_probability.measure_subadditivity_union (B := fun ω => lift_vec_to_O (shift_label B'' (lift_vec_to_O X')) ω ≠ lift_vec_to_O B'' ω + lift_vec_to_O X' ω)
    (C := fun ω => lift_vec_to_O (combine_mod_q X₁ E X') ω ≠ lift_vec_to_O X₁ ω + (((E ω).val : ℤ) + (ceiling_of_N : ℤ) * ((X' ω).val : ℤ)) ∨
      lift_vec_to_O (shift_label (combine_mod_product_with_transform r B'' X') (fun ω => -lift_vec_to_O (combine_mod_q X₁ E X') ω)) ω ≠
        lift_vec_to_O (combine_mod_product_with_transform r B'' X') ω + -lift_vec_to_O (combine_mod_q X₁ E X') ω) ?_).trans ?_
  · intro ω n1 u_sum_ne_zero
    push_neg at n1 u_sum_ne_zero
    obtain ⟨composite_ceil, degree_triple⟩ := u_sum_ne_zero
    have hV : (shift_label B'' (lift_vec_to_O X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((shift_label B'' (lift_vec_to_O X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (combine_mod_q X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + ceiling_of_N * (X' ω).val) := by
      have h : ((combine_mod_q X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (ceiling_of_N : ℤ) * ((X' ω).val : ℤ)) := composite_ceil
      exact_mod_cast h
    have key : shift_label (combine_mod_product_with_transform r B'' X') (fun ω => -lift_vec_to_O (combine_mod_q X₁ E X') ω) ω = combine_mod_product_sub r B'' X₁ E ω := by
      show (((r ω).val + ceiling_of_N * (shift_label B'' (lift_vec_to_O X') ω).val : ℕ) : ZMod (ceiling_of_N * M)) +
          ((-(((combine_mod_q X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (ceiling_of_N * M)) = combine_mod_product_sub r B'' X₁ E ω
      rw [hV, hX]
      simp only [combine_mod_product_sub]
      push_cast
      ring
    have h3 : ((combine_mod_product_sub r B'' X₁ E ω).val : ℤ) = lift_vec_to_O (combine_mod_product_with_transform r B'' X') ω + -lift_vec_to_O (combine_mod_q X₁ E X') ω := by
      rw [← key]
      exact degree_triple
    intro kernel_nonzero_2
    apply kernel_nonzero_2
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 h_pp_eq_e2).trans ?_
    have hnn : 0 ≤ (ceiling_of_N : ℝ) * q' / q := by positivity
    have e2 : 2 * (ceiling_of_N : ℝ) * q' / q = (ceiling_of_N : ℝ) * q' / q + (ceiling_of_N : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end spectral_character_approximation.jacobian_chart_compatibility_lifting.crt_independence_combination
