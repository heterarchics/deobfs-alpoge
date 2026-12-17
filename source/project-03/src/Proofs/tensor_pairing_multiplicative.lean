module

public import Proofs.tensor_norm_entailment
public import Proofs.tagged_matrix_limit_convergence
public import Proofs.fiber_expansion_decomp

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem tensor_product_T_multiplicative (t : weighted_family B) (u : weighted_family A) (t' : weighted_family B') (u' : weighted_family A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (disjoint_sum_with_coupling s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem tensor_product_v_additive (t : weighted_family B) (u : weighted_family A) (t' : weighted_family B') (u' : weighted_family A') (K) (z) :
    (disjoint_sum_with_coupling s (t.mul t') (u.mul u') K).step_integral z =
      (t.step_integral (fun l => z (.inl (.inl l))) + u.step_integral fun l => z (.inr (.inl l))) +
        (t'.step_integral (fun l => z (.inl (.inr l))) + u'.step_integral fun l => z (.inr (.inr l))) :=
  (sum_selection_value ..).trans ((congrArg₂ (· + ·) (weighted_family.mul_expectation ..) (weighted_family.mul_expectation ..)).trans (add_add_add_comm ..))

private theorem mul_of_tensor_v_additive (t : weighted_family B) (u : weighted_family A) (t' : weighted_family B') (u' : weighted_family A') (k k') (z) :
    ((disjoint_sum_with_coupling s t u k).mul (disjoint_sum_with_coupling s t' u' k')).step_integral z =
      (t.step_integral (fun l => z (.inl (.inl l))) + u.step_integral fun l => z (.inl (.inr l))) +
        (t'.step_integral (fun l => z (.inr (.inl l))) + u'.step_integral fun l => z (.inr (.inr l))) :=
  (flat_instance_fiber_sigma.mul_expectation ..).trans (congrArg₂ (· + ·) (sum_selection_value ..) (sum_selection_value ..))

theorem tensor_product_ex_multiplicative (t : weighted_family B) (u : weighted_family A) (t' : weighted_family B') (u' : weighted_family A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (disjoint_sum_with_coupling s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (disjoint_sum_with_coupling s t u k).ex F G * (disjoint_sum_with_coupling s t' u' k').ex F G := by
  rw [← flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy]
  refine flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G ?_ ?_
  · refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact tensor_product_T_multiplicative s t u t' u' k k' z
    · rw [tensor_product_v_additive, mul_of_tensor_v_additive]
      rfl
  · refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((tensor_product_T_multiplicative ..).trans rfl)
    · rw [tensor_product_v_additive, mul_of_tensor_v_additive]
      rfl

theorem exp_log_card_product_splits [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem ex_zero_when_is_empty [IsEmpty A] (t u : weighted_family A) : (computable_pair_computable_function_closure_5_2 s t u).ex F G = 0 :=
  flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun _ => Fintype.sum_empty _)

theorem J_integral_formula (t u : weighted_family A) :
    computable_pair_computable_function_closure_5_2 s t u = (disjoint_sum_with_coupling s t u fun β α => finset_sum_zf (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem matrix_pairing_eq_up_decomposition {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) :
    onepoint_action s b a m = (disjoint_sum_with_coupling s (weighted_family.component_eval_map b) (weighted_family.component_eval_map a) fun β α => finset_sum_zf (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (disjoint_sum_with_coupling s (weighted_family.component_eval_map b) (weighted_family.component_eval_map a) k).up _) (funext₂ fun _ _ => prop_indicator_mul_c _)

theorem ex_multiplicative_in_product (t u : weighted_family A) (t' u' : weighted_family B) :
    (computable_pair_computable_function_closure_5_2 s (t.mul t') (u.mul u')).ex F G = (computable_pair_computable_function_closure_5_2 s t u).ex F G * (computable_pair_computable_function_closure_5_2 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [ex_zero_when_is_empty, ex_zero_when_is_empty, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [ex_zero_when_is_empty, ex_zero_when_is_empty F s G t', mul_zero]
  simp only [J_integral_formula, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, exp_log_card_product_splits, Prod.ext_iff, prop_indicator_and_mul]
  rw [tensor_product_ex_multiplicative F s G t u t' u' (fun β α => finset_sum_zf (β = α)) fun β α => finset_sum_zf (β = α), mul_mul_mul_comm]

theorem ex_of_pi_type_is_product (Y : P → flat_instance_indexed_norm_entropy_fiber) : (flat_instance_fiber_sigma.Sub_prod Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [flat_instance_indexed_norm_entropy_fiber.ex_formula_nonzero F G (flat_instance_fiber_sigma.sigma_nonzero_of_all_nonzero h), flat_instance_indexed_norm_entropy_fiber.ex_formula_nonzero F G (h _), flat_instance_fiber_sigma.sigma_weighted_count_sum F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (not_not.1 hp))]
    exact flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, weighted_family (ℬ p)) (u : ∀ p, weighted_family (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem tensor_T_decomposition_fiber_product_tensor_decomposition (z) : (disjoint_sum_with_coupling s (weighted_family.Sub_prod t) (weighted_family.Sub_prod u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem tensor_decomposition_fiber_product_tensor_decomposition (K) (z) : (disjoint_sum_with_coupling s (weighted_family.Sub_prod t) (weighted_family.Sub_prod u) K).step_integral z =
    ∑ p, ((t p).step_integral (fun l => z (.inl ⟨p, l⟩)) + (u p).step_integral fun l => z (.inr ⟨p, l⟩)) :=
  (sum_selection_value ..).trans ((congrArg₂ (· + ·) (weighted_family.pi_expectation ..) (weighted_family.pi_expectation ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem pi_bilinear_decomposition (z) : (flat_instance_fiber_sigma.Sub_prod fun p => disjoint_sum_with_coupling s (t p) (u p) (k p)).step_integral z =
    ∑ p, ((t p).step_integral (fun l => z ⟨p, .inl l⟩) + (u p).step_integral fun l => z ⟨p, .inr l⟩) :=
  (flat_instance_fiber_sigma.pi_expectation ..).trans (sum_congr rfl fun _ _ => sum_selection_value ..)

theorem ex_of_product_kernel_factors : (disjoint_sum_with_coupling s (weighted_family.Sub_prod t) (weighted_family.Sub_prod u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (disjoint_sum_with_coupling s (t p) (u p) (k p)).ex F G := by
  rw [← ex_of_pi_type_is_product]
  refine flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G ?_ ?_
  · refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact tensor_T_decomposition_fiber_product_tensor_decomposition s t u k z
    · rw [tensor_decomposition_fiber_product_tensor_decomposition, pi_bilinear_decomposition]
      rfl
  · refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((tensor_T_decomposition_fiber_product_tensor_decomposition ..).trans rfl)
    · rw [tensor_decomposition_fiber_product_tensor_decomposition, pi_bilinear_decomposition]
      rfl

theorem exp_card_product_factors (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem ex_pi_product_decomposition (t u : ∀ p, weighted_family (𝒜 p)) :
    (computable_pair_computable_function_closure_5_2 s (weighted_family.Sub_prod t) (weighted_family.Sub_prod u)).ex F G = ∏ p, (computable_pair_computable_function_closure_5_2 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [J_integral_formula, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, exp_card_product_factors s G h, funext_iff, prop_indicator_forall_prod, prod_mul_distrib]
    rw [ex_of_product_kernel_factors F s G t u fun _ β α => finset_sum_zf (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [ex_zero_when_is_empty, prod_eq_zero (mem_univ p) (ex_zero_when_is_empty ..)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
