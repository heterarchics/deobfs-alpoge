module

public import Proofs.zmod_lift_cardinality
public import Proofs.entropy_distance_bounds
public import Proofs.outer_measure_properties

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem approximation_error_bound_cone_approximation_reindexing {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → product_finite_type → D → ZMod q₁) {T : product_finite_type → Θ} (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T))
    (nonvanishing_log_representation : Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2)
    (F₀ : Fin (r + 1) × ν → product_finite_type → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → product_finite_type → D → Fin (q₁ / p ^ n))
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T))
    (hpr : probability_x (fun o => ∃ x j, X x o j ≠ lift_zmod_pair (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ))
    (l : Fin (r + 1)) :
    dist (kernel_quotient_path_construction W (shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
      (kernel_quotient_path_construction W (shifted_pair T (shifted_pair (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) ≤ S ^ (-14 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hp0 : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_frobenius_defect_eq : ∀ f f' : ZMod (p ^ n), ∀ q q' : Fin (q₁ / p ^ n),
      lift_zmod_pair (p ^ n) q₁ f q = lift_zmod_pair (p ^ n) q₁ f' q' → f = f' ∧ q = q' := by
    intro f f' q q' h
    have hlt : ∀ (g : ZMod (p ^ n)) (s : Fin (q₁ / p ^ n)), g.val + p ^ n * (s : ℕ) < q₁ := by
      intro g s
      have h1 : g.val < p ^ n := ZMod.val_lt _
      have h2 : (s : ℕ) + 1 ≤ q₁ / p ^ n := s.isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have boolean_component_weight := congrArg ZMod.val h
    simp only [lift_zmod_pair, ZMod.val_natCast_of_lt (hlt _ _)] at boolean_component_weight
    have hm := congrArg (· % p ^ n) boolean_component_weight
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    have hf : f = f' := ZMod.val_injective _ hm
    refine ⟨hf, Fin.ext ?_⟩
    rw [hm] at boolean_component_weight
    have := Nat.add_left_cancel boolean_component_weight
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  set p_adic_polynomial_bound_closure : product_finite_type → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o with z_l_product_formula
  set corrected_difference_map : product_finite_type → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    fun o => (T o, fun x j => lift_zmod_pair (p ^ n) q₁ (F₀ x o j) (Q x o j)) with h_diff_on_ball
  have existence_of_differentiable_determinant_function : Setoid.ker (shifted_pair T (shifted_pair (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = Setoid.ker corrected_difference_map := by
    ext a c
    change (T a, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x a), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x a)) =
      (T c, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x c), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x c)) ↔
        corrected_difference_map a = corrected_difference_map c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ := e
      simp only [h_diff_on_ball, e1, Prod.mk.injEq, true_and]
      funext x j
      rw [congrFun (congrFun e2 x) j, congrFun (congrFun eval_rename_sum_inr_eq_aeval_map x) j]
    · intro e
      simp only [h_diff_on_ball, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hh : ∀ (x : {x : Fin (r + 1) × ν // x.1 < l}) (j : D), F₀ x a j = F₀ x c j ∧ Q x a j = Q x c j := fun x j =>
        h_frobenius_defect_eq _ _ _ _ (congrFun (congrFun e2 x) j)
      simp only [Prod.mk.injEq, e1, true_and]
      exact ⟨funext fun x => funext fun j => (hh x j).1, funext fun x => funext fun j => (hh x j).2⟩
  have h_kernel_bound_2 : kernel_quotient_path_construction W (shifted_pair T (shifted_pair (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = kernel_quotient_path_construction W corrected_difference_map := by
    unfold kernel_quotient_path_construction
    rw [existence_of_differentiable_determinant_function]
  rw [h_kernel_bound_2]
  have h_lower_endpoint_bound : Loc p_adic_polynomial_bound_closure := hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1)
  have h_theta_3 : Loc corrected_difference_map := affine_theta_formula.1.comp fun z =>
    (z.2, fun (x : {x : Fin (r + 1) × ν // x.1 < l}) j => lift_zmod_pair (p ^ n) q₁ (z.1.1 x.1 j) (z.1.2 x.1 j))
  have hr : ∀ Y : product_finite_type → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁),
      (Set.range Y).ncard ≤ Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have g_nonzero_tau : (0 : ℝ) ≤ S ^ (-78 : ℝ) := by positivity
  have hτ1 : S ^ (-78 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hτ : probability_x (fun o => p_adic_polynomial_bound_closure o ≠ corrected_difference_map o) ≤ S ^ (-78 : ℝ) := by
    refine le_trans (sieve_projection_bounds.entropy_monotone_in_event fun o ho => ?_) hpr
    by_contra hc
    push_neg at hc
    apply ho
    simp only [z_l_product_formula, h_diff_on_ball, shifted_pair]
    congr 1
    funext x j
    exact hc x j
  refine le_trans (additive_combinatorics_sieve.dist_bound_by_agreement_fraction _ h_lower_endpoint_bound h_theta_3 (hr _) (hr _) g_nonzero_tau hτ1 hτ) ?_
  have log_bound_26 : Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) ≤ S ^ 2 := by
    have hcle : Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) ≤
        Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ (by
        simp only [Fintype.card_fun]
        exact Nat.pow_le_pow_right (pow_pos (Fintype.card_pos (α := ZMod q₁)) _) (Fintype.card_subtype_le fun x : Fin (r + 1) × ν => x.1 < l))
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁))) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · exact (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hcle)).trans nonvanishing_log_representation
  have h_log_nonneg_59 : 0 ≤ Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) :=
    Real.log_natCast_nonneg _
  set a : ℝ := S ^ (-14 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have a_le_sixteenth : a ≤ 1 / 16 := by
    have h1 : a ≤ S ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : S⁻¹ ≤ 1 / 16 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have power_shift_identity : S ^ (-42 : ℝ) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
    norm_num
  have pow_bound_le_2 : (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) ≤ a ^ 3 := by
    rw [← power_shift_identity, ← Real.rpow_mul hS0.le]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_cont_within : S ^ (-78 : ℝ) * Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)
      ≤ a ^ 3 := by
    have power_exponent_sum : S ^ (-78 : ℝ) * S ^ 2 = S ^ (-76 : ℝ) := by
      rw [← Real.rpow_natCast S 2, ← Real.rpow_add hS0]
      norm_num
    calc _ ≤ S ^ (-78 : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_left log_bound_26 g_nonzero_tau
      _ = S ^ (-76 : ℝ) := power_exponent_sum
      _ ≤ S ^ (-42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = a ^ 3 := power_shift_identity
  unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h
  have hsq : √(3 * (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) + S ^ (-78 : ℝ) *
      Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)) ≤ a / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  push_cast at hsq ⊢
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.cone_approximation_reindexing
