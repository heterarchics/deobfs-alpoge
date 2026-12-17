module

public import Proofs.structured_sum_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def theta_binary_valued (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem tensor_product_compatibility (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    power_2 m (T.weighted_sum_eval_weighted_sum_operations u θ) = (T.power_2 m).weighted_sum_eval_weighted_sum_operations (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [power_2, good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, good_tuple_structure_truncated_gauge_approximation.power_2, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_ : B) (_ : Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem tensor_iterated_split (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (m ν : ℕ) (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.power_2 (m * ν)).weighted_sum_eval_weighted_sum_operations (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.power_2 ν).power_2 m).weighted_sum_eval_weighted_sum_operations u θ fun v => split m ν (X v) (x v) := by
  simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, good_tuple_structure_truncated_gauge_approximation.power_2]
  rw [← (Equiv.piCongrRight fun _ : B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]

private theorem expand_coefficient_function_as_sum {J : Type} [Fintype J] [DecidableEq J] (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (u : B → Z → W)
    (key : Z → J) (c : B → J → ℚ) : T.weighted_sum_eval_weighted_sum_operations u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.weighted_sum_eval_weighted_sum_operations u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp

private def count_occurrences_fin [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem product_as_power_of_counts [DecidableEq Z] {m : ℕ} (f : Z → ℚ) (z : Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a ^ (count_occurrences_fin z a : ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl

private theorem limit_inequality_a_le_b {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have nonvanishing_log_representation : Tendsto (fun m : ℕ => Real.log (m + 1) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ => b + c * (Real.log (m + 1) / m)) atTop (𝓝 b) := by
    simpa using (nonvanishing_log_representation.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : valuation_class_entropy_decomposition_determinant_2 Q) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (y : V → Q)

private theorem valuation_bound_from_scaled_bound {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, theta_binary_valued θ → (T.power_2 m).weighted_sum_eval_weighted_sum_operations u θ ≠ 0 →
    F.val (mk_valuation_data_entropy_decomposition_determinant ((T.power_2 m).weighted_sum_eval_weighted_sum_operations u θ) y) ≤ m * s) (u : B → Z → W) (θ : B → Z → ℚ) (h0 : T.weighted_sum_eval_weighted_sum_operations u θ ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (T.weighted_sum_eval_weighted_sum_operations u θ) y) ≤ s := by
  classical
  refine limit_inequality_a_le_b (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have hsum := tensor_product_compatibility T u θ m
  simp only [product_as_power_of_counts] at hsum
  rw [expand_coefficient_function_as_sum (T.power_2 m) _ count_occurrences_fin fun b τ => ∏ a, θ b a ^ (τ a : ℕ)] at hsum
  have hle := F.max_coeff_sum_le _ y (s := m * s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ entropy_decomposition_determinant.tensor_power_nonzero_in_good_family h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle

theorem valuation_degree_bound_convex_approximation_information_bounds {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, theta_binary_valued θ → (T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ ≠ 0 →
    F.val (mk_valuation_data_entropy_decomposition_determinant ((T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ) y) ≤ ν * s) (ν : ℕ) (u : B → (Fin ν → Z) → Fin ν → W)
    (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ ≠ 0) : F.val (mk_valuation_data_entropy_decomposition_determinant ((T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ) y) ≤ ν * s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using val_bound_by_log_card_sum F ((T.power_2 0).weighted_sum_eval_weighted_sum_operations u θ) y
  refine valuation_bound_from_scaled_bound F y (fun m hm u' θ' hθ k_nonneg_2 => ?_) u θ h0
  have hequiv := equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => split m ν (X v)) (tensor_iterated_split T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.project_x.ne_zero_of_equiv k_nonneg_2)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
