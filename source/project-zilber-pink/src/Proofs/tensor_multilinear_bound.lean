module

public import Proofs.tree_weight_pushforward_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def theta_binary_valued (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem tensor_product_degree_factorization (T : compatible_family_truncated_gauge_approximation B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    nat_poly_bound_growth_bound_predicates m (T.loc_product_form_transfer u θ) = (T.nat_poly_bound_growth_bound_predicates m).loc_product_form_transfer (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [entropy_decomposition_determinant.nat_poly_bound_growth_bound_predicates, compatible_family_truncated_gauge_approximation.loc_product_form_transfer, compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Z) _ _ fun p => ?_
  simp only [Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem tensor_product_split_commute (T : compatible_family_truncated_gauge_approximation B Z W V X) (m ν : ℕ)
    (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.nat_poly_bound_growth_bound_predicates (m * ν)).loc_product_form_transfer (fun b z => (split m ν W).symm (u b (split m ν Z z)))
        (fun b z => θ b (split m ν Z z)) x =
      ((T.nat_poly_bound_growth_bound_predicates ν).nat_poly_bound_growth_bound_predicates m).loc_product_form_transfer u θ fun v => split m ν (X v) (x v) := by
  simp only [compatible_family_truncated_gauge_approximation.loc_product_form_transfer, compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => split m ν Z) _ _ fun z => ?_
  simp only [Equiv.piCongrRight_apply]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_)
  exact congrArg (fun w => T _ w _) (funext fun b => congrArg
    (fun q : Fin m × Fin ν => u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

private theorem factor_weighted_operator_expansion {J : Type} [Fintype J] [DecidableEq J] (T : compatible_family_truncated_gauge_approximation B Z W V X)
    (u : B → Z → W) (key : Z → J) (c : B → J → ℚ) : T.loc_product_form_transfer u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.loc_product_form_transfer u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [compatible_family_truncated_gauge_approximation.loc_product_form_transfer, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single fun b => key (z b)]
  · simp
  · intro γ _ hγ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hγ
    exact mul_eq_zero_of_right _
      (mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (ite_eq_right hb.symm)) _)
  · simp

private def count_occurrences_fin [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem asymptotic_inequality_deduction {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => c * (Real.log (m + 1) / m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
  refine sub_nonpos.1 (ge_of_tendsto h1 ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hm)]
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : valuation_class_entropy_decomposition_determinant_3 Q) {T : compatible_family_truncated_gauge_approximation B Z W V X}
  (y : V → Q)

private theorem bound_from_scaled_multilinear {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, theta_binary_valued θ →
    (T.nat_poly_bound_growth_bound_predicates m).loc_product_form_transfer u θ ≠ 0 → F.val (approx_of_leq_R ((T.nat_poly_bound_growth_bound_predicates m).loc_product_form_transfer u θ) y) ≤ m * s) (u : B → Z → W)
    (θ : B → Z → ℚ) (h0 : T.loc_product_form_transfer u θ ≠ 0) :
    F.val (approx_of_leq_R (T.loc_product_form_transfer u θ) y) ≤ s := by
  classical
  refine asymptotic_inequality_deduction (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have h1 := entropy_decomposition_determinant.tensor_power_nonzero h0 m
  rw [← F.pow]
  rw [tensor_product_degree_factorization, funext₂ fun b (z : Fin m → Z) =>
      ((prod_fiberwise univ z fun i => θ b (z i)).symm.trans (prod_congr rfl fun a _ =>
        (prod_congr rfl fun i hi => congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (count_occurrences_fin z a : ℕ)),
    factor_weighted_operator_expansion _ _ count_occurrences_fin fun b k => ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.sum_beta_bound _ y (s := m * s) (fun γ hγ => ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    exact h m hm _ _ (fun _ _ => (ite_eq_or_eq _ _ _).symm) (smul_ne_zero_iff.1 hγ).2
  · push_cast [Fintype.card_fun, Fintype.card_fin, Real.log_pow]
    linarith

theorem scaled_bound_trivial {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, theta_binary_valued θ →
    (T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ ≠ 0 → F.val (approx_of_leq_R ((T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ ≠ 0) :
    F.val (approx_of_leq_R ((T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ) y) ≤ ν * s := by
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using val_bound_by_g_times_log_card F ((T.nat_poly_bound_growth_bound_predicates 0).loc_product_form_transfer u θ) y
  refine bound_from_scaled_multilinear F y (fun m hm u' θ' hz kernel_nonzero => ?_) u θ h0
  have one_point_weighted_sum_probabilistic_independence_bounds := equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => split m ν (X v)) (tensor_product_split_commute T m ν u' θ')
  rw [← F.congr one_point_weighted_sum_probabilistic_independence_bounds y]
  exact (h _ (Nat.mul_pos hm hν) _ _ (fun b z => hz b _) (one_point_weighted_sum_probabilistic_independence_bounds.2.lift_zmod_equidistribution_approximation.equiv_nonzero_T kernel_nonzero)).trans_eq
    (by push_cast; ring)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.convex_approximation_information_bounds
