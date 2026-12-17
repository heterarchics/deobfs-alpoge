module

public import Proofs.gauss_sum_weighted_mean

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open normed_smul_metric_space probabilistic_independence_bounds Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω δ => E δ ω)
include hE

theorem subadditivity_of_weighted_comb {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    normed_smul_metric_space.inner_product_form h (𝒥.comb E b) + ∑ x ∈ S, normed_smul_metric_space.inner_product_form h (𝒥.comb E (P x)) ≤
      normed_smul_metric_space.inner_product_form h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.construction_additive E (P x) _ hE]
    linarith [inner_add_le_right h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem cardinality_weighted_comb_bound_row_ops_weighted_comb_2 (kernel_nonzero_3 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, distance_p1X_2L α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * submodule_x η b w ≤ normed_smul_metric_space.inner_product_form (canonical_cone_element T (fun v => 𝒥.comb (span_single E α γ v) w) s) (𝒥.comb (span_single E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (span_single E α γ t) b = 𝒥.comb E b := fun t =>
    comb_invariant_single_row_update hE kernel_nonzero_3 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (inner_product_weighted_mean_lower_bound T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, weighted_sum_bilinear_form 𝒥 (single_row_update_preserves_independence hE kernel_nonzero_3 v), bilinear_form_symmetric_row_ops_weighted_comb]

theorem main_inequality_bound_row_ops_weighted_comb (kernel_nonzero_3 : α ≠ γ) (hK : 𝒥.variance_and_distance_property) (hη : 0 < η) (eta_bound : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ hi_embedding η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, distance_p1X_2L α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := canonical_cone_element T (fun v => 𝒥.comb (span_single E α γ v) w) s
    T.card * submodule_x η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * eval_option_pl_u η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L) / p) ≤
      normed_smul_metric_space.inner_product_form h (𝒥.comb (span_single E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2
  have parts : ∀ x, T.card * submodule_x η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * eval_option_pl_u η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L) / p ≤ normed_smul_metric_space.inner_product_form h (𝒥.comb (span_single E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have lower_step_map : ∀ l m, distance_p1X_2L α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [difference_operator_additive, hb, difference_operator_finite_sum, P, difference_operator_homogeneous, difference_operator_on_swap_pair kernel_nonzero_3, zero_add]
    have := comb_main_bound 𝒥 hE kernel_nonzero_3 hK hη eta_bound x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [lower_step_map]; positivity)
      (by
        rw [lower_step_map]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : submodule_x η w w = submodule_x η b w + ∑ x, submodule_x η (P x) w := by
    nth_rw 1 [hw]
    rw [bilinear_form_additive_left, bilinear_form_sum_additivity]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * eval_option_pl_u η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * eval_option_pl_u η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have weighted_summable_submodule := subadditivity_of_weighted_comb 𝒥 (single_row_update_preserves_independence hE kernel_nonzero_3 s) Finset.univ b P h
  rw [← hw] at weighted_summable_submodule
  have := cardinality_weighted_comb_bound_row_ops_weighted_comb_2 𝒥 hE kernel_nonzero_3 hb w T s
  rw [norm, mul_add]
  linarith

theorem comb_energy_bound (hη : 0 < η) (eta_bound : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hi_embedding η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : normed_smul_metric_space.norm_from_origin (𝒥.comb E (lift_to_QD η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (comb_weighted_sum_bound 𝒥 hE (sqrt_two_pow_j_inv_nonneg hη eta_bound) (le_one_row_ops_weighted_comb_2 hη eta_bound) _).trans ?_
  gcongr
  have sequence_finset : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_upper_bound hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left sequence_finset (by positivity))
  simp only [Fintype.sum_prod_type, lift_to_QD, NNReal.coe_mul, lo_toNNReal_coe_eq_self eta_bound fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem card_L_nonneg (hη : 0 < η) (eta_bound : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hi_embedding η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (lo_positive_row_ops_weighted_comb eta_bound (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_upper_bound hη (hl x hx).1).trans (hl x hx).2

theorem algebraic_inequality_lemma {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_support_finite_3 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
