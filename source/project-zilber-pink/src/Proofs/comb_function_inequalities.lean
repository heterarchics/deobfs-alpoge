module

public import Proofs.algebraic_closure_embedding_3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open normed_smul_metric_space probabilistic_independence_bounds Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω δ => E δ ω)
include hE

theorem subadditivity_of_comb_function {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    normed_smul_metric_space.fin_sum_inclusion h (𝒥.comb E b) + ∑ x ∈ S, normed_smul_metric_space.fin_sum_inclusion h (𝒥.comb E (P x)) ≤
      normed_smul_metric_space.fin_sum_inclusion h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := normed_smul_metric_space.additive_pairing h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.additive_cone_pairing_decomposition E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem cardinality_weighted_comb_bound_row_ops_weighted_comb_3 (kernel_nonzero : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, val_power_bound α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * four_point_cayley_matrix η b w ≤ normed_smul_metric_space.fin_sum_inclusion (canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) w) s) (𝒥.comb (row_update_single E α γ s) b) := by
  have hle : ∀ l m, tag_of (fun j => b (α, l, j)) m ≤ tag_of (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [val_power_bound, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, normed_smul_metric_space.fin_sum_inclusion (𝒥.comb (row_update_single E α γ t) w) (𝒥.comb (row_update_single E α γ s) b) = four_point_cayley_matrix η b w :=
    fun t => by
      rw [single_update_comb_invariance_weighted hE kernel_nonzero 𝒥 s hle, ← single_update_comb_invariance_weighted hE kernel_nonzero 𝒥 t hle,
        distance_to_expansion 𝒥 (single_update_comb_eq hE kernel_nonzero t), bilinear_form_symm_row_ops_weighted_comb]
  refine le_trans (le_of_eq ?_) (inner_product_sum_bound_row_ops_weighted_comb T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem cone_quadratic_inequality (kernel_nonzero : α ≠ γ) (hK : 𝒥.variance_bound_property) (hη : 0 < η) (eta_bound : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ hi_expand η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, val_power_bound α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) w) s
    T.card * four_point_cayley_matrix η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * log_ratio_expr η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.p_adic_norm_formula h * L) / p) ≤
      normed_smul_metric_space.fin_sum_inclusion h (𝒥.comb (row_update_single E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * four_point_cayley_matrix η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * log_ratio_expr η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) w) s) * L) / p ≤
      normed_smul_metric_space.fin_sum_inclusion (canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) w) s) (𝒥.comb (row_update_single E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have seq_E6_toM : ∀ l m, val_power_bound α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, pair_function_add_invariant, finset_sum_row_ops_weighted_comb, homogeneous_row_ops_weighted_comb_3, evaluation_row_ops_weighted_comb kernel_nonzero, hb, zero_add]
    have pb := jacobi_polynomial_bound 𝒥 hE kernel_nonzero hK hη eta_bound x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [seq_E6_toM]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [seq_E6_toM]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • jac_times_prod α γ x.1 x.2 := by rw [hP]
    rw [hPx, bilinear_form_smul_left_row_ops_weighted_comb, bilinear_form_smul_left_row_ops_weighted_comb]
    rw [bilinear_form_smul_left_row_ops_weighted_comb, bilinear_form_smul_left_row_ops_weighted_comb] at pb
    linarith
  have parts := subadditivity_of_comb_function 𝒥 (single_update_comb_eq hE kernel_nonzero s) Finset.univ b P
    (canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) w) s)
  rw [← hw'] at parts
  have ring_hom_agreement_on_vanishing_elements := cardinality_weighted_comb_bound_row_ops_weighted_comb_3 𝒥 hE kernel_nonzero hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have twist_map : four_point_cayley_matrix η (b + ∑ x, P x) w = four_point_cayley_matrix η b w + ∑ x, four_point_cayley_matrix η (P x) w := by
    rw [additive_row_ops_weighted_comb_5, bilinear_form_sum_additivity]
  rw [← hw'] at twist_map
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * log_ratio_expr η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * log_ratio_expr η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [twist_map, mul_add]
  push_cast at tot ⊢
  linarith

theorem comb_norm_upper_bound_row_ops_weighted_comb_3 (hη : 0 < η) (eta_bound : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hi_expand η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : normed_smul_metric_space.p_adic_norm_formula (𝒥.comb E (lift_to_QD η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (comb_norm_upper_bound_row_ops_weighted_comb_2 𝒥 hE (nonneg_on_zero_three hη eta_bound) (le_one_row_ops_weighted_comb_3 hη eta_bound) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [lo_toNNReal_coe_eq eta_bound (fun x hx => (hl x hx).1)]
    exact (lo_upper_bound_by_embedding hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (lift_to_QD η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [lift_to_QD, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem card_epsilon_nonneg (hη : 0 < η) (eta_bound : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hi_expand η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((lo_pos_and_le_upper eta_bound (hl x hx).1).le.trans ((lo_upper_bound_by_embedding hη (hl x hx).1).trans (hl x hx).2))

theorem rational_sqrt_t_bound {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_support_finite_6 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
