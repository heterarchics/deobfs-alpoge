module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.lift_preserves_property_8
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

private theorem bound_pow_mul (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) (M : ℕ+) (k : ℕ) :
    w.bound (M ^ k) = w.bound M ^ k := by
  have h2 := (hL F).2.1
  induction k with
  | zero =>
    have h1 := (h2 w 1 1).1
    have hm := (h2 w 1 1).2.1
    rw [mul_one] at hm
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, (h2 w _ _).2.1, ih, pow_succ]

private theorem log_bound_pow_mul (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) (M N : ℕ+) (n : ℕ) :
    Real.log (w.bound (M ^ (n + 1) * N)) = (n + 1) * Real.log (w.bound M) + Real.log (w.bound N) := by
  have h2 := (hL F).2.1
  have hM : 0 < w.bound M := one_pos.trans_le (h2 w M M).1
  have hN : 0 < w.bound N := one_pos.trans_le (h2 w N N).1
  rw [(h2 w _ _).2.1, bound_pow_mul hL, Real.log_mul (pow_pos hM _).ne' hN.ne', Real.log_pow]
  push_cast
  ring

private theorem norm_bound_inequality_algebraic_independence_degree_bounds_3 (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {n : ℕ}
    (u : Fin n → F) (j b : F) (M N : ℕ+) (hu : ∀ i, u i ≠ 0) (hbj : 1 ≤ w.bound N * w.norm (b * j))
    (hsum : ∑ i, Real.log (w.norm (u i)) + cone_relative_height w u ≤ (n + 1) * Real.log (w.bound M)) :
    -Real.log (w.norm b) ≤ Real.log (w.norm j / ∏ i, w.norm (u i)) - cone_relative_height w u +
      Real.log (w.bound (M ^ (n + 1) * N)) := by
  obtain ⟨h1, h2, -, -, -⟩ := hL F
  have hnz : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h1 w x x).2.2.1 fun h => hx ((h1 w x x).2.2.2.1.mp h.symm)
  have hN : 0 < w.bound N := one_pos.trans_le (h2 w N N).1
  have h_bj_ne_zero : b * j ≠ 0 := by
    intro h
    rw [h, (h1 w 0 0).2.2.2.1.mpr rfl, mul_zero] at hbj
    linarith
  have hb := hnz b (left_ne_zero_of_mul h_bj_ne_zero)
  have hj := hnz j (right_ne_zero_of_mul h_bj_ne_zero)
  have H_product_rule : Real.log (∏ i, w.norm (u i)) = ∑ i, Real.log (w.norm (u i)) :=
    Real.log_prod fun i _ => (hnz _ (hu i)).ne'
  have h_prod_pos : 0 < ∏ i, w.norm (u i) := Finset.prod_pos fun i _ => hnz _ (hu i)
  have nonvanishing_log_representation : 0 ≤ Real.log (w.bound N) + Real.log (w.norm b) + Real.log (w.norm j) := by
    rw [← Real.log_mul hN.ne' hb.ne', ← Real.log_mul (mul_pos hN hb).ne' hj.ne', mul_assoc, ← (h1 w b j).1]
    exact Real.log_nonneg hbj
  rw [Real.log_div hj.ne' h_prod_pos.ne', H_product_rule, log_bound_pow_mul hL]
  linarith

private theorem finite_place_one_plus_small_is_unit {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have bound_monotone_exponent : v (1 + y) ≤ 1 := (FinitePlace.add_le v 1 y).trans (max_le (map_one v).le hy.le)
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.mp h with h' | h'
  · exact le_antisymm bound_monotone_exponent h'
  · exact absurd h' (not_le.mpr hy)

theorem existence_shifted_curve (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {n : ℕ} (y : Fin n → F)
    (j b : F) (M N : ℕ+) (hy : ∀ i, w.norm (y i) ≤ w.bound M) (hy0 : ∀ i, y i ≠ 0)
    (hbj : 1 ≤ w.bound N * w.norm (b * j)) :
    ∃ S : Finset (Fin n), (∀ i ∈ S, 1 + y i ≠ 0) ∧
      -Real.log (w.norm b) ≤ Real.log (w.norm j / ∏ i, w.norm (if i ∈ S then 1 + y i else y i)) -
        cone_relative_height w (fun i => if i ∈ S then 1 + y i else y i) + Real.log (w.bound (M ^ (n + 1) * N)) := by
  obtain ⟨h1, h2, -, -, -⟩ := hL F
  have hnz : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h1 w x x).2.2.1 fun h => hx ((h1 w x x).2.2.2.1.mp h.symm)
  have omega1_relation : 0 ≤ Real.log (w.bound M) := Real.log_nonneg (h2 w M M).1
  have log_height_eq : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound M) := by
    calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound M) :=
          Finset.sum_le_sum fun i _ => Real.log_le_log (hnz _ (hy0 i)) (hy i)
      _ = n * Real.log (w.bound M) := by simp
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : cone_relative_height w y ≤ w.cone_height := by
    unfold cone_relative_height
    split_ifs
    · exact le_rfl
    · exact (h2 w 1 1).2.2.1
  have hempty : cone_relative_height w y ≤ Real.log (w.bound M) → ∃ S : Finset (Fin n), (∀ i ∈ S, 1 + y i ≠ 0) ∧
      -Real.log (w.norm b) ≤ Real.log (w.norm j / ∏ i, w.norm (if i ∈ S then 1 + y i else y i)) -
        cone_relative_height w (fun i => if i ∈ S then 1 + y i else y i) + Real.log (w.bound (M ^ (n + 1) * N)) := by
    intro hc
    refine ⟨∅, by simp, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact norm_bound_inequality_algebraic_independence_degree_bounds_3 hL w y j b M N hy0 hbj (by linarith)
  cases w with
  | inl v => exact hempty (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans omega1_relation)
  | inr v =>
    by_cases hM1 : valuation_subring_data_reduced_basis_valuation.bound (Sum.inr v) M = 1
    · have hy1 : ∀ i, v (y i) ≤ 1 := fun i => (hy i).trans_eq hM1
      obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∀ i, i ∈ S ↔ v (y i) < 1 :=
        ⟨Finset.univ.filter fun i => v (y i) < 1, fun i => by simp⟩
      have hu1 : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
        intro i
        split_ifs with hi
        · exact finite_place_one_plus_small_is_unit v ((hS i).mp hi)
        · exact le_antisymm (hy1 i) (not_lt.mp fun h => hi ((hS i).mpr h))
      have unit_factorization_cond : ∀ i, valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v) (if i ∈ S then 1 + y i else y i) = 1 := hu1
      have hc : cone_relative_height (Sum.inr v) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
        simp only [cone_relative_height, unit_factorization_cond, ne_eq, not_true_eq_false, exists_false, ↓reduceIte]
      refine ⟨S, fun i hi h => ?_, norm_bound_inequality_algebraic_independence_degree_bounds_3 hL _ _ j b M N (fun i h => ?_) hbj ?_⟩
      · have := hu1 i
        simp only [hi, ↓reduceIte] at this
        rw [h, map_zero] at this
        exact zero_ne_one this
      · have := hu1 i
        rw [h, map_zero] at this
        exact zero_ne_one this
      · simp only [unit_factorization_cond, Real.log_one, Finset.sum_const_zero, hc, hM1, mul_zero, add_zero, le_refl]
    · exact hempty (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans ((h2 _ M M).2.2.2 hM1))

end bounded_height_framework.distance_completeness.lift_preserves_property_8
