import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.zeta_distance_bilinear_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma kernel_symmetry (κ : ℝ) (x y : σ × Fin n) : inner_product_of_up_maps_formula σ n κ x y = inner_product_of_up_maps_formula σ n κ y x := by
  unfold inner_product_of_up_maps_formula
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma symmetric_matrix_update_approximation (S : chain_threshold_structure d n) (a b : σ × Fin n → ℝ) : atom_collection S a b = atom_collection S b a := by
  unfold atom_collection
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [kernel_symmetry]; ring

lemma quadratic_form_expansion_matrix_update_approximation (S : chain_threshold_structure d n) (a b : σ × Fin n → ℝ) :
    atom_collection S (fun x => a x - b x) (fun x => a x - b x) = atom_collection S a a + atom_collection S b b - 2 * atom_collection S a b := by
  have h : atom_collection S (fun x => a x - b x) (fun x => a x - b x) =
      atom_collection S a a - atom_collection S a b - atom_collection S b a + atom_collection S b b := by
    simp only [atom_collection, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, symmetric_matrix_update_approximation S b a]; ring

lemma dist_self_eq_norm_sq {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : X) : normed_smul_metric_space.inner_product_form x x = normed_smul_metric_space.norm_from_origin x ^ 2 := by
  unfold normed_smul_metric_space.inner_product_form; rw [dist_self]; ring

theorem zeta_metric_identity_condition_zeta_distance_bilinear_bounds : zeta_metric_identity_condition_sieve_approximation_implications := by
  intro A d n S σ _ _ P E a b hP hU
  have morphism_evaluation_at_points := S.weighted_sum_is_homomorphism P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      normed_smul_metric_space.inner_product_form (S.ζ P E u) (S.ζ P E v) = atom_collection S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => morphism_evaluation_at_points.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      normed_smul_metric_space.norm_from_origin (S.ζ P E u) ^ 2 = atom_collection S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, dist_self_eq_norm_sq]
  have hs := quadratic_form_expansion_matrix_update_approximation S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = atom_collection S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold normed_smul_metric_space.inner_product_form; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold weighted_distance; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold weighted_distance
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold normed_smul_metric_space.norm_from_origin; exact dist_nonneg)]

lemma row (S : chain_threshold_structure d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma bilinear_form_upper_bound_zeta_distance_bilinear_bounds (S : chain_threshold_structure d n) (c : σ × Fin n → ℝ) :
    atom_collection S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.kappa_nonneg
  have step : atom_collection S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold atom_collection
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold inner_product_of_up_maps_formula
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_valuation_bound : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_valuation_bound ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_valuation_bound hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem zeta_distance_upper_bound_main : metric_cauchy_schwarz_condition := by
  intro A d n S σ _ _ a b
  have key := bilinear_form_upper_bound_zeta_distance_bilinear_bounds S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.kappa_nonneg; positivity
  unfold weighted_distance
  by_cases h0 : 0 ≤ atom_collection S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem prop_implication_6_main_zeta_distance_bilinear_bounds : prop_implication_6 := fun _ _ => zeta_metric_identity_condition_zeta_distance_bilinear_bounds
theorem prop_implication_7_main : prop_implication_7 := fun _ _ => zeta_distance_upper_bound_main

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.zeta_distance_bilinear_bounds
