module

public import Proofs.minkowski_frobenius_defs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open normed_smul_metric_space probabilistic_independence_bounds

section Windows
variable {η x : ℝ}

theorem lo_pos_and_le_upper (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := by unfold lo; nlinarith

theorem lo_upper_bound_by_embedding (hη : 0 < η) (hx : 0 < x) : lo η x ≤ hi_expand η x := by unfold lo hi_expand; nlinarith

theorem nonneg_on_zero_three (hη : 0 < η) (eta_bound : η < 1 / 4) : 0 ≤ log_ratio_expr η := by unfold log_ratio_expr; exact Real.log_nonneg ((le_div_iff₀ (by linarith)).2 (by linarith))

theorem exp_upper_bound (hη : 0 < η) (eta_bound : η < 1 / 4) : Real.exp (log_ratio_expr η) ≤ 1 + η := by
  unfold log_ratio_expr; rw [Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; nlinarith

theorem le_one_row_ops_weighted_comb_3 (hη : 0 < η) (eta_bound : η < 1 / 4) : log_ratio_expr η ≤ 1 := by linarith [Real.add_one_le_exp (log_ratio_expr η), exp_upper_bound hη eta_bound]

theorem minus_lo_bound (hη : 0 < η) (eta_bound : η < 1 / 4) (hx : 0 < x) :
    hi_expand η x - lo η x ≤ (1 + η) * lo η x * log_ratio_expr η := by
  have hlo := lo_pos_and_le_upper eta_bound hx
  have hw := nonneg_on_zero_three hη eta_bound
  have hr : hi_expand η x = lo η x * Real.exp (log_ratio_expr η) := by
    unfold lo hi_expand log_ratio_expr
    rw [Real.exp_log (div_pos (by linarith) (by linarith))]; field_simp
    exact (div_self (show (0 : ℝ) < 4 - η by linarith).ne').symm
  have he := Real.exp_pos (log_ratio_expr η)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-log_ratio_expr η)) he.le
  rw [Real.exp_neg, mul_inv_cancel₀ he.ne'] at h
  have key : Real.exp (log_ratio_expr η) - 1 ≤ Real.exp (log_ratio_expr η) * log_ratio_expr η := by nlinarith
  rw [hr]; nlinarith [mul_le_mul_of_nonneg_left key hlo.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_upper_bound hη eta_bound) hw) hlo.le]
end Windows

theorem scaled_dist_sq_le_moment {L : Type*} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.measure_m_equals_opaque_constant) :
    (A * dist x (x.is_rat_trunc A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.measure_m_equals_opaque_constant := by
  rw [mul_pow, step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  show (A : ℝ) ^ 2 * max (|t| - A) 0 ^ 2 ≤ t ^ (2 * 2)
  have key : (A : ℝ) * max (|t| - A) 0 ≤ |t| ^ 2 := by
    rcases le_total (|t| - (A : ℝ)) 0 with h | h
    · rw [max_eq_right h, mul_zero]; positivity
    · rw [max_eq_left h]; nlinarith [abs_nonneg t]
  have := pow_le_pow_left₀ (mul_nonneg A.2 (le_max_right _ _)) key 2
  rw [show t ^ (2 * 2) = (|t| ^ 2) ^ 2 by rw [sq_abs]; ring, ← mul_pow]; exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def lift_to_QD (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem additive_row_ops_weighted_comb_2 (a b : σ × Fin n → ℝ≥0) : lift_to_QD η Λ (a + b) = lift_to_QD η Λ a + lift_to_QD η Λ b := by
  funext q; simp only [lift_to_QD, Pi.add_apply, add_mul]

theorem homogeneous_row_ops_weighted_comb_2 (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : lift_to_QD η Λ (t • a) = t • lift_to_QD η Λ a := by
  funext q; simp only [lift_to_QD, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem factorization_row_ops_weighted_comb (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    tag_of (fun j => lift_to_QD η Λ a (α, l, j)) m = tag_of (fun j => a (α, j)) m * (lo η l).toNNReal := by
  unfold tag_of lift_to_QD; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem lo_toNNReal_coe_eq (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l := by
  rw [Real.coe_toNNReal]; exact (lo_pos_and_le_upper hη (hl _ l.2)).le

theorem sum_bound_row_ops_weighted_comb {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ hi_expand η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, lift_to_QD η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have hlo : (lo η x).toNNReal ≤ l :=
    Real.toNNReal_le_iff_le_coe.2 ((lo_upper_bound_by_embedding hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [lift_to_QD, ← Finset.sum_mul, mul_comm l]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

theorem double_sum_bilinear_identity [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (lift_to_QD η Λ a (α, l, j) * lift_to_QD η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * log_ratio_expr η =
    ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ n (∑ x ∈ Λ, lo η x ^ 2 * log_ratio_expr η) x y * b y := by
  conv_rhs =>
    simp only [Fintype.sum_prod_type, inner_product_of_Z_up, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [lift_to_QD, NNReal.coe_mul, lo_toNNReal_coe_eq hη hl]; push_cast; ring

theorem single_type_sum_identity (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (lift_to_QD η Λ a ((), l, j) : ℝ) * (j + 1) * log_ratio_expr η =
      lift_sum_formula n (∑ x ∈ Λ, lo η x * log_ratio_expr η) fun j => a ((), j) := by
  unfold lift_sum_formula; rw [← Finset.sum_coe_sort Λ]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [lift_to_QD, NNReal.coe_mul, lo_toNNReal_coe_eq hη hl]; ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p}

theorem eq_comb_weighted_eval [Fintype σ] (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) (E : σ → saturation_set → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    scaled_indicator 𝒥 E a = 𝒥.comb E (lift_to_QD η Λ a) := rfl

theorem property_row_ops_weighted_comb (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ hi_expand η x ≤ l) :
    minkowski_functional_axioms (scaled_indicator 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * log_ratio_expr η) (∑ x ∈ Λ, lo η x * log_ratio_expr η) l where
  add E a b hE := by simp only [eq_comb_weighted_eval, additive_row_ops_weighted_comb_2]; exact 𝒥.additive_cone_pairing_decomposition E _ _ hE
  smul E t a hE := by simp only [eq_comb_weighted_eval, homogeneous_row_ops_weighted_comb_2]; exact 𝒥.transform_smul_linear E t _ hE
  gram E a b hE := (𝒥.gram E (lift_to_QD η Λ a) (lift_to_QD η Λ b) hE).trans
    (double_sum_bilinear_identity hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := by
    rw [eq_comb_weighted_eval, eq_comb_weighted_eval]
    exact 𝒥.sub E i (lift_to_QD η Λ a) hE fun q hq => by simp [lift_to_QD, h (q.1, q.2.2) hq]
  r_equivariance_under_sl2z E a g hE := 𝒥.r_equivariance_under_sl2z E (lift_to_QD η Λ a) g hE
  apply_equiv_x E a α γ β χ kernel_nonzero hβ hE h := by
    rcases hβ with ⟨u, rfl⟩
    have key : ∀ (x : Λ) (m : ℕ),
        tag_of (fun j => lift_to_QD η Λ a (α, x, j)) m ≤ tag_of (fun j => lift_to_QD η Λ a (γ, x, j)) m := fun x m => by
      rw [factorization_row_ops_weighted_comb, factorization_row_ops_weighted_comb]; exact mul_le_mul_of_nonneg_right (h m) (by positivity)
    simpa [eq_comb_weighted_eval] using 𝒥.apply_equiv_x E (lift_to_QD η Λ a) α γ u χ 0 kernel_nonzero hE key
  indep_zmod_bound E Z f a hE one_point_weighted_sum_probabilistic_independence_bounds h := by
    refine 𝒥.indep_zmod_bound E Z f (lift_to_QD η Λ a) l hE one_point_weighted_sum_probabilistic_independence_bounds fun x => ?_
    exact (sum_bound_row_ops_weighted_comb hη.1 hl a () x).trans (by simpa using mul_le_mul_of_nonneg_left h (by positivity))
  mod E E' a hE h_k_exists_3 := 𝒥.coprime_cube_multiple_existence E E' (lift_to_QD η Λ a) (l * ∑ j, a ((), j)) hE h_k_exists_3 (sum_bound_row_ops_weighted_comb hη.1 hl a ())
  indep_measure_bound E Z a hE one_point_weighted_sum_probabilistic_independence_bounds := by
    simp only [scaled_ker_projection, one_smul]
    exact (𝒥.independence_bound E Z (lift_to_QD η Λ a) hE one_point_weighted_sum_probabilistic_independence_bounds).trans (single_type_sum_identity hη.2 (fun x hx => (hl x hx).1) a)
  relation_implies_domain_membership E a hE := 𝒥.relation_implies_domain_membership E (lift_to_QD η Λ a) hE
  prod E Z a b y y' hE one_point_weighted_sum_probabilistic_independence_bounds hy hy' := 𝒥.prod E Z (lift_to_QD η Λ a) (lift_to_QD η Λ b) y y' hE one_point_weighted_sum_probabilistic_independence_bounds hy hy'
  mean E a hE := 𝒥.mean E (lift_to_QD η Λ a) hE
  tail E a A hE := by
    obtain ⟨hint, hle⟩ := 𝒥.moment E (lift_to_QD η Λ a) 2 hE
    refine (scaled_dist_sq_le_moment _ A hint).trans (hle.trans (le_of_eq ?_))
    norm_num [eq_comb_weighted_eval, Nat.doubleFactorial]

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
