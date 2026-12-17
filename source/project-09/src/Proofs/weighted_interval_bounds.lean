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

theorem lo_positive_row_ops_weighted_comb (hη : η < 1 / 4) (hx : 0 < x) : 0 < lo η x := mul_pos hx (by linarith)

theorem lo_le_upper_bound (hη : 0 < η) (hx : 0 < x) : lo η x ≤ hi_embedding η x := mul_le_mul_of_nonneg_left (by linarith) hx.le

theorem sqrt_two_pow_j_inv_nonneg (hη : 0 < η) (eta_bound : η < 1 / 4) : 0 ≤ eval_option_pl_u η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem exp_le_one_plus_eta (hη : 0 < η) (eta_bound : η < 1 / 4) : Real.exp (eval_option_pl_u η) ≤ 1 + η := by
  rw [eval_option_pl_u, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

theorem le_one_row_ops_weighted_comb_2 (hη : 0 < η) (eta_bound : η < 1 / 4) : eval_option_pl_u η ≤ 1 := by
  linarith [Real.add_one_le_exp (eval_option_pl_u η), exp_le_one_plus_eta hη eta_bound]

theorem gap_bounded_by_product (hη : 0 < η) (eta_bound : η < 1 / 4) (hx : 0 < x) :
    hi_embedding η x - lo η x ≤ (1 + η) * lo η x * eval_option_pl_u η := by
  have hl := lo_positive_row_ops_weighted_comb eta_bound hx
  have hw := sqrt_two_pow_j_inv_nonneg hη eta_bound
  have ratio : hi_embedding η x = lo η x * Real.exp (eval_option_pl_u η) := by
    rw [eval_option_pl_u, Real.exp_log (div_pos (by linarith) (by linarith)), lo, hi_embedding, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  have conv : Real.exp (eval_option_pl_u η) - 1 ≤ Real.exp (eval_option_pl_u η) * eval_option_pl_u η := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-eval_option_pl_u η)) (Real.exp_pos (eval_option_pl_u η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have := mul_le_mul_of_nonneg_right (exp_le_one_plus_eta hη eta_bound) hw
  rw [ratio]
  nlinarith
end Windows

theorem scaled_distance_sq_le_moment_four {L : Type*} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) x.C_measure_equals) :
    (A * dist x (x.truncate_step A)) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂x.C_measure_equals := by
  rw [mul_pow, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def lift_to_QD (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (lo η q.2.1).toNNReal

theorem weighted_eval_additive (a b : σ × Fin n → ℝ≥0) : lift_to_QD η Λ (a + b) = lift_to_QD η Λ a + lift_to_QD η Λ b :=
  funext fun _ => add_mul _ _ _

theorem weighted_eval_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : lift_to_QD η Λ (t • a) = t • lift_to_QD η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem weighted_eval_l2_norm_factorization (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    tag_of (fun j => lift_to_QD η Λ a (α, l, j)) m = tag_of (fun j => a (α, j)) m * (lo η l).toNNReal := by
  simp only [tag_of, lift_to_QD, Finset.sum_mul, ite_mul, zero_mul]

theorem lo_toNNReal_coe_eq_self (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((lo η l).toNNReal : ℝ) = lo η l :=
  Real.coe_toNNReal _ (lo_positive_row_ops_weighted_comb hη (hl l l.2)).le

theorem weighted_eval_sum_bound {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ hi_embedding η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, lift_to_QD η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (lo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((lo_le_upper_bound hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [lift_to_QD, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

theorem weighted_eval_double_sum_identity [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (lift_to_QD η Λ a (α, l, j) * lift_to_QD η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * eval_option_pl_u η =
    ∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ n (∑ x ∈ Λ, lo η x ^ 2 * eval_option_pl_u η) x y * b y := by
  simp only [Fintype.sum_prod_type, inner_product_of_up_maps_formula, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [lift_to_QD, NNReal.coe_mul, lo_toNNReal_coe_eq_self hη hl]
  ring

theorem weighted_eval_single_type_identity (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (lift_to_QD η Λ a ((), l, j) : ℝ) * (j + 1) * eval_option_pl_u η =
      top_val n (∑ x ∈ Λ, lo η x * eval_option_pl_u η) fun j => a ((), j) := by
  rw [Finset.sum_comm, top_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [lift_to_QD, NNReal.coe_mul, lo_toNNReal_coe_eq_self hη hl]
  ring

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p}

theorem eq_comb_weighted_eval [Fintype σ] (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    pairing_map 𝒥 E a = 𝒥.comb E (lift_to_QD η Λ a) := rfl

theorem weighted_sum_is_homomorphism (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ hi_embedding η x ≤ l) :
    minkowski_functional_axioms (pairing_map 𝒥) (∑ x ∈ Λ, lo η x ^ 2 * eval_option_pl_u η) (∑ x ∈ Λ, lo η x * eval_option_pl_u η) l where
  add E a b hE := by rw [eq_comb_weighted_eval, weighted_eval_additive, 𝒥.construction_additive E _ _ hE]; rfl
  smul E t a hE := by rw [eq_comb_weighted_eval, weighted_eval_smul, 𝒥.construction_scalar_mul E _ _ hE]; rfl
  gram E a b hE := (𝒥.gram E _ _ hE).trans (weighted_eval_double_sum_identity hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := 𝒥.sub E i _ hE fun q hq => by rw [h (q.1, q.2.2) hq, zero_mul]
  r_equivariance_under_sl2z E a g hE := 𝒥.r_equivariance_under_sl2z E _ g hE
  upper_unipotent_3x3 E a α γ β χ kernel_nonzero hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := 𝒥.upper_unipotent_3x3 E (lift_to_QD η Λ a) α γ β χ 0 kernel_nonzero hE fun x m => by
      have := mul_le_mul_left (h m) (lo η x).toNNReal
      rwa [← weighted_eval_l2_norm_factorization, ← weighted_eval_l2_norm_factorization] at this
    simpa [eq_comb_weighted_eval] using this
  indep_zmod_bound E Z f a hE morphism_evaluation_at_points h := 𝒥.indep_zmod_bound E Z f _ l hE morphism_evaluation_at_points fun x =>
    (weighted_eval_sum_bound hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  mod E E' a hE h_k_exists := 𝒥.coprime_cube_multiple_existence E E' (lift_to_QD η Λ a) _ hE h_k_exists (weighted_eval_sum_bound hη.1 hl a ())
  indep_measure_bound E Z a hE morphism_evaluation_at_points := by
    rw [approximation_step_frobenius_approximation_convergence, one_smul]
    exact (𝒥.independence_bound E Z _ hE morphism_evaluation_at_points).trans (weighted_eval_single_type_identity hη.2 (fun x hx => (hl x hx).1) a)
  relation_implies_domain_membership E a hE := 𝒥.relation_implies_domain_membership E _ hE
  prod E Z a b y y' hE morphism_evaluation_at_points hy hy' := 𝒥.prod E Z _ _ y y' hE morphism_evaluation_at_points hy hy'
  mean E a hE := 𝒥.mean E _ hE
  tail E a A hE := by
    obtain ⟨int, bound⟩ := 𝒥.moment E (lift_to_QD η Λ a) 2 hE
    refine (scaled_distance_sq_le_moment_four _ A int).trans (bound.trans_eq ?_)
    norm_num [eq_comb_weighted_eval, Nat.doubleFactorial]

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
