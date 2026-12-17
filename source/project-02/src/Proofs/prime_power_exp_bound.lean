import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.good_tuple_structure_truncated_gauge_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem pow_le_exp_mul (n : ℕ) {linear_poly_t : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ linear_poly_t) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * linear_poly_t) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp linear_poly_t := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp linear_poly_t ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * linear_poly_t) := by rw [← Real.exp_nat_mul]

theorem opaque_theorem_prime_power_bound_implication_props : exponential_sum_bound_implication := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_prop_5, h_poly_comb_prop, -, -, -, -, -, -, -, -, -, h_approx_monotone, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold good_tuple_structure_truncated_gauge_approximation
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := h_prop_5 Z z π hC _ hq
  obtain ⟨E, hE⟩ := h_poly_comb_prop ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, h_approx_monotone _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact pow_le_exp_mul n P (S.hP P hP).2

theorem opaque_prop_implication_2_holds : prop_implication_2_sieve_approximation_implications := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_destructure_2, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, m_le_m_sq, h_in_z_a, -, -, -, -, h_nonneg_product_9, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold good_tuple_structure_truncated_gauge_approximation at hF ⊢
  refine m_le_m_sq S _ _ _ _ (h_in_z_a S _ _ _ _ hF (h_nonneg_product_9 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_destructure_2 _ Z E p α γ β χ hE hαγ hu⟩

theorem implication_proposition_holds : prop_implication_3_sieve_approximation_implications := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_homogeneous_in_ideal_2, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, m_le_m_sq, h_in_z_a, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold good_tuple_structure_truncated_gauge_approximation at hF ⊢
  refine m_le_m_sq S _ _ _ _ (h_in_z_a S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, h_homogeneous_in_ideal_2 _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.good_tuple_structure_truncated_gauge_approximation
