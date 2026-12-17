module

public import Proofs.determinant_nonvanishing_bound

public section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

theorem determinant_homogeneous_degree_sigma_ideal_homogeneous_decomposition {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ m : ℕ}
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (product_of_evaluations_sigma_ideal_homogeneous_decomposition ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

theorem determinant_commutes_with_subst {K : Type} [Field K] {n : ℕ} {α π : Type} {a N₀ : ℕ} (G : Matrix (Fin n) (Fin n) K)
    (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K) (A : Fin a → α) (B : Fin N₀ → π) :
    product_of_evaluations_sigma_ideal_homogeneous_decomposition (fun e => subst G (ω e)) (fun p => subst G (l p)) A B = subst G (product_of_evaluations_sigma_ideal_homogeneous_decomposition ω l A B) := by
  simp only [product_of_evaluations_sigma_ideal_homogeneous_decomposition, subst, map_mul, map_prod]

theorem power_inequality_chain_sigma_ideal_homogeneous_decomposition {V Z Q Q' P R : ℝ} (n e f : ℕ) (hV : 0 ≤ V) (morphism_evaluation_at_points : 0 ≤ Z) (hQ' : 0 ≤ Q')
    (hP : 0 ≤ P) (h_z_le_qp : Z ≤ Q * P) (hQ : Q' ^ n = Q ^ e) (hB : Q' * V * Z ^ f ≤ R) :
    V ^ n * Z ^ (n * f + e) ≤ R ^ n * P ^ e := by
  have h_log_height_nonneg_2 : 0 ≤ Q' * V * Z ^ f := by positivity
  calc V ^ n * Z ^ (n * f + e) = V ^ n * (Z ^ f) ^ n * Z ^ e := by rw [pow_add, mul_comm n f, pow_mul]; ring
    _ ≤ V ^ n * (Z ^ f) ^ n * (Q * P) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ morphism_evaluation_at_points h_z_le_qp e) (by positivity)
    _ = (Q' * V * Z ^ f) ^ n * P ^ e := by rw [mul_pow Q P, ← hQ]; ring
    _ ≤ R ^ n * P ^ e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_log_height_nonneg_2 hB n) (by positivity)

theorem nat_arithmetic_identity_sigma_ideal_homogeneous_decomposition (m N₀ : ℕ) : (m + 1) * (2 * N₀ + 1) - N₀ = N₀ + (2 * N₀ + 1) * m + 1 :=
  Nat.sub_eq_of_eq_add (by ring)

theorem hypotheses_for_absolute_value_bound_restatement : hypotheses_for_absolute_value_bound := by
  intro h_param_15 h_intro_var_5 h_intro_4 h_homogeneous_in_ideal h_theta_diff_2 h_intro_57 h_intro_var_16 h_integrality_bounds F _ _ r ι ρ deg hρ s n N₀ D τ hτ
  have hN : N₀ ≤ (s.m + 1) * (2 * N₀ + 1) := by nlinarith
  obtain ⟨Λ, hΛ, hB⟩ := h_integrality_bounds F r ι ρ s n N₀ (2 * N₀ + 1) D τ hN
  refine ⟨Λ, hΛ, ?_⟩
  intro v z y b b₀ if_then_pick htan hzb hmax intertwining_structured_decomposition_partition_3
  obtain ⟨G, c, h_j_bound_5, det_bound_divisibility⟩ := h_param_15 F v r n z y b intertwining_structured_decomposition_partition_3 hzb
  obtain ⟨hrank, hconj⟩ := h_intro_57 F n (N₀ + (2 * N₀ + 1) * s.m) D τ hτ
  have h_eventually_all_2 := h_intro_var_5 F r ι ρ deg hρ n z y G c htan
  have f_t_bound : ∀ j l, v ((fun j => ∑ k, G j k • y k + c j • z) j l) ≤ 1 := by
    intro j l
    simpa [Finset.sum_apply, smul_eq_mul] using h_j_bound_5 j l
  obtain ⟨hB₁, hB₂⟩ := hB v z _ b b₀ if_then_pick h_eventually_all_2 hzb hmax f_t_bound
  obtain ⟨hdir, h_linear_map_2⟩ := h_intro_4 F r ι ρ s n z y G c b₀ htan
  have H_product_rule : ∀ k, (product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).IsHomogeneous
      (N₀ + (2 * N₀ + 1) * s.m) := fun k =>
    determinant_homogeneous_degree_sigma_ideal_homogeneous_decomposition _ _ (h_homogeneous_in_ideal F r ι ρ s n z y b₀) (h_theta_diff_2 F r n z y).1 _ _
  have hΔ : (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z (fun j => ∑ k, G j k • y k + c j • z) b₀)
      (cross_difference_polynomial z (fun j => ∑ k, G j k • y k + c j • z)) (if_then_pick k).1 (if_then_pick k).2).det =
      LinearMap.det (subst_linear_map G.transpose (N₀ + (2 * N₀ + 1) * s.m)) *
        (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det := by
    rw [← hconj G.transpose _ H_product_rule]
    congr 2
    funext k
    rw [← determinant_commutes_with_subst]
    congr 1
    · funext e; exact hdir e
    · funext p; exact h_linear_map_2 p
  have house_pow_le_pow_house : v (LinearMap.det (subst_linear_map G.transpose (N₀ + (2 * N₀ + 1) * s.m))) ^ n =
      v G.det ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) := by
    rw [← map_pow, h_intro_var_16 F n _ G.transpose, hrank, Matrix.det_transpose, map_pow]
  have hP : 0 ≤ ⨆ I, v (wronskian_determinant_effective_nullstellensatz_projective z y I) := Real.iSup_nonneg fun I => v.nonneg _
  rw [hΔ, map_mul, nat_arithmetic_identity_sigma_ideal_homogeneous_decomposition] at hB₁ hB₂
  have exp_nilpotent_intertiner : ∀ R : ℝ, (R * v (z b₀) ^ ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) ^ n =
      R ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) := fun R => by
    rw [mul_pow, ← pow_mul, mul_comm _ n]
  refine ⟨?_, fun hna => ?_⟩
  · rw [← exp_nilpotent_intertiner]
    exact power_inequality_chain_sigma_ideal_homogeneous_decomposition n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP det_bound_divisibility house_pow_le_pow_house hB₁
  · rw [← exp_nilpotent_intertiner]
    exact power_inequality_chain_sigma_ideal_homogeneous_decomposition n _ _ (v.nonneg _) (v.nonneg _) (v.nonneg _) hP det_bound_divisibility house_pow_le_pow_house (hB₂ hna)

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
