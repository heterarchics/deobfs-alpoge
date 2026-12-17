import Proofs.schmidt_bogomolny_height
import Proofs.mv_polynomial_finrank
import Proofs.jacobi_extension_system

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.jacobi_extension_height
open NumberField Height MvPolynomial Module effective_nullstellensatz_projective

private lemma height_bound_from_ratio {m n : ℕ} {h R : ℝ} (hm : 0 < m) (hmn : 2 * m ≤ n) (h0 : 0 ≤ h)
    (hb : ((1 : ℕ) / m - 1 / (n + 1) : ℝ) * h ≤ R) : h ≤ n * R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (2 * m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have hs : 1 / (n : ℝ) ≤ 1 / m - 1 / (n + 1) := by
    rw [div_sub_div _ _ hm'.ne' (by positivity), div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have hR : h / n ≤ R := by
    refine le_trans ?_ hb
    rw [Nat.cast_one, div_eq_mul_one_div h, mul_comm h]
    exact mul_le_mul_of_nonneg_right hs h0
  rw [div_le_iff₀ hn] at hR
  linarith

private lemma low_rank_decomp_key_ineq {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {ι σ : Type} [Finite ι] (ρ : ι → MvPolynomial σ k) {ι' σ' : Type} [Finite ι']
    (τ : ι' → MvPolynomial σ' k)
    (c a b e : ℕ) :
    0 ≤ (a : ℝ) * (finrank k F * (decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family ρ + c * decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family τ) + finrank ℚ F) +
      b * Real.log |(discr F : ℝ)| + e := by
  have h1 : 0 ≤ decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family ρ := logHeight_nonneg _
  have h2 : 0 ≤ decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family τ := logHeight_nonneg _
  have hd : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h3 : 0 ≤ decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family ρ + c * decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family τ := by positivity
  positivity

theorem multiply_index_preserves_property_one {zero_and_unit_vectors : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : decomposition_data_divisor_weight_renamings.main_height_inequality_hypothesis zero_and_unit_vectors 𝒟 A B C) :
    schmidt_bogomolny_height_bound 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact low_rank_decomp_key_ineq ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 1 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (extend_system_to_field s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (nonvanishing_under_extension s hs z z0 hz hg)
  have hσ : decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family (extend_system_to_field s F).σ =
      finrank k F * decomposition_data_divisor_weight_renamings.log_height_of_polynomial_family (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) :=
    mv_polynomial_finrank_scaling (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2)
  have hp : decomposition_data_divisor_weight_renamings.defect_sum_over_finite_places (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [decomposition_data_divisor_weight_renamings.defect_sum_over_finite_places]
  rw [hp, hσ, mv_polynomial_finrank_scaling] at hb
  have := height_bound_from_ratio s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

theorem multiply_index_preserves_property_zero {zero_and_unit_vectors : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : height_bound_statements.height_bounded_by zero_and_unit_vectors 𝒟 A B C) :
    schmidt_bogomolny_height_bound 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact low_rank_decomp_key_ineq ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 0 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (extend_system_to_field s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (extended_system_is_good s F) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (nonvanishing_under_extension s hs z z0 hz hg)
  have hp : decomposition_data_divisor_weight_renamings.defect_sum_over_finite_places (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [decomposition_data_divisor_weight_renamings.defect_sum_over_finite_places]
  rw [hp, mv_polynomial_finrank_scaling] at hb
  have := height_bound_from_ratio s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

end bounded_height_framework.height_bound_counting_lift.jacobi_extension_height
