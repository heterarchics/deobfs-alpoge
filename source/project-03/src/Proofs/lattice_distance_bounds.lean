module

public import Proofs.valuation_sum_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {L : valuation_extension_structure W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : product_finite_type → Γ} {Z : product_finite_type → Δ}

private theorem simple_real_inequality_dB {ϑ P d B : ℝ} (hP : 0 ≤ P) (h_threshold_pos : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right h_threshold_pos hd]

private theorem sum_square_bound_equidistribution_approximation_2 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem lattice_dist_bound {π P τ ϑ R m : ℝ} {N : ℕ} {x witt_index_inr_inr_inr_inl z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ poly_family ξ : step_function_structure_entropy_decomposition_determinant L.S}
    (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (h_threshold_pos : 1 ≤ ϑ * P) (algebra_map_injective : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : uniform_random_variable E) (hi : Indep E Z)
    (hx : ∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_fixed_point E (x i) ∧ step_function_bounded_support_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) (n₀ : is_nonpositive_on_special_set x₀) (f₀ : stabilizer_of_fixed_point E x₀)
    (hz : ∀ i, stabilizer_of_fixed_point Z (z i) ∧ step_function_bounded_support_probabilistic_independence_bounds (z i) R ∧ norm_from_origin (z i) ≤ m) (hχ : step_function_bounded_support_probabilistic_independence_bounds χ R) (fin : L.integrated_degree χ ≠ ∞)
    (h_lattice_bound : ϑ * (L.integrated_degree χ).toReal ≤ 1) (of_target : ∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) (dist_bound_exact : dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ 3)
    (h₀ : L.quadratic_energy_minimizer ν ϑ z poly_family) (r₀ : step_function_bounded_support_probabilistic_independence_bounds poly_family R) (stabilizer_fixed_point : ∀ c, stabilizer_of_fixed_point Z (L.eval_at_point_integrated_degree_energy c poly_family))
    (h : L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ) (r : step_function_bounded_support_probabilistic_independence_bounds ξ (2 * R)) :
    dist (L.eval_at_point_integrated_degree_energy c₀ ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have h_nonneg_24 : 0 ≤ ϑ := by nlinarith
  have h_tau0_nonneg : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_2 _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have shifted_embedding_plus : ∀ i, norm_from_origin (z i) ≤ P := fun i => ((hz i).2.1.bounded_z_le_R W.mass).1.trans algebra_map_injective
  have hR : 0 ≤ R := (norm_nonneg_normed_cone_structure_2 _).trans ((hz i₀).2.1.bounded_z_le_R W.mass).1
  have h_witt_bound : ∀ i, norm_from_origin (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [norm_subadditive_sieve_projection_bounds (witt_index_inr_inr_inr_inl i) (z i), ((hx i).2.2.1.bounded_z_le_R W.mass).1, shifted_embedding_plus i]
  have root_adjoin_bound := simple_real_inequality_dB hP₀ h_threshold_pos ENNReal.toReal_nonneg h_lattice_bound
  have d₀ := simple_real_inequality_dB hP₀ h_threshold_pos ENNReal.toReal_nonneg (cost_and_regularization_bounds h₀ h_nonneg_24 shifted_embedding_plus).2
  have d := simple_real_inequality_dB hP₀ h_threshold_pos ENNReal.toReal_nonneg (cost_and_regularization_bounds h h_nonneg_24 h_witt_bound).2
  have drop : 2 * (π * (2 * R * ((L.integrated_degree χ).toReal + (L.integrated_degree poly_family).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := gen_set_at_j (β := 7 / 2) hν h_nonneg_24 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := witt_index_inr_inr_inr_inl) (fun i => by
    linarith [dist_triangle_right (witt_index_inr_inr_inr_inl i) (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i), (hx i).2.2.2, of_target i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, h_vanishing_2, low⟩ := interval_index_set L (κ := 3 * τ) (ε := τ) hν hπ h_nonneg_24 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) h_witt_bound h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) h_tau0_nonneg <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ poly_family) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (energy_subadditivity_equidistribution_approximation hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ h_vanishing_2
    nlinarith [sq_nonneg (dist ζ poly_family)]
  have fib := transport_compatibility_error_bound hν hR hχ fin r₀ h₀.1 (norm_bound_from_bounded_z h₀ h_nonneg_24 fun i => (hz i).2.2) of_target dist_bound_exact
    (fun i => (dist_symm_normed_cone_structure _ _).trans (inner_prod_independent_families hi (hx i).1 (hx i).2.1 (stabilizer_fixed_point _)))
    ((dist_symm_normed_cone_structure _ _).trans (inner_prod_independent_families hi n₀ f₀ (stabilizer_fixed_point _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (sum_square_bound_equidistribution_approximation_2 hm close (fib.trans (by linarith)))
  have last : dist (L.eval_at_point_integrated_degree_energy c₀ χ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ≤ 3 :=
    (shift_isometry _ _ _ _).trans (by simpa using dist_bound_exact)
  linarith [dist_triangle4 (L.eval_at_point_integrated_degree_energy c₀ ξ) (L.eval_at_point_integrated_degree_energy c₀ (χ ⊞₂ poly_family)) (L.eval_at_point_integrated_degree_energy c₀ χ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family),
    L.shift_is_nonexpansive_integrated_degree_energy_2 c₀ ξ (χ ⊞₂ poly_family), dist_comm ξ (χ ⊞₂ poly_family)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
