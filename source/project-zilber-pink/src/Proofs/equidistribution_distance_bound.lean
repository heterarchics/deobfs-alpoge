module

public import Proofs.equidistribution_mean_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space
variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {L : term_znkbkc W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : saturation_set → Γ} {Z : saturation_set → Δ}


private theorem div_le_mul_bound {ϑ P d B : ℝ} (hP : 0 ≤ P) (h_threshold_pos : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd h_threshold_pos).trans (by nlinarith)
private theorem sum_square_bound_equidistribution_approximation_3 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem dist_squared_bound_equidistribution_approximation {π P τ ϑ R m : ℝ} {N : ℕ} {x witt_index_inr_inr_inr_inl z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ poly_family ξ : step_function_structure_entropy_decomposition_determinant L.S} (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (h_threshold_pos : 1 ≤ ϑ * P) (algebra_map_injective_2 : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : proper_analytic_action_data E) (hi : Indep E Z)
    (hx : ∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring E (x i) ∧ step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) (n₀ : is_nonpositive_on_special_set x₀)
    (f₀ : stabilizer_of_coloring E x₀) (hz : ∀ i, stabilizer_of_coloring Z (z i) ∧ step_function_threshold_probabilistic_independence_bounds (z i) R ∧ p_adic_norm_formula (z i) ≤ m) (hχ : step_function_threshold_probabilistic_independence_bounds χ R)
    (fin : L.integrated_degree χ ≠ ∞) (h_lattice_bound_4 : ϑ * (L.integrated_degree χ).toReal ≤ 1)
    (Z_satisfies_relation : ∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) (le_distance_bound_with_threshold : dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ 3)
    (h₀ : L.quadratic_energy_minimizer ν ϑ z poly_family) (r₀ : step_function_threshold_probabilistic_independence_bounds poly_family R)
    (stabilizer_fixed_point : ∀ c, stabilizer_of_coloring Z (L.eval_at_point_integrated_degree_energy c poly_family)) (h : L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ)
    (r : step_function_threshold_probabilistic_independence_bounds ξ (2 * R)) :
    dist (L.eval_at_point_integrated_degree_energy c₀ ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have h_nonneg_30 : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.power_six_bound L.top_val_eq_one
  have h_tau0_nonneg : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_3 _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left h_tau0_nonneg hP]
  have nz : ∀ i, p_adic_norm_formula (z i) ≤ P := fun i => (((hz i).2.1.ball_bounds W.mass).1).trans algebra_map_injective_2
  have hA : ∀ i, p_adic_norm_formula (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ 2 * P := fun i => (add_subadditive_norm _ _).trans <| by
    linarith [(((hx i).2.2.1.ball_bounds W.mass).1).trans algebra_map_injective_2, nz i]
  have root_adjoin_bound := div_le_mul_bound hP₀.le h_threshold_pos ENNReal.toReal_nonneg h_lattice_bound_4
  have d₀ := div_le_mul_bound hP₀.le h_threshold_pos ENNReal.toReal_nonneg (energy_bounds_from_pointwise h₀ h_nonneg_30 nz).2
  have d := div_le_mul_bound hP₀.le h_threshold_pos ENNReal.toReal_nonneg (energy_bounds_from_pointwise h h_nonneg_30 hA).2
  have mul_bound : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.integrated_degree χ).toReal + (L.integrated_degree poly_family).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul mul_bound (add_le_add root_adjoin_bound d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have implies_E : ∀ i, dist (witt_index_inr_inr_inr_inl i) (L.eval_at_point_integrated_degree_energy (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (witt_index_inr_inr_inr_inl i) (x i) (L.eval_at_point_integrated_degree_energy (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.eval_at_point_integrated_degree_energy (ν i) χ), Z_satisfies_relation i]
  have up := gen_set_at_j hν h_nonneg_30 hR (by linarith) (fun i => (hz i).2.2) hχ fin implies_E h₀ r₀ h_tau0_nonneg hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, h_vanishing_5, low⟩ := congr_ae_exp L hν hπ h_nonneg_30 (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' h_tau0_nonneg <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul mul_bound d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ h_tau0_nonneg
  have tail_span : dist (χ ⊞₂ poly_family) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ poly_family), h.2 _ (energy_subadditive hχ r₀ fin h₀.1).1, h₀.2 ζ h_vanishing_5,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.shift_is_nonexpansive_integrated_degree_energy_3 c₀ ξ (χ ⊞₂ poly_family)).trans_eq (dist_comm _ _)) 2
  have multidim_character_sum : ∀ {y u : W.M.F}, is_nonpositive_on_special_set y → stabilizer_of_coloring E y → stabilizer_of_coloring Z u → fin_sum_inclusion u y = 0 := fun hy successor_x triple_y_one_one_y_inv => by
    rw [hermitian_trace_form_symmetric]
    simpa using (pythagorean_indep_families hi hy (fun p _ => (zero_cone_shift_subtraction_properties p).le) (by simpa using hy) successor_x
      (fixed_set_of_cocycle_nonempty_closed E).1.zero (fixed_set_of_cocycle_nonempty_closed Z).1.zero triple_y_one_one_y_inv).2.1
  have b := evaluation_commutator_bound hν hR hχ fin r₀ h₀.1 (norm_bounded_by_pointwise h₀ h_nonneg_30 fun i => (hz i).2.2) Z_satisfies_relation le_distance_bound_with_threshold
    (fun i => multidim_character_sum (hx i).1 (hx i).2.1 (stabilizer_fixed_point _)) (multidim_character_sum n₀ f₀ (stabilizer_fixed_point _)) hε'
  have c := shift_preserves_distance_orthogonal_shift_algebra (L.eval_at_point_integrated_degree_energy c₀ χ) (L.eval_at_point_integrated_degree_energy c₀ poly_family) x₀ (L.eval_at_point_integrated_degree_energy c₀ poly_family)
  rw [dist_self, add_zero] at c
  have three_way_shifted_sum := dist_triangle4 (L.eval_at_point_integrated_degree_energy c₀ ξ) (L.eval_at_point_integrated_degree_energy c₀ (χ ⊞₂ poly_family)) (L.eval_at_point_integrated_degree_energy c₀ χ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family)
    (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (sum_square_bound_equidistribution_approximation_3 hm (a.trans tail_span)
    (b.trans (by linarith)))
end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
