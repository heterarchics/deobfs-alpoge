module

public import Proofs.equidistribution_box_approximation
public import Proofs.energy_decomposition_bound_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

section step_function_structure_matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem integrality_transfer {z : M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : step_function_threshold_probabilistic_independence_bounds z R := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem distance_approximation_bound_equidistribution_approximation_3 (hM : M.lift_sum_formula = 1) (R : ℕ) (z : M.F) :
    dist z (matrix_step_filtration_foundations.trunc_id_of_bounded R z) ≤ dist z (z.is_rat_trunc R) + 1 := by
  have h_approx_bound_21 : dist (z.is_rat_trunc R) (matrix_step_filtration_foundations.trunc_id_of_bounded R z) ≤ 1 := by
    have := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) one_pos (z.is_rat_trunc R)
    rwa [show lift_sum_formula (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.is_rat_trunc R) (matrix_step_filtration_foundations.trunc_id_of_bounded R z)]

def injective_construction {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K)
  det v := one_point_det_nonzero_probabilistic_independence_bounds (c v)
  reduced_matrix_construction := injective_pairwise_cross_product h
  z v := matrix_step_filtration_foundations.trunc_id_of_bounded R (z v)
  R _ := R
  int v := matrix_step_filtration_foundations.trunc_satisfies_bound R (z v)

variable [Infinite K] {hM : M.lift_sum_formula = 1}

theorem discriminant_bound_quarter_sq (hM : M.lift_sum_formula = 1) {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) :
    D.prime_power_vanishing.digit_weighted_with_piecewise_gamma ≤ (D.is_real_vector : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (1, 0))
  have last_component_5 : ∀ p : K × K, p ≠ 0 → p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set p) = N := fun p hp =>
    (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 (by rw [← D.prime_power_vanishing.self_discriminant_is_square hp, D.prime_power_vanishing.self_discriminant_is_square p₀])
  have hcon : ∀ v, D.prime_power_vanishing.local_energy_density (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (matrix_step_filtration_foundations.height_limit_upper_lower_bounds (D.det v) D.prime_power_vanishing _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans ?_))
    rw [last_component_5 _ hp]
    exact mul_le_mul_of_nonneg_right ((integrality_transfer (D.int v)).ball_bounds hM).1 (norm_nonneg_normed_cone_structure_3 _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector] at hsum
  have total_coeff_degree := D.norm_of_d_eq_total_norm
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.filtered_ring_structure_witt_verschiebung_filtration, D.prime_power_vanishing.self_discriminant_is_square p₀] at total_coeff_degree
  nlinarith [sq_nonneg ((D.is_real_vector : ℝ) - 2 * N)]

theorem exists_height_bounded_element (L : term_znkbkc M hM) {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) : ∃ h : step_function_structure_entropy_decomposition_determinant L.S,
    (∀ s, L.eval_at_point_integrated_degree_energy s h = D.prime_power_vanishing.box_sum_over_finite_set (s, 1)) ∧ step_function_threshold_probabilistic_independence_bounds h D.is_real_vector ∧ L.integrated_degree h ≠ ∞ ∧
      (L.integrated_degree h).toReal ≤ (D.is_real_vector : ℝ) ^ 2 / 4 := by
  obtain ⟨h, homogeneous_form_eval_diophantine_approximation_main_2, eigenvalue_equation_for_P_e, -⟩ := L.hn D
  have last_component_5 : ∀ s, L.eval_at_point_integrated_degree_energy s h = D.prime_power_vanishing.box_sum_over_finite_set (s, 1) := fun s => step_function_structure_entropy_decomposition_determinant.ext (funext (homogeneous_form_eval_diophantine_approximation_main_2 s))
  have hle : L.integrated_degree h ≤ ENNReal.ofReal ((D.is_real_vector : ℝ) ^ 2 / 4) :=
    eigenvalue_equation_for_P_e.trans (ENNReal.ofReal_le_ofReal (discriminant_bound_quarter_sq hM D))
  refine ⟨h, last_component_5, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.shift_preserves_boundedness_integrated_degree_energy 0, last_component_5]
  exact integrality_transfer (D.bound_at_infinity (by simp))
end step_function_structure_matrix_step_filtration_foundations

theorem approximation_height_bound_equidistribution_approximation {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.lift_sum_formula = 1}
    (L : term_znkbkc M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).is_rat_trunc R) ≤ τ)
    (hβ : ∀ s, dist (one_point_weighted_sum_probabilistic_independence_bounds p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_threshold_probabilistic_independence_bounds χ R ∧ L.integrated_degree χ ≠ ∞ ∧ (L.integrated_degree χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.eval_at_point_integrated_degree_energy (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := injective_construction _ hc R fun v : Fin k => Φ (v : ℕ)
  have h_matrix_eq : (D.is_real_vector : ℝ) = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, D, injective_construction]
  obtain ⟨h, last_component_5, aeval_eq_scaled, hfin, eigenvalue_equation_for_P_e⟩ := exists_height_bounded_element L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [h_matrix_eq, hk'.ne'] using aeval_eq_scaled.smul (k : ℝ≥0)⁻¹
  · rw [L.norm_nsmul_homogeneity]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.norm_nsmul_homogeneity, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact eigenvalue_equation_for_P_e.trans_eq (by rw [h_matrix_eq]; ring)
  · have almost_every := (lipschitz_bound_probabilistic_independence_bounds p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((distance_approximation_bound_equidistribution_approximation_3 hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at almost_every
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.shift_nsmul_compat, last_component_5, ← weighted_sum_equals_height p hc hM D (fun _ => rfl) s, hΦ, normed_smul_metric_space.dist_smul_nnreal,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (one_point_weighted_sum_probabilistic_independence_bounds p (fun v : Fin k => (v : ℕ)) D.z s)
      (one_point_weighted_sum_probabilistic_independence_bounds p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
