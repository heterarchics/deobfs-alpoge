import Proofs.valuation_log_exponent
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem finite_place_log_identity_height_and_lattice_definitions (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (finite_place_log_exponent v y : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * finite_place_abs_norm_height_and_lattice_definitions v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := Real.log_pos (by linarith [norm_of_finite_place_ge_two v])
  have valuation_bound_submodule_2 : 0 < finite_place_abs_norm_height_and_lattice_definitions v := by linarith [norm_of_finite_place_ge_two v]
  have h_v_pos : 0 < v y := FinitePlace.pos_iff.mpr hy
  have boolean_component_weight : Real.log (v y) = -((m : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul h_v_pos.ne' (pow_pos valuation_bound_submodule_2 m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : finite_place_log_exponent v y = m := by
    unfold finite_place_log_exponent
    rw [boolean_component_weight, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, boolean_component_weight, neg_neg]

theorem auxiliary_resultant_height_bound {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (h_is_integral : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (h_infinite_place : InfinitePlace K → Fin n → Fin R) (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_infinite_place w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0) :
    lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L' T h_infinite_place main_upper_bound_expression) (fun v i => finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_infinite_place main_upper_bound_expression x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) +
        n * Module.finrank ℚ K * c := by
  have log_lead_exists : ∀ v : FinitePlace K, 0 < finite_place_sup_norm v x := fun v => finite_place_eval_pos v hx
  have h_sup_norm_le_one : ∀ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_integral_le_one_height_and_lattice_definitions v (hxi j)) zero_le_one
  have minpoly_nat_degree_ne_zero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have psi_single_dot_v_eq_psi_v : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have power_2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) - Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x)) +
        (w.mult : ℝ) * (n * (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (h_infinite_place w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (h_infinite_place w i) ⬝ᵥ x)) - Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x)) +
          (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (h_infinite_place w i) := by exact_mod_cast hm _
      rw [psi_single_dot_v_eq_psi_v, map_mul, infinite_place_nat_cast_height_and_lattice_definitions,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (h_infinite_place w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have option_elim_selector : ∀ v ∈ T, -∑ i, (finite_place_log_exponent v (L' (main_upper_bound_expression v i) ⬝ᵥ x) : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) ≤
      ∑ i, (Real.log (v (L (main_upper_bound_expression v i) ⬝ᵥ x)) - Real.log (finite_place_sup_norm v x)) := by
    intro v boolean_component_weight
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (main_upper_bound_expression v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v boolean_component_weight i)
    have hy0 : L' (main_upper_bound_expression v i) ⬝ᵥ x ≠ 0 := by
      rw [psi_single_dot_v_eq_psi_v]
      exact mul_ne_zero (minpoly_nat_degree_ne_zero _) (hT v boolean_component_weight i)
    have hy' : 0 < v (L' (main_upper_bound_expression v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (main_upper_bound_expression v i) ⬝ᵥ x) ≤ v (L (main_upper_bound_expression v i) ⬝ᵥ x) := by
      rw [psi_single_dot_v_eq_psi_v, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (finite_place_integral_le_one_height_and_lattice_definitions v (nat_cast_is_integral_height_and_lattice_definitions _))
    have h2 := finite_place_log_identity_height_and_lattice_definitions v hy0 (dot_product_preserves_integrality (fun j => h_is_integral _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (log_lead_exists v).le (h_sup_norm_le_one v)
    linarith
  have swap_flag := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => power_2 w
  have product_cardinality_term := Finset.sum_le_sum option_elim_selector
  rw [Finset.sum_add_distrib] at swap_flag
  rw [Finset.sum_neg_distrib] at product_cardinality_term
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have bounded_rational_projection_from_linear_map := lhs_log_decomposition L T h_infinite_place main_upper_bound_expression hx hI hT
  simp only [lattice_volume_bound, zeta_function_structure.mk_place_matrix_data]
  rw [e1] at swap_flag
  linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
