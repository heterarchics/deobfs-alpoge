import Proofs.implication_chain_framework
import Proofs.valuation_approximation_3

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.degree_weight_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.implication_chain_framework

theorem degree_sum_over_fiber {A : adelic_structure} (d : entropy_structure A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : geometric_setup_linear_recurrence_and_polynomial_bounds Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.degree_invariant_under_torsor (F.g v)⁻¹ (F.E.fin v)
    rw [F.approximation_step_frobenius_approximation_convergence v] at e ⊢
    have back : A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem weight_equals_k_times_rho {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : geometric_setup_linear_recurrence_and_polynomial_bounds Z α γ y ρ k N H π') :
    (F.E.total_rank_sum : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem prop_imp_chain_f_holds_degree_weight_identities : prop_implication_chain_f_implication_chain_framework := by
  intro _hV hW hypothesis_h h_extra_40 h_last_hypothesis
  obtain ⟨-, -, -, -, -, -, -, -, -, smooth_number_scalar_smooth_number_sieve_bounds, -, -, smooth_number_log_bound_proof, smooth_number_unit_coprime_proof, -, -, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T h_theta_param hH hT
  obtain ⟨-, pfaffian_as_determinant_of_submatrix, extended_node_to_base⟩ := h_theta_param
  obtain ⟨total_coefficient_gap, good_reduction, h_coeff_gap, distance_p1X_2L⟩ := S.hA.goodReduction F.E
  have h_matrix_eq : (F.E.total_rank_sum : ℝ) = k * ρ := weight_equals_k_times_rho F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, total_coefficient_gap P * Real.log (P : ℕ) ≤ 2 * ((k : ℝ) * ρ) * F.step_integral S := by
    intro t
    refine (h_coeff_gap t).trans (le_of_eq ?_)
    rw [h_matrix_eq, degree_sum_over_fiber d F, F.H_eq_via_subtype]
    unfold geometric_setup_linear_recurrence_and_polynomial_bounds.step_integral
    ring
  have m1 := smooth_number_log_bound_proof S total_coefficient_gap (2 * ((k : ℝ) * ρ) * F.step_integral S) S.η good_reduction S.h_eta_pos_4 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 pfaffian_as_determinant_of_submatrix) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have nonvanishing_log_representation : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have norm_times_unit : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul norm_times_unit e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a_le_t_minus_invR_times_J_with_Q := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have double_poly_map := smooth_number_unit_coprime_proof S s.2 T pfaffian_as_determinant_of_submatrix (by push_cast; exact hb2)
  have implication_chain_5 := smooth_number_scalar_smooth_number_sieve_bounds S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧ IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => smooth_number_unit_coprime_proof S (s.1 - N v * s.2) T (sub_ne_zero.2 (extended_node_to_base v)) (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨sl2_triple_module_conversion, c1, h1⟩ := m1
  obtain ⟨etale_lifting, c2, h2⟩ := double_poly_map
  obtain ⟨complex_p_adic_instances, matrix_divisibility_implies_subspace_preservation, h3⟩ := implication_chain_5
  refine ⟨sl2_triple_module_conversion ∪ etale_lifting ∪ complex_p_adic_instances, ?_, ?_⟩
  · have u1 := Finset.card_union_le (sl2_triple_module_conversion ∪ etale_lifting) complex_p_adic_instances
    have primrec_snd_unpair := Finset.card_union_le sl2_triple_module_conversion etale_lifting
    have hc : ((sl2_triple_module_conversion ∪ etale_lifting ∪ complex_p_adic_instances).card : ℝ) ≤ sl2_triple_module_conversion.card + etale_lifting.card + complex_p_adic_instances.card := by
      have : (sl2_triple_module_conversion ∪ etale_lifting ∪ complex_p_adic_instances).card ≤ sl2_triple_module_conversion.card + etale_lifting.card + complex_p_adic_instances.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at matrix_divisibility_implies_subspace_preservation
    calc ((sl2_triple_module_conversion ∪ etale_lifting ∪ complex_p_adic_instances).card : ℝ) ≤ sl2_triple_module_conversion.card + etale_lifting.card + complex_p_adic_instances.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.step_integral S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, etale_lifting_3⟩, p_adic_instances⟩ := hB
    have q_bracket_bound : total_coefficient_gap P ≤ S.η := h1 P hP hB1
    obtain ⟨pm_identity, -⟩ := h2 P hP etale_lifting_3
    have ev_negation_identity := h3 P hP p_adic_instances
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun e => pm_identity ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (ev_negation_identity v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨exponential_size_bound, product_le_exponential⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have of_target := shear_update_and_product_bounds.dist_bound_via_algebraic_closure F.E F.degree_shifted_map P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((distance_p1X_2L P E' red).2 s off).trans (by
        rw [h_matrix_eq]
        exact mul_le_mul_of_nonneg_left q_bracket_bound (by positivity))) hinj hP2 hP1
    exact ⟨pm_identity, hinj, hP1, Real.le_sqrt_of_sq_le of_target⟩

end bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.degree_weight_identities
