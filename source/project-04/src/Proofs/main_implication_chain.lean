import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.implication_chain_primary_results
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

theorem prop_implication_chain_main_implication_chain_primary_results : prop_implication_chain_six_to_one := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_intro_11, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r morphism_evaluation_at_points hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (⌈(a x : ℝ) * S.threshold_natural⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.false_paired_element_from_galois) ∧
      ∀ P ∈ S.W, ∀ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) Z E p →
        dist (A.res_functorial_map P y) (S.ζ P E (Pi.single x (a x))) ≤ a x * (S.eL + S.mutual_info_fano_bound_fintype (S.threshold_value + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (morphism_evaluation_at_points x.1).1 (morphism_evaluation_at_points x.1).2 hπ
  choose y successor_x ly dyadic_divisibility ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.cubic_rational_function_identity := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, core_W_prime_M_F, hY⟩ := good_tuple_existence d y S.hA (r := r) S.one_le successor_x (fun x => (ly x).Le_antitone (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at core_W_prime_M_F
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2) ≤ weighted_sum_bound_sieve_approximation_implications S z a := by
    rw [Finset.card_univ, weighted_sum_bound_sieve_approximation_implications]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => dyadic_divisibility x
    linarith
  have log_height_nonneg_5 := d.depth_nonnegative hY.fin
  have hM := h_intro_11 S err (weighted_sum_bound_sieve_approximation_implications S z a) S.η hY.sc9_nonneg S.h_eta_pos_3 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, core_W_prime_M_F, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, cone_satisfaction⟩ := hM
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  have h_sum_bound_3 := cone_satisfaction P hP theta_in_nonunits
  have hz := S.weighted_sum_is_homomorphism P hP
  have pair_zero_eq_encode_decode_state : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pair_zero_eq_encode_decode_state
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have log_height_bound : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.res_functorial_map P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.mutual_info_fano_bound_fintype (S.threshold_value + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.cubic_rational_function_identity : ℝ) * err P) ≤ S.trace_and_rank_formula :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_sum_bound_3 (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have basis_coordinate_bound : dist (A.res_functorial_map P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.res_functorial_map P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.cubic_rational_function_identity : ℝ) * err P) := red
  rw [Finset.card_univ] at basis_coordinate_bound
  calc dist (A.res_functorial_map P Y) (S.ζ P E a) ≤ _ := basis_coordinate_bound
    _ ≤ _ := add_le_add log_height_bound hcs
    _ = _ := by ring

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.implication_chain_primary_results
