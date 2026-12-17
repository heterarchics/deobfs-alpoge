import Proofs.parameter_inequality_chain
import Proofs.linear_diff_operator
import Proofs.adjoin_root_matrix_norm

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial entropy_decomposition_determinant
open D (bound_scaled_by_degree)
open height_bound_monomial_system (log_house)

section
variable {F : Type} [Field F] [NumberField F]

theorem root_of_derivative_height_bound (hS : resultant_degree_bounds) (hR : log_height_bounds_2) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {index_type_b_index_type_construction : (𝓞 F)[X][X]}
    (hG : weighted_shape_condition a N index_type_b_index_type_construction) {Λ : ℝ} (hΛ : bounded_by_m index_type_b_index_type_construction Λ) (nat_in_lambda : (N : ℝ) ≤ Λ) (kernel_nonzero : poly_resultant (up index_type_b_index_type_construction) (derivative (up index_type_b_index_type_construction)) ≠ 0)
    {t : F} (ht : (poly_resultant (up index_type_b_index_type_construction) (derivative (up index_type_b_index_type_construction))).eval t = 0) :
    diophantine_approximation_height_bounds.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + lift_to_extended_index a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans nat_in_lambda
  have is_unit_preserved_under_ring_map : (poly_resultant index_type_b_index_type_construction (derivative index_type_b_index_type_construction)).map (algebraMap (𝓞 F) F) = poly_resultant (up index_type_b_index_type_construction) (derivative (up index_type_b_index_type_construction)) := by
    rw [derivative_map]
    exact D.norm_commutes_with_ring_hom_root_height_bounds_3 (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative index_type_b_index_type_construction).coeff i = index_type_b_index_type_construction.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : bounded_by_m (derivative index_type_b_index_type_construction) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.house_integral_mul_log ((index_type_b_index_type_construction.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.log_house_nat_plus_one_bound (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold log_house at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := index_type_b_index_type_construction) (by rw [hG.deg]; omega)]
      simp [log_house, house, h0]
  obtain ⟨total_coeff_degree, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hS a N F index_type_b_index_type_construction (derivative index_type_b_index_type_construction) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => kernel_nonzero (by rw [← is_unit_preserved_under_ring_map, h, Polynomial.map_zero])) total_coeff_degree log_height_upper_bound_height_bounds_and_monotonicity (by rw [is_unit_preserved_under_ring_map]; exact ht)

end

theorem auxiliary_quantity_lower_bounds {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d) :
    lift_to_extended_index a N 1 ≤ lift_to_extended_index a N d ∧ 0 ≤ lift_to_extended_index a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ lift_to_extended_index a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ lift_to_extended_index a N d ∧ 120 * (d : ℝ) ≤ lift_to_extended_index a N d ∧ (N : ℝ) ≤ lift_to_extended_index a N d ∧
      (upper_degree_bound a N : ℝ) + 1 ≤ lift_to_extended_index a N d ^ 2 ∧ lift_to_extended_index a N d ≤ (bound_scaled_by_degree (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ lift_to_extended_index a N d := by
  obtain ⟨-, k₂, -, k₄, h5_witness, -, h_k1_bound, h_chain_inequality⟩ := parameter_chain_inequalities ha hN moller_column_decomposition
  have hBc : lift_to_extended_index a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold lift_to_extended_index; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : lift_to_extended_index a N 1 ≤ lift_to_extended_index a N d := by
    unfold lift_to_extended_index; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ lift_to_extended_index a N 1 := by unfold lift_to_extended_index; positivity
  have b_le_approximation : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ lift_to_extended_index a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold lift_to_extended_index
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_polarization : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ lift_to_extended_index a N d := by
    refine le_trans ?_ hB1
    unfold lift_to_extended_index
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have h_l1_norm_height : 120 * (d : ℝ) ≤ lift_to_extended_index a N d := by rw [hBc]; exact_mod_cast h_chain_inequality
  have hBN : (N : ℝ) ≤ lift_to_extended_index a N d := by rw [hBc]; exact_mod_cast h_k1_bound
  have h_alg_indep_basis : (upper_degree_bound a N : ℝ) + 1 ≤ lift_to_extended_index a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have hb_cast_k : lift_to_extended_index a N d ≤ (bound_scaled_by_degree (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have h_divisibility_5 : 20 * ((max a d : ℕ) : ℝ) ≤ lift_to_extended_index a N d := by rw [hBc]; exact_mod_cast h5_witness
  exact ⟨hB1, hB0, b_le_approximation, h_polarization, h_l1_norm_height, hBN, h_alg_indep_basis, hb_cast_k, h_divisibility_5⟩

end bounded_height_framework.irreducibility_height_bounds
