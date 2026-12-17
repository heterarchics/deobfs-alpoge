module
public import Proofs.rational_point_cardinality_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition

theorem main_decomposition_theorem_cardinality_bounds_decomposition_3 (hR : power_product_simplification_2) (hE : power_exponent_inequality_2) (hH : hilbert_irreducibility_bound) :
    main_decomposition_theorem_cardinality_bounds_decomposition_2 := by
  intro M K₀ K₁ U hM hK₀ hK₁ hU n m hm X hX I T total_coeff_degree hdim hT
  obtain ⟨P, h_intro_var_10, hP⟩ := hM n m hm X hX I T total_coeff_degree hdim hT
  have h_r_bound_le_qy : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have log_height_nonneg_2 : 0 ≤ X ^ (1 / (n + 1) : ℝ) := zero_le_one.trans h_r_bound_le_qy
  have ha : (0 : ℝ) ≤ M n := by positivity
  have hb : (0 : ℝ) ≤ M n * (M n * K₀ (2 * (n + 1) * M n)) := by positivity
  have he : (0 : ℝ) ≤ M n * K₁ ((n + 1) * M n) := by positivity
  have hu : (0 : ℝ) ≤ M n * U (M n) := by positivity
  have h_finite_set_2 : ∀ j, ((P j).card : ℝ) ≤ ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
      M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left h_r_bound_le_qy ha
    have h2 := mul_le_mul_of_nonneg_left h_r_bound_le_qy hu
    have h3 := mul_nonneg hb log_height_nonneg_2
    have h4 := mul_nonneg he log_height_nonneg_2
    have h5 := mul_nonneg hu log_height_nonneg_2
    have reduction_coordinate_height_dichotomy := mul_nonneg ha log_height_nonneg_2
    rcases hP j with h | h | h | h
    · have hc : ((P j).card : ℝ) ≤ M n := by exact_mod_cast h
      nlinarith
    · have hc := hR K₀ m (M n) n X (P j) hK₀ hX h
      nlinarith
    · have hc := hE K₁ m (M n) n X (P j) hK₁ hX h
      nlinarith
    · have hc : ((P j).card : ℝ) ≤ M n * U (M n) := by exact_mod_cast hH U m (M n) (P j) hU h
      nlinarith
  have hcard : (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h_intro_var_10).trans Finset.card_biUnion_le
  calc (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := hcard
    _ ≤ ∑ _j : Fin (M n), ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
        M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) :=
      Finset.sum_le_sum fun j _ => h_finite_set_2 j
    _ = (total_piece_count_bound M K₀ K₁ U n : ℝ) * X ^ (1 / (n + 1) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, total_piece_count_bound]
      push_cast
      ring

end bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition
