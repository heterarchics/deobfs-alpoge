module
public import Proofs.mahler_measure_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem lower_bound_preserved_under_array_transform {A : ℕ → ℕ → ℕ → ℕ} (hL : lower_bound_explicit_function A) (hP : power_vector_mahler_bound) (hS : aeval_expansion_height_and_lattice_definitions_2)
    (hM : mahler_measure_coefficient_bound_height_and_lattice_definitions_3) (hR : root_evaluation_bound) (hH : height_exponential_bound_conjecture) (h_last_5 : root_separation_bound_conjecture) (hB : height_basic_inequalities) :
    mahler_measure_bound_property (index_formula A) := by
  intro k d t F _ _ hd σ α P hP0 total_coeff_degree β hβ kernel_nonzero
  obtain ⟨hM1, h_deg⟩ := hM k P hP0 total_coeff_degree
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with matrix_def_proof
  have m_pos_x : 0 < M := by linarith
  obtain ⟨hα0, log_height_bound⟩ := hB.1 F 1 ![α]
  set hh := height_bound_alpha ![α] with h_sum_eq_12
  have norm_le_one_2 : 1 ≤ hh := by linarith
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (index_formula A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [index_formula]; push_cast; ring
  rw [hcast]
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbound_3 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := h_last_5 k P hP0 total_coeff_degree (σ α) β hPa hβ (Ne.symm kernel_nonzero)
    refine le_trans ?_ hsep
    apply mul_le_mul _ hbound_3 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P total_coeff_degree
  have h_measure_bound : ∑ j, σ (power_vector k α j) * (coeff_pair_eval k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have h_linear_map_3 := hL (k + 1) d t F hd σ (power_vector k α) (coeff_pair_eval k P) h_measure_bound
  rw [← hsum] at h_linear_map_3
  have bounded_integral_power_and_root := hR k P total_coeff_degree (σ α) β hβ
  have h_s_c_ne_zero : coeff_pair_eval k P ≠ 0 := by
    intro h; apply h_measure_bound; simp [h]
  have hs1 : 1 ≤ sup_norm_integer_vector (coeff_pair_eval k P) := hB.2 _ _ h_s_c_ne_zero
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (power_vector k α)
  have house_pow_le_pow_house := hP F k α
  have eval_nonzero_2 : height_bound_alpha (power_vector k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : height_bound_alpha (power_vector k α) = hh + (height_with_unity_prepended (power_vector k α) - height_with_unity_prepended ![α]) := by
      simp only [h_sum_eq_12, height_bound_alpha]; ring
    rw [e1]
    have : (k : ℝ) * height_with_unity_prepended ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) transition_matrix_existence
    nlinarith
  have h_coeff_bound_4 := hH F σ α
  rw [hd] at h_coeff_bound_4
  set lattice_reindexing_linear_maps := max 1 ‖σ α‖ with hHs
  have h_one_le_reindexing : 1 ≤ lattice_reindexing_linear_maps := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have desc_factor : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have h_e_eq_zero : 0 ≤ E := by rw [desc_factor]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ sup_norm_integer_vector (coeff_pair_eval k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_deg (by linarith)
  have two_pow_k_bound : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow two_pow_k_bound.le m_pos_x.le, Real.rpow_def_of_pos two_pow_k_bound, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * lattice_reindexing_linear_maps ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * lattice_reindexing_linear_maps ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * sup_norm_integer_vector (coeff_pair_eval k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := h_linear_map_3
      _ ≤ ‖σ α - β‖ * 2 ^ k * lattice_reindexing_linear_maps ^ k * M := bounded_integral_power_and_root
      _ = ‖σ α - β‖ * (2 ^ k * lattice_reindexing_linear_maps ^ k * M) := by ring
  have m_le_m_sq : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [desc_factor]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add m_pos_x]; ring_nf
  have l_maps_to_zero : lattice_reindexing_linear_maps ^ k ≤ Real.exp ((k : ℝ) * (d * height_with_unity_prepended ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h_coeff_bound_4 k
  have two_pow_bound : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log two_pow_k_bound, Real.log_pow]
  have exp_nilpotent_intertiner : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * lattice_reindexing_linear_maps ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * height_with_unity_prepended ![α]))) := by
          rw [two_pow_bound]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * height_with_unity_prepended ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left eval_nonzero_2 h_poly_coeff_nonneg
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [desc_factor]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left h_log_two_nonneg transition_matrix_existence
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * height_with_unity_prepended ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * height_with_unity_prepended ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
            have := mul_le_mul_of_nonneg_left hc transition_matrix_existence
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right transition_matrix_existence h_log_two_nonneg
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) norm_le_one_2
          have reduction_coordinate_height_dichotomy : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * lattice_reindexing_linear_maps ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * lattice_reindexing_linear_maps ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * lattice_reindexing_linear_maps ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [m_le_m_sq]; exact mul_le_mul_of_nonneg_right exp_nilpotent_intertiner (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * height_bound_alpha (power_vector k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * lattice_reindexing_linear_maps ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
