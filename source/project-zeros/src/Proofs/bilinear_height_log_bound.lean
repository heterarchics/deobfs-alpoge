module

public import Proofs.sieve_log_inequality
public import Proofs.eisenstein_lattice_construction
public import Proofs.eisenstein_triple_coprime
public import Proofs.eisenstein_lattice_prime_factors
public import Proofs.submodule_distance_matrix
public import Proofs.entropy_energy_height_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem log_cubic_upper_bound_bilinear_height_log_bound {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + entropy_bound_m (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * entropy_bound_m (4 * R₀ + 3)) +
        3 * entropy_bound_m ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have h_n_ge_four : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast h_n_ge_four
  have h_r_ge_one : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have one_le_radius : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have h_log_height_nonneg_4 : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := log_doubling_inequality (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := eisenstein_lattice_construction.entropy_bound_log_upper (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have double_poly_map := eisenstein_lattice_construction.entropy_bound_log_upper (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have implication_chain_3 := eisenstein_lattice_construction.entropy_bound_log_upper (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have h_pow_pos_7 : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans linear_le_tower hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have q_bracket_bound : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_pow_pos_7
    linarith
  have pm_identity : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_pow_pos_7
    linarith
  have ev_negation_identity : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * entropy_bound_m (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have filter_eval_clear_denominator : 160 * (R₀ : ℝ) ^ 2 * X + 3 * entropy_bound_m (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at double_poly_map; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX h_log_height_nonneg_4 (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left filter_eval_clear_denominator (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have four_arg_typed_product : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this h_pow_pos_7
    linarith
  push_cast at m1 implication_chain_3
  nlinarith

theorem d_property_for_large_C_bilinear_height_log_bound_2 {C : ℝ} (hC : 777 ≤ C) : d.descent_inequality C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : eisenstein_lattice_construction.four_distinct_indices a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have h_matrix_eq := h.total_rank_sum
  have rank_three_deg := h.volume_equals_three_R0
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have imaginary_part_inequality : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have norm_nonneg_z : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have h_entropy_bound_5 := entropy_matrix_height_bounds.distance_log_bound d (hfin 0) norm_nonneg_z hca
  have nonvanishing_log_representation : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [nonvanishing_log_representation] at h_entropy_bound_5
  have hb := h.congr_ae_exp d h_entropy_bound_5
  have hab' := h.gen_set_at_j d (d_property_for_large_C_bilinear_height_log_bound_4 d (le_refl 200))
  have hg := matrix_submodule_construction.degree_lower_bound_large_e h.scaled_cardinality d ν (show 2 * h.scaled_cardinality.total_rank_sum ≤ 2 * E.total_rank_sum by rw [rank_three_deg, h_matrix_eq]; omega)
  have hH : h.scaled_cardinality.H = 1 := rfl
  have h3 : ∑ v, -d.corrected_integral_def ν (h.scaled_cardinality.z v) = -(d.corrected_integral_def ν (E.z 0) + d.corrected_integral_def ν (E.z 1) + d.corrected_integral_def ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := log_cubic_upper_bound_bilinear_height_log_bound hR₀ hR₁ h_matrix_eq
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have eight_le_nine : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.total_rank_sum : ℝ) ^ 3 * Real.log (2 * E.total_rank_sum) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.total_rank_sum : ℝ)) = ((2 * E.total_rank_sum : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have orbit_separation_2 := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end additive_combinatorics_sieve.entropy_admissibility
