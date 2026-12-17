import Proofs.descent_frame_reduction

namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

namespace valuation_structure_valuation_derivation_core
variable {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t : κ}

theorem decompose_height4_element {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ norm_of_two_eq_half ∈ G.C, X = n1 * t ^ 4 + norm_of_two_eq_half := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.twentieth_root_of_J.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := Top_H_cancel (n := 3) (j := 0) (Top_t_pow_t 3) g1 hy' e1
  have ratio_bilinear_derivation_difference : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := Top_H_cancel (n := 4) (j := 0) (Top_t_pow_t 4) hy ((hX.add h0).mono (by norm_num)) ratio_bilinear_derivation_difference
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem decompose_height2_pair {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (norm_inv_two_real_le_one : G.H t 2 r2) (h_homogeneous_dynamics : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ norm_of_two_eq_half ∈ G.C, r1 = j * t ^ 2 + norm_of_two_eq_half ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have variable_inl : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.case_analysis_map h_homogeneous_dynamics).mul (H.twentieth_root_of_J.pow 2)).add hr1).add ((H.twentieth_root_of_J.pow 2).mul norm_inv_two_real_le_one)).mono (by norm_num)
  obtain ⟨n1, d1, norm_of_two_eq_half, d2, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ := decompose_height4_element variable_inl hy hy' e
  have e1 : r1 + norm_of_two_eq_half = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination teichmuller_lift_zero_teichmuller_lift_aggregation + (norm_of_two_eq_half - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.case_analysis_map d1).mul (H.twentieth_root_of_J.pow 2)).add norm_inv_two_real_le_one).add (H.case_analysis_map h_homogeneous_dynamics)).mono (by norm_num)
  have hj := (Top_H_cancel (n := 2) (j := 0) (Top_t_pow_t 2) g2 ((hr1.add (H.case_analysis_map d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, norm_of_two_eq_half, d2, by linear_combination e1 - norm_of_two_eq_half * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end valuation_structure_valuation_derivation_core

theorem additive_valuation_derivation_core (p q : ℝ) : pair_lift_map p * pair_lift_map q = pair_lift_map (p + q) := by
  unfold pair_lift_map; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t

namespace descent_data_structure_valuation_derivation_core_2
variable (C : descent_data_structure_valuation_derivation_core_2 K t)
include C

theorem factorization_xz9 {k₀ k k' : A} (c0 : element_in_image_of_embedding k₀) (pair_eliminate : element_in_image_of_embedding k) (h_computable_k : element_in_image_of_embedding k') :
    ∃ y y', mem_gauss_valuation_set 3 y ∧ mem_gauss_valuation_set 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  have gp := C.gp
  have h_renaming_exists_3 := C.h_renaming_exists_3
  have h_renaming_exists_2 := C.h_renaming_exists_2
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.diff_eighth_powers

theorem factorization_x9z {k₀ k k' : A} (c0 : element_in_image_of_embedding k₀) (pair_eliminate : element_in_image_of_embedding k) (h_computable_k : element_in_image_of_embedding k') :
    ∃ y y', mem_gauss_valuation_set 3 y ∧ mem_gauss_valuation_set 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have nested_aeval_evaluation_map := C.nested_aeval_evaluation_map
  have degree_shifted_map := C.degree_shifted_map
  have gp := C.gp
  have h_renaming_exists_3 := C.h_renaming_exists_3
  have h_renaming_exists_2 := C.h_renaming_exists_2
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.diff_eighth_powers + k₀ * C.x * C.z * C.eq

theorem fractional_tail_sum (k₀ k k' : A) (h1 : cross_pair_norm (C.z ^ 8 - k * T ^ 8 - k') ≤ pair_lift_map (7 / 4)) (h2 : cross_pair_norm (C.p - k₀ * C.x * C.z) ≤ pair_lift_map (3 / 2)) :
    cross_pair_norm (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ pair_lift_map (13 / 4) := by
  rw [norm_neg_eq_norm_valuation_derivation_core]
  calc _ ≤ _ := valuation_mul_nonneg _ _
    _ ≤ pair_lift_map (7 / 4) * pair_lift_map (3 / 2) := mul_le_mul h1 h2 (norm_nonneg_valuation_derivation_core _) (function_positivity _).le
    _ = pair_lift_map (13 / 4) := by rw [additive_valuation_derivation_core]; norm_num

theorem combined_valuation_bound_multi_function_approximation {k₀ k k' : A} (c0 : element_in_image_of_embedding k₀) (pair_eliminate : element_in_image_of_embedding k) (h_computable_k : element_in_image_of_embedding k')
    (h1 : cross_pair_norm (C.z ^ 8 - k * T ^ 8 - k') ≤ pair_lift_map (7 / 4)) (h2 : cross_pair_norm (C.p - k₀ * C.x * C.z) ≤ pair_lift_map (3 / 2)) :
    (∃ y y', mem_gauss_valuation_set 3 y ∧ mem_gauss_valuation_set 3 y' ∧ cross_pair_norm (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ pair_lift_map (13 / 4)) ∧
    ∃ y y', mem_gauss_valuation_set 3 y ∧ mem_gauss_valuation_set 3 y' ∧ cross_pair_norm (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ pair_lift_map (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.factorization_xz9 c0 pair_eliminate h_computable_k
  obtain ⟨u, u', f, f', e'⟩ := C.factorization_x9z c0 pair_eliminate h_computable_k
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.fractional_tail_sum k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.fractional_tail_sum k₀ k k' h1 h2⟩
end descent_data_structure_valuation_derivation_core_2

end bounded_height_framework.valuation_derivation_core
