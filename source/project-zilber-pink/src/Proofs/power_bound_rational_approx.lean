module
public import Proofs.approximation_within_radius
public import Proofs.modular_assignment_setup
import Proofs.norm_approximation_bounds
import Proofs.rational_approximation_4

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace admissible_sequence_structure

theorem power_bound_cs {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (final_assembly_result : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel final_assembly_result]

end admissible_sequence_structure

open admissible_sequence_structure

theorem main_construction_data_additive_combinatorics_sieve.rational_approximation_with_distance_bound (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {k : ℕ} (hk : (k : ℝ) ≤ G)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_sigma_in_s : σ ≤ S) (π π' : Fin k → path_x pair_index_type_entropy_decomposition_determinant) (hπ : ∀ v, (π v).exact_normal_structure ∧ (π' v).exact_normal_structure)
    (hn : ∀ v, p_adic_norm_formula (w.A.F (π v)) ≤ σ ∧ p_adic_norm_formula (w.A.F (π' v)) ≤ σ) {u : w.A.M.F} {R B : ℝ} (hu : IsRat w.d u R B)
    (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.A.M.F,
      (∀ v, IsRat w.d (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) * Real.log G) ∧
        approximates_within_radius (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.weight_exception_sum_bound (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.A.field_map P (y v)) ((w.A.field_map P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨hS, h_s_upper_bound, h_log_nonneg_28, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have wronskian_valuation_bounds : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_s_upper_bound
  have h_min_spec : (0 : ℝ) < G := by linarith
  have term_vzvylp : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds (by norm_num)
  have h_log_nonneg_29 : 0 ≤ Real.log G := Real.log_nonneg wronskian_valuation_bounds
  have h_log_le_4 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have h_sigma_exists_2 : (0 : ℝ) < σ := by linarith
  have h_det_norm_lower_bound : 10 ^ 7 * S ^ 6 ≤ G := (power_bound_cs (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans h_s_upper_bound
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have det_diophantine : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have alg_dep_matroid_closure : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have ring_hom_row_transfer_2 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have main_implication_13 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with h_det_eq_11
  have h_delta_nonneg_3 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 h_min_spec.le) (inv_le_one_of_one_le₀ wronskian_valuation_bounds)
  have delta_eq_pderiv : 1 / G ^ 2 ≤ δ := by rw [h_det_eq_11, inv_pow, one_div]
  have h_pow_nonneg_4 : 0 ≤ S ^ 6 := by positivity
  have h_scale_lower : 100 ≤ G ^ 2 := by nlinarith [h_det_norm_lower_bound, term_vzvylp]
  have h_g_pow_le_omega : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)).trans hΛ
  set L : ℝ := Real.log (σ * G ^ 2) with hL
  have h_comap_eq : Real.log (σ / δ) = L := by rw [h_det_eq_11, inv_pow, div_inv_eq_mul]
  have h_sigma_diff_supported : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ wronskian_valuation_bounds)
  have l_pos : 0 ≤ L := Real.log_nonneg h_sigma_diff_supported
  have h_finrank_le_s : L ≤ 3 * S := by
    rw [hL, Real.log_mul h_sigma_exists_2.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log h_sigma_exists_2 h_sigma_in_s
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + L) ≤ S * (1 + 3 * S) := mul_le_mul h_sigma_in_s (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + L)) := by rw [hr]; ring
    have coroot_commutes_with_other_e : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have h_log_two_nonneg : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => rational_approximation_of_point w.f_prime_additive (hπ v).1 hσ h_delta_nonneg_3 hδ1 (hn v).1
  choose p' hp' using fun v => rational_approximation_of_point w.f_prime_additive (hπ v).2 hσ h_delta_nonneg_3 hδ1 (hn v).2
  simp only [h_comap_eq] at hp hp'
  have h_smul_collinear : R ≤ G ^ 2 := by linarith
  have h_condition_5 : r ≤ G ^ 2 := by linarith
  have h_bound_ge : B ≤ G ^ 2 := hB.trans term_vzvylp
  have sigma_plus_one_bound : 2000 * (σ + 1) ≤ G := by linarith
  have h_reindex_eq_one : 2000 * (σ + 1) ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    rational_addition_approximation w.f_prime_additive ω h_scale_lower delta_eq_pderiv hδ1 h_smul_collinear h_condition_5 h_bound_ge h_reindex_eq_one h_g_pow_le_omega hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [h_log_two_nonneg]
    have h1 : 10 ^ 4 * (R + r + 1) * (2 * Real.log G) ≤ 10 ^ 4 * (82 * S ^ 6) * (2 * S) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 10 ^ 4 * (82 * S ^ 6) * (2 * S) ≤ 2 * 10 ^ 6 * S ^ 7 := by
      have : 10 ^ 4 * (82 * S ^ 6) * (2 * S) = 1640000 * S ^ 7 := by ring
      have : 0 ≤ S ^ 7 := by positivity
      linarith
    have h3 : 2 * 10 ^ 6 * S ^ 7 ≤ G := (power_bound_cs (C := 2 * 10 ^ 6) hS (k := 7) (m := 50) (by norm_num)
      (by norm_num)).trans h_s_upper_bound
    have field_descent_to_valuation : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    rational_addition_approximation w.f_prime_additive ω h_scale_lower delta_eq_pderiv hδ1 hR₁ h_condition_5 hB₁ h_reindex_eq_one h_g_pow_le_omega (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [h_log_two_nonneg]
    have e : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + L) + 4) + 1) * Real.log G -
        (B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * (2 * Real.log G) + 2000 * (σ + 1) +
          10 ^ 4 * (R + r + δ + r + 1) * (2 * Real.log G)) = 2 * 10 ^ 4 * (Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg h_log_nonneg_29 (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have boolean_component_weight : ∀ v, ω.weight_exception_sum_bound (δ + δ) fun P =>
        (dist (w.A.field_map P (w₂ v)) (w.A.field_map P (w₁ v) ⊞₂ w.A.field_map P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.A.field_map P (w₁ v)) (w.A.field_map P (p' v)) + δ) ∧
        (dist (w.A.field_map P (w₁ v)) (w.A.field_map P u ⊞₂ w.A.field_map P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.A.field_map P u) (w.A.field_map P (p v)) + δ) :=
      fun v => prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum ω Finset.univ (fun _ => δ + δ) _ fun v _ => boolean_component_weight v
    refine prime_weight_structure.weight_exception_sum_bound.mono ω cubic_diophantine_bound_for_helper_fn ?_ fun P _ hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [h_det_eq_11]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hpP := (hp v).2.2 P
      have h_hp_proj := (hp' v).2.2 P
      have hmid : dist (w.A.field_map P u ⊞₂ w.A.field_map P (p v)) (w.A.field_map P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (w.A.field_map P u) (w.A.field_map P (p v)) (w.A.field_map P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.A.field_map P (w₂ v)) ((w.A.field_map P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.A.field_map P (w₂ v)) (w.A.field_map P (w₁ v) ⊞₂ w.A.field_map P (p' v)) +
              dist (w.A.field_map P (w₁ v) ⊞₂ w.A.field_map P (p' v))
                ((w.A.field_map P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.A.field_map P (w₁ v)) (w.A.field_map P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.A.field_map P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [h_det_eq_11]; ring

end additive_combinatorics_sieve
