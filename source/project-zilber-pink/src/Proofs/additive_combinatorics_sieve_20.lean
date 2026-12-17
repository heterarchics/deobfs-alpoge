module
public import Proofs.dense_convolution
public import Proofs.piecewise_linear_bump
public import Proofs.onepoint_probabilistic_bounds
public import Proofs.equidistribution_sieve_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem exceptional_set_subset_interval {η l p : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    probabilistic_independence_bounds.holds_for_small_eta η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [probabilistic_independence_bounds.holds_for_small_eta, probabilistic_independence_bounds.lo, probabilistic_independence_bounds.hi_expand, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem injective_embedding_fin3_into_field (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((degree_triple i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : degree_triple i < p := by fin_cases i <;> simp [degree_triple] <;> omega
  have hj : degree_triple j < p := by fin_cases j <;> simp [degree_triple] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [degree_triple]

theorem main_construction_data_additive_combinatorics_sieve.main_existence_theorem_additive_combinatorics_sieve_7 (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (h_root_subfield : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (h_chi_mul_2 : Measurable U) (extension_defect : ∀ μ, U μ ≤ 1)
    (h_u_first : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ weight_fn_2 γ₂ : ℝ → ℝ≥0, Measurable weight_fn_2 ∧ Measurable γ₂ ∧ (∀ μ, (weight_fn_2 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), weight_fn_2 μ - probabilistic_independence_bounds.scaled_length η l = probabilistic_independence_bounds.min_gap_nnreal η l μ) ∧
      ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                  (fun v => l.toNNReal • w.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.digits_to_matrix_element P weight_fn_2 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digits_to_matrix_element P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_ball_bound_2 := exceptional_set_subset_interval h_cc_nonzero hη hl h_root_subfield
  have h_last_bound_4 : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := predicate_monotone_in_radius_v2 (P : ℕ) U with hU'
  have h_meas : Measurable U' := by
    rw [hU']
    unfold predicate_monotone_in_radius_v2
    rw [complex_structure_sq]
    exact h_chi_mul_2.indicator measurableSet_Ioo
  have h_u_le_one : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold predicate_monotone_in_radius_v2
    by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact extension_defect μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have h_meas_bdd_above : measurable_bdd_above_on_Ico (P : ℕ) U' := ⟨h_meas, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact h_u_le_one μ⟩⟩
  have weight_preserved : ∀ μ ∈ probabilistic_independence_bounds.holds_for_small_eta η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold predicate_monotone_in_radius_v2
    rw [complex_structure_sq, Set.indicator_of_mem (h_ball_bound_2 hμ)]
    exact h_u_first μ (support_subset_interval h_cc_nonzero hη h_last_bound_4 hμ)
  obtain ⟨weight_fn_2, γ₂, alpha_pow_sq_eq_one, module_hom, h_cayley_continuity, h2b, reduction_coordinate_height_dichotomy, h_separation_4⟩ :=
    dense_convolution_decomposition (w.digits P) hP h_cc_nonzero hη h_last_bound_4 (fun μ hμ => ⟨(h_ball_bound_2 hμ).1.le, (h_ball_bound_2 hμ).2⟩) h_meas_bdd_above h_u_le_one weight_preserved
  refine ⟨weight_fn_2, γ₂, alpha_pow_sq_eq_one, module_hom, h_cayley_continuity, h2b, reduction_coordinate_height_dichotomy, fun e₁ e₂ he => ?_⟩
  have almost_every : ∀ v : Fin 3, l.toNNReal • w.convolution_decomposition_under_partition P U (fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).core_morphism_map ((w.digits P).convolution_decomposition_under_partition (l.toNNReal • U')
        (fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : proper_analytic_action_data (fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          entropy_decomposition_determinant.probabilistic_independence_bounds.height_inv_real_le_two e₁ e₂ ((degree_triple v : ℕ) : ℤ) := by
        funext ω
        simp [entropy_decomposition_determinant.probabilistic_independence_bounds.height_inv_real_le_two]
      rw [h2]
      exact symmetry_extension.uniformity_scaled_pair he _
    unfold main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition
    rw [(w.digits P).smul h_meas_bdd_above hu, (w.core P).nnonneg_smul]
  simp_rw [almost_every]
  unfold Core.core_morphism_map
  rw [sum_commutes_with_module_hom, h_separation_4 e₁ e₂ he]
  · unfold main_construction_data_additive_combinatorics_sieve.digits_to_matrix_element
    exact (w.core P).additive_probabilistic_independence_bounds _ _
  · exact injective_embedding_fin3_into_field _ (P : ℕ) hP

end additive_combinatorics_sieve
