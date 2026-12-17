module
public import Proofs.galois_index_mod_p_subset
public import Proofs.automorphism_vector_independence
public import Proofs.gauss_sum_measure_construction
public import Proofs.projection_module_properties
public import Proofs.lattice_embedding_injective

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.scaled_count_norm_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)

theorem scaled_count_log_upper_bound (w : main_construction_data_additive_combinatorics_sieve L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.scaled_count Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.scaled_count Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold main_construction_data_additive_combinatorics_sieve.scaled_count
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.scaled_count Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.scaled_count Y N') with h0 | hpos
    · have k_nonneg : (Y : ℝ) * w.scaled_count Y N' = 0 := by exact_mod_cast h0
      rw [k_nonneg, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem scaled_count_lower_bound (w : main_construction_data_additive_combinatorics_sieve L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.scaled_count Y N' := by
  unfold main_construction_data_additive_combinatorics_sieve.scaled_count
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.card_D_pos).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem kernel_element_norm_bound (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    p_adic_norm_formula (w.W.F (path_x.F (Setoid.ker (T.shifted_family β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have existence_of_differentiable_determinant_function : Setoid.ker (T.shifted_family β N' l) = Setoid.ker (T.OpSubgroupStructure β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((ring_of_integers_embedding L).injective.eq_iff).symm
  rw [existence_of_differentiable_determinant_function]
  show p_adic_norm_formula (gamma_condition w.W (T.OpSubgroupStructure β N' l)) ≤ _
  exact (T.v_log_bound w.W β hY hN l).trans (Real.sqrt_le_sqrt (scaled_count_log_upper_bound w hY hN))

theorem moved_element_norm_bound (w : main_construction_data_additive_combinatorics_sieve L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : equiv_relabeling_as_monodromy_matrix) :
    p_adic_norm_formula (w.W.F (((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := norm_bound_sqrt_two_log_YN w.W hY (scaled_count_lower_bound w hY hN)
  have hp : (((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling θ).move g.1).exact_normal_structure :=
    additive_combinatorics_sieve.galois_house_bounds.moved_element_has_bounded_norm Y (w.scaled_count Y N') hθ g
  have hs : ((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling θ).exact_normal_structure :=
    is_entropy_decomposition_determinant_3.scale (top_level_finset_satisfies_property _) (by exact_mod_cast hθ)
  rw [(admissible_structure_entropy_decomposition_determinant.F_d_vanishes _ hp).2, hs.norm_perm_invariant_admissible_path_inner_product_3 g.2, (top_level_finset_satisfies_property _).norm_smul_admissible_path_inner_product_3 (by exact_mod_cast hθ),
    ← (admissible_structure_entropy_decomposition_determinant.F_d_vanishes w.W (top_level_finset_satisfies_property _)).2]
  have h0 : 0 ≤ p_adic_norm_formula (w.W.F (path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N'))) := dist_nonneg
  calc (θ : ℝ) * p_adic_norm_formula (w.W.F (path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')))
      ≤ 1 * p_adic_norm_formula (w.W.F (path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = p_adic_norm_formula (indexed_module_construction w.W (w.bounded_finset_field_sieve_construction Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.scaled_count Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (scaled_count_log_upper_bound w hY hN)

end additive_combinatorics_sieve.Field.field_galois_approximation.scaled_count_norm_bounds
