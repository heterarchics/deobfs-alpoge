module
public import Proofs.bounded_coefficient_cond
public import Proofs.p_adic_cone_construction
import Proofs.entropy_distance_bounds
import Proofs.cone_distance_bound
import Proofs.perm_homomorphism_commutes
import Proofs.cone_decomposition_slices
import Proofs.probabilistic_independence_bounds_6
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex
import Proofs.event_probability_bounds
import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem main_construction_data_additive_combinatorics_sieve.evaluation_decomposition_via_core (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n a E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P h7) n a fun o α => E α o) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family
  rw [core_linear_map]
  simp only [main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]

theorem sum_elim_implies_component_uniformity_and_independence {m : ℕ} [NeZero m] {E : σ → saturation_set → ZMod m} {E' : σ' → saturation_set → ZMod m}
    (h : proper_analytic_action_data fun o α => Sum.elim E E' α o) :
    proper_analytic_action_data (fun o α => E α o) ∧ proper_analytic_action_data (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.equiv_preserves_valid_config h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}

theorem cone_evaluation_invariance_under_independent_component {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α))
    (hA' : ∀ α, decreasing_truncated_sequence_prop n (A' α)) {E : σ → saturation_set → ZMod (p ^ n)} {E' : σ' → saturation_set → ZMod (p ^ n)}
    (hU : proper_analytic_action_data fun o α => Sum.elim E E' α o) {Γ : Type} {V : saturation_set → Γ}
    (hi : Indep (fun o α => E' α o) (pair_height_add V fun o α => E α o)) :
    preserves_truncation V (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      preserves_truncation V (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A fun o α => E α o) := by
  obtain ⟨hE, h_k_exists_3, -⟩ := sum_elim_implies_component_uniformity_and_independence hU
  have exp_cancel : ∀ α, decreasing_truncated_sequence_prop n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.sum_type_decomposition automorphic_data_structure_automorphic_equivariance_bounds exp_cancel hU, normed_smul_metric_space.op_commutativity]
  exact projection_ignores_independent_summand hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.transform_preserves_validity automorphic_data_structure_automorphic_equivariance_bounds hA').valid_implies_well_formed _ h_k_exists_3)
    (Cone.transform_output_property automorphic_data_structure_automorphic_equivariance_bounds hA' h_k_exists_3) ((Cone.transform_output_property automorphic_data_structure_automorphic_equivariance_bounds hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem cone_evaluation_distance_bound {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → saturation_set → ZMod (p ^ n)} {V : σ → saturation_set → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (h_tau0_nonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : valid_modular_assignment τ' E V) :
    dist (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A fun o α => E α o) (preserves_truncation (fun o α => V α o) (Cone.cone_module_from_family automorphic_data_structure_automorphic_equivariance_bounds n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * τ') (n * Real.log p) :=
  cone_localization_bound automorphic_data_structure_automorphic_equivariance_bounds hA h_kernel_cond hE.1 (Loc.iInf_mem_x hV) (f := fun α z => (z α : ZMod (p ^ n))) h_tau0_nonneg hτ₁ fun α => hE.2 α

end Core

theorem algebraic_inequality_with_large_S {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have v_le_bound_expr : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have eval_sum_result : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) v_le_bound_expr
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have height_of_finite_family_nonneg : 0 < S⁻¹ := inv_pos.2 hS0
  have main_hypothesis_bundle_instance : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)) main_hypothesis_bundle_instance
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)) main_hypothesis_bundle_instance
    have bilinear_vanishing_main_implication : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have eventually_property_c_at_top : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [bilinear_vanishing_main_implication, eventually_property_c_at_top]
    linarith
  linarith

theorem polynomial_log_inequality {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (nonvanishing_log_representation : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_last_bound_4 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have linear_le_tower : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem parameter_constraints_from {ω : prime_weight_structure} {S G : ℝ} (h : ultrafilter_growth_data ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, h_s_upper_bound, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have scaled_lambda_le_2 : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) h_s_upper_bound
  have h_s_le_g : S ≤ G := by simpa using scaled_lambda_le_2 1 (by norm_num)
  have wronskian_valuation_bounds : 1 ≤ G := by linarith
  have h_iso : G ≤ G ^ 2 := by nlinarith
  have h_iter_le : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have h_pow_ineq_6 : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, wronskian_valuation_bounds, by nlinarith, ?_, le_trans (scaled_lambda_le_2 3 (by norm_num)) h_iso, by nlinarith,
    le_trans h_iter_le (le_trans (scaled_lambda_le_2 21 (by norm_num)) h_iso), ?_⟩
  · have h_sub_ne_zero : 2 * S ^ 9 ≤ G ^ 2 := le_trans h_pow_ineq_6 (le_trans (scaled_lambda_le_2 10 (by norm_num)) h_iso)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp h_sub_ne_zero
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem decay_bound_for_large_S {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have v_le_bound_expr : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) v_le_bound_expr
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have reduction_coordinate_height_dichotomy : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have height_of_finite_family_nonneg : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one height_of_finite_family_nonneg.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem weighted_sum_inequality_with_indicator (ω : prime_weight_structure) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.weight_exception_sum_bound ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold prime_weight_structure.weight_exception_sum_bound at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have ht_result : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.gaussian_sum_one_dim_bound, mul_one]
  linarith

theorem pair_uniformity_implies_first_component {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → saturation_set → Γ α}
    {Q : (α : σ) → saturation_set → Δ α} (h : proper_analytic_action_data fun o α => (E α o, Q α o)) : proper_analytic_action_data fun o α => E α o :=
  independent_family_measure.joint_valid_implies_component_valid (E := fun o α => E α o) (E' := fun o α => Q α o)
    (independent_family_measure.equiv_preserves_valid_config h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem sum_elim_of_independent_uniform_families {m : ℕ} [NeZero m] {E : σ → saturation_set → ZMod m} {E' : σ' → saturation_set → ZMod m}
    (h : proper_analytic_action_data fun o α => E α o) (h' : proper_analytic_action_data fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : proper_analytic_action_data fun o α => Sum.elim E E' α o := by
  have := independent_family_measure.equiv_preserves_valid_config (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem measure_bound_transfer_via_modular_lift {m q : ℕ} [NeZero m] {X : saturation_set → ZMod q} {E : saturation_set → ZMod m} {Q : saturation_set → ℕ} {t : ℝ}
    (h : probability_x (fun o => inv_apply_2 X o ≠ inv_apply_2 E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : probability_x (fun o => E o ≠ real_span_lie m (inv_apply_2 X) o) ≤ t := by
  refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 (B := fun o => inv_apply_2 X o ≠ inv_apply_2 E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((inv_apply_2 X o : ℤ) : ZMod m)
  rw [heq]
  simp [inv_apply_2, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem ratio_bound_by_density_function {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ delta_i S := by
  unfold delta_i
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have zero_character_bounded_denominator : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ zero_character_bounded_denominator, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end additive_combinatorics_sieve
