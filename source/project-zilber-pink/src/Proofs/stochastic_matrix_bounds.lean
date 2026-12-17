module
public import Proofs.field_sieve_main_hypothesis
public import Proofs.galois_field_sieve
public import Proofs.galois_field_approximation_2
public import Proofs.galois_field_major_prop
public import Proofs.galois_diophantine_approx
public import Proofs.galois_partition_bound
public import Proofs.galois_field_sum_bound
public import Proofs.fiberwise_counting_bounds
public import Proofs.fiberwise_counting_bound
public import Proofs.truncated_sum_valuation
public import Proofs.field_sieve_main_bound
public import Proofs.field_condition_transfer
public import Proofs.covering_contraction_bounds
public import Proofs.projection_module_properties
public import Proofs.additive_combinatorics_sieve_16
public import Proofs.sieve_counting_bounds
public import Proofs.sieve_majorant_bounds
public import Proofs.sieve_majorant_transfer
public import Proofs.tiling_parameter_sequence
public import Proofs.energy_integral_bound
public import Proofs.smoothed_wasserstein_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.CoefficientData additive_combinatorics_sieve.fiberwise_counting_bounds

section cone_approximation_exists
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA commuting_subalgebra_def : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem cone_sum_upper_bound (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g Lp m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g Lp m (2 ^ h) k wd r iA commuting_subalgebra_def) (hE : good_configuration_additive_combinatorics_sieve g Lp m h ℓ wd iA commuting_subalgebra_def)
    (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.defect_log (P : ℕ) (2 * m)
        (weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r (sign_eq_eval x).1) (lower_test_function g Lp m ℓ wd)
          (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt) (sign_eq_eval x).1 (sign_eq_eval x).2)
        ((make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum (iA (sign_eq_eval x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.defect_log (P : ℕ) (2 * m)
        (weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r (sign_eq_eval x).1) (lower_test_function g Lp m ℓ wd)
          (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt) (sign_eq_eval x).1 (sign_eq_eval x).2)
        ((make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum (iA (sign_eq_eval x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r (sign_eq_eval x).1) (lower_test_function g Lp m ℓ wd)
            (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt) (sign_eq_eval x).1 (sign_eq_eval x).2 d μ : ℝ) -
            ((make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum (iA (sign_eq_eval x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (sign_eq_eval x).1
    set a := (sign_eq_eval x).2
    set t := make_tile hT α a α.isLt
    have hst := satisfies_additive_combinatorics_sieve_3 (ℓ := ℓ) hT α a
    refine cone_integral_bound_additive_combinatorics_sieve (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.beta_pos_x hst.1 ?_ ?_ ?_
    · intro d
      unfold flat_sequence.truncated_indicator_sum
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := bounded_by_one_additive_combinatorics_sieve_3 m (2 ^ h) k wd (r α) (lower_test_function g Lp m ℓ wd) t α a d μ
        have h1 : ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold flat_sequence.truncated_indicator_sum
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.min_remainder i then (g.scaled_indicator i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.scaled_indicator i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ kernel_nonzero
      rcases kernel_nonzero with kernel_nonzero | kernel_nonzero
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          kernel_nonzero (vanishes_outside_range quadratic_fourier_bound hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold flat_sequence.truncated_indicator_sum at kernel_nonzero
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.scaled_indicator i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.h_eta_pos_3.le])
            nlinarith [g.beta_pos_x]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.beta_pos_x.le
            · exact g.h_eta_pos_3.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r (sign_eq_eval x).1) (lower_test_function g Lp m ℓ wd)
            (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt) (sign_eq_eval x).1 (sign_eq_eval x).2 d μ : ℝ) -
            ((make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum (iA (sign_eq_eval x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r y.1) (lower_test_function g Lp m ℓ wd)
            (make_tile hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((make_tile hT y.1 y.2 y.1.isLt).truncated_indicator_sum (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv sign_eq_eval _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := triple_sum_integral_bound quadratic_fourier_bound hT hE

private theorem normalized_vector_bounded (hT : tiling_hypotheses g Lp m (2 ^ h) k wd r iA commuting_subalgebra_def) (α a : Fin (2 ^ h)) :
    decreasing_truncated_sequence_prop (2 * m) (fun i μ => (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) ∧
      ∀ i μ, ((orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨additive_combinatorics_sieve.fiberwise_counting_bounds.construction_from_tiling hT α a, fun i μ => by exact_mod_cast additive_combinatorics_sieve.fiberwise_counting_bounds.to_nnreal_le_one _ _ _⟩

private theorem normalized_vector_bounded_v2 (hm : 1 ≤ m) (α : ℕ) :
    decreasing_truncated_sequence_prop (2 * m) (zero_or_gamma_selector fun ν => (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (zero_or_gamma_selector (fun ν => (orbit_set_def (2 ^ h) α (lower_test_function g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨additive_combinatorics_sieve.fiberwise_counting_bounds.measurable_bound_implies_property (by omega) (additive_combinatorics_sieve.fiberwise_counting_bounds.measurable_to_nnreal g Lp m (2 ^ h) α ℓ wd)
    (fun μ => additive_combinatorics_sieve.fiberwise_counting_bounds.to_nnreal_le_one _ _ _),
    fun i μ => additive_combinatorics_sieve.fiberwise_counting_bounds.le_one_sieve_majorant_parameter_bounds (fun μ => additive_combinatorics_sieve.fiberwise_counting_bounds.to_nnreal_le_one _ _ _) i μ⟩

private theorem stochastic_matrix_from_hT (hT : tiling_hypotheses g Lp m (2 ^ h) k wd r iA commuting_subalgebra_def) (α a : Fin (2 ^ h)) :
    decreasing_truncated_sequence_prop (2 * m) ((make_tile hT α a α.isLt).truncated_indicator_sum Lp) ∧
      ∀ i μ, (((make_tile hT α a α.isLt).truncated_indicator_sum Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨additive_combinatorics_sieve.fiberwise_counting_bounds.from_tiling hT α a, fun i μ => by exact_mod_cast additive_combinatorics_sieve.fiberwise_counting_bounds.t_le_one _ _ _ _⟩

end cone_approximation_exists

theorem main_sieve_result (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : prime_detection_prop L) (hP : galois_field_major_prop L) (hR : main_prop_existence L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (g : Parameters) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : sieve_parameter_context)
      (iA commuting_subalgebra_def : ℕ → ℕ) (r : ℕ → ℝ) (hT : tiling_hypotheses g Lp m (2 ^ h) k wd r iA commuting_subalgebra_def)
      {σ : Type} [Fintype σ] [DecidableEq σ] (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd → good_configuration_additive_combinatorics_sieve g Lp m h ℓ wd iA commuting_subalgebra_def →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ delta_i S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.field_sieve_data sc β q
          ((make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum (iA (sign_eq_eval x).1)),
        w.multi_sieve_quality J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.galois_field_diophantine_approximation L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_galois_inequality L hL
  obtain ⟨κ₃, h_kappa3_lower, H₃⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.existence_of_kappa_lower_bound L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA commuting_subalgebra_def r hT σ _ _ sign_eq_eval q _ quadratic_fourier_bound hE hω hn hlo hY det_diophantine hτ he hq J
  have h_kappa_ge_one : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have h_softplus_cont_diff : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_nu_bound : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with kappa_def
  subst hω
  have h_pair_left := quadratic_fourier_bound.1
  have hS : (100 : ℝ) ≤ S := h_pair_left.main_hypothesis_implies_ultrafilter_growth.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_pair_left.m_ge
  have h_one_le_l : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_pair_left.ell_lower_bound_2]
  have h_nonneg_val_2 : 0 < wd := lt_of_lt_of_le (by positivity) (additive_combinatorics_sieve.fiberwise_counting_bounds.S_power_ten_le_wd h_pair_left)
  have h_poly_coeff_nonneg : (0 : ℝ) < 2 ^ h := by positivity
  have h_defect_zero := additive_combinatorics_sieve.Field.field_galois_approximation.fiberwise_counting_bounds.fiberwise_to_sigma_bound (w := w) quadratic_fourier_bound hT sign_eq_eval hq (fun α => additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (quadratic_fourier_bound.mono hκ₁ h_kappa_ge_one)
      ⟨by linarith [(hT.mem_ultraproduct_valuation_ring_iff α α.isLt).1], (hT.mem_ultraproduct_valuation_ring_iff α α.isLt).2⟩ (additive_combinatorics_sieve.fiberwise_counting_bounds.counting_hypothesis_monotone h_pair_left h_kappa_ge_one hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_one_le_l h_kappa_ge_one) (by positivity)) le_rfl)
  have diag_conjugator_low_eigenvalue := additive_combinatorics_sieve.Field.field_galois_approximation.fiberwise_counting_bounds.sigma_indexed_bound (w := w) quadratic_fourier_bound hT sign_eq_eval hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt) (quadratic_fourier_bound.mono hκ₂ h_softplus_cont_diff)
    (by rw [construction_n_equals_target hT]; exact bounded_by_2m hT _ (sign_eq_eval x).2.isLt) (additive_combinatorics_sieve.fiberwise_counting_bounds.counting_hypothesis_monotone h_pair_left h_softplus_cont_diff hq))
  have hlo := additive_combinatorics_sieve.Field.field_galois_approximation.fiberwise_counting_bounds.main_counting_bound_fiberwise_counting_bounds (w := w) quadratic_fourier_bound hE sign_eq_eval hq h_kappa3_lower h_nu_bound
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr sign_eq_eval, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_good_regime := quadratic_fourier_bound.counting_and_lower_bound hq quadratic_fourier_bound.product_bound_c_times_three_Q_pow_thirteen σ
  have h_sigma_in_s : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := h_pair_left.infl_bound_via_A
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 h_poly_coeff_nonneg.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [h_pair_left.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [h_pair_left.s_lower_bound_2]
  have h_mul_le_mul_5 : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨h_extra_10, h_lin_form_bound, h_encard_bound⟩ := additive_combinatorics_sieve.fiberwise_counting_bounds.growth_bound_chain_sieve_majorant_parameter_bounds h_pair_left
  obtain ⟨he₁, h_e_def, h_error_ineq, coroot_commutes_with_other_e, hfin⟩ := additive_combinatorics_sieve.fiberwise_counting_bounds.small_error_inequalities_sieve_majorant_parameter_bounds h_pair_left sc.chain_edge_lengths_positive.le he
  have h_bound_chain := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.sum_of_three_instances quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth h_good_regime.1 h_sigma_in_s (fun P hP _ => h_good_regime.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (normalized_vector_bounded hT (sign_eq_eval x).1 (sign_eq_eval x).2).1
      · exact (normalized_vector_bounded_v2 h_mul_le_mul_5 _).1
      · exact (stochastic_matrix_from_hT hT (sign_eq_eval x).1 (sign_eq_eval x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(normalized_vector_bounded hT (sign_eq_eval x).1 (sign_eq_eval x).2).2 i μ, (normalized_vector_bounded_v2 (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) h_mul_le_mul_5
        (2 ^ h - 1 - ((sign_eq_eval x).1 : ℕ))).2 i μ, (stochastic_matrix_from_hT hT (sign_eq_eval x).1 (sign_eq_eval x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact h_e_def)
    (by rw [hcard]; linarith) h_defect_zero hlo diag_conjugator_low_eigenvalue
  rw [hcard] at h_bound_chain
  have h_mono_4 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono' h_bound_chain h_lin_form_bound le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨sign_eq_eval.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at h_mono_4
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) det_diophantine
  have hap := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.main_inequality_bound_field_sieve_construction w (sc := sc) h_mono_4 J
    (fun P _ x => by rw [hn]; exact satisfies_additive_combinatorics_sieve_3 hT (sign_eq_eval x).1 (sign_eq_eval x).2)
    (fun P x i μ => bounded_by_one_additive_combinatorics_sieve_3 _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact cone_sum_upper_bound h_pair_left hT hE sign_eq_eval P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := h_pair_left.h_log_bound_17 P hP
      have module_hom : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this module_hom)
    hτ (by linarith) (le_trans det_diophantine sc.t_upper_bound) h_encard_bound coroot_commutes_with_other_e hN (le_trans (additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.ultrafilter_growth_data.bound_le_S w quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth) hST) X hX
  rw [hcard]
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end additive_combinatorics_sieve.Field.field_galois_approximation
