module
public import Proofs.sieve_counting_bounds
public import Proofs.additive_combinatorics_sieve_3
public import Proofs.monotone_partition_existence
public import Proofs.tiling_parameter_sequence
public import Proofs.energy_integral_bound
public import Proofs.fiberwise_sieve_bound
public import Proofs.index_restriction_sieve
public import Proofs.sieve_density_transfer
public import Proofs.additive_combinatorics_sieve_14
public import Proofs.sieve_weight_positivity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace fiberwise_counting_bounds
open additive_combinatorics_sieve.CoefficientData

section cone_approximation_exists
variable {w : main_construction_data_additive_combinatorics_sieve} {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA commuting_subalgebra_def : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem basic_parameter_bounds_fiberwise_counting_bounds (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
  have hκ := quadratic_fourier_bound.kappa_lower_bound
  have h_one_le_l : (1 : ℝ) ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_one_le_l (by omega)
      _ ≤ m := quadratic_fourier_bound.power_bound_3
  have det_diophantine : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans quadratic_fourier_bound.s_lower_bound_2
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) det_diophantine
  have h_wd_eq : (m : ℝ) ^ 3 ≤ wd :=
    det_diophantine.trans ((le_self_pow₀ hS1 (by norm_num)).trans (S_power_ten_le_wd quadratic_fourier_bound))
  refine ⟨hm, hℓ, det_diophantine, h_wd_eq, ?_⟩
  have hA := quadratic_fourier_bound.infl_bound_via_A
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := quadratic_fourier_bound.s_lower_bound_2

theorem product_upper_bound_G (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, h_wd_eq, -⟩ := basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound
  have h_nonneg_val_2 : 0 ≤ wd := le_trans (by positivity) h_wd_eq
  have nonneg_l : 0 ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact quadratic_fourier_bound.infl_bound_via_A
        · exact quadratic_fourier_bound.power_bound_3
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := quadratic_fourier_bound.h_bound_5

theorem sieve_majorant_conclusion (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, decreasing_truncated_sequence_prop (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S (2 * m) a := by
  obtain ⟨hm, hℓ, det_diophantine, -, analytic_bound⟩ := basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) det_diophantine
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans analytic_bound, fun P hP => ?_⟩
  have nonvanishing_log_representation := quadratic_fourier_bound.h_log_bound_17 P hP
  have h_log_nonneg_29 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact nonvanishing_log_representation.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := det_diophantine

theorem monotone_in_second_arg_sieve_majorant_parameter_bounds (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : orbit_set_def A α x ≤ orbit_set_def A α y := by
  unfold orbit_set_def
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem min_one_sum_eq_zero_implies_all_zero {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem nonneg_sieve_majorant_parameter_bounds (B₁ : ℕ) : 0 ≤ six_log_four_b_plus_one B₁ := by
  unfold six_log_four_b_plus_one
  have : (1 : ℝ) ≤ (four_times_b_plus_one B₁ : ℝ) := by unfold four_times_b_plus_one; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem construction_from_tiling (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (α a : Fin (2 ^ h)) :
    decreasing_truncated_sequence_prop (2 * m) (fun i μ =>
      (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (orbit_set_def (2 ^ h) a) := by
      unfold orbit_set_def; fun_prop
    exact (hc.measurable.comp ((sieve_sum_expression_measurable_in_mu m k wd (r α) i).div_const _)).real_toNNReal
  · have : orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m)) ≤ 1 := by
      unfold orbit_set_def; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply monotone_in_second_arg_sieve_majorant_parameter_bounds
    exact div_le_div_of_nonneg_right (sieve_sum_expression_antitone_in_mu m k wd (r α) μ (Nat.le_succ i))
      (nonneg_sieve_majorant_parameter_bounds _)
  · funext μ
    have hj := congrFun ((satisfies_additive_combinatorics_sieve_3 (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (min_one_sum_eq_zero_implies_all_zero hj).1

theorem fiberwise_to_sigma_bound (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
                                                         (orbit_set_def (2 ^ h) (sign_eq_eval x).2 (sieve_sum_expression m k wd (r (sign_eq_eval x).1) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_wd_eq, analytic_bound⟩ := basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound
  have h_nonneg_val_2 : 0 ≤ wd := le_trans (by positivity) h_wd_eq
  have nonneg_l : 0 ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_def_eq_2 := product_upper_bound_G quadratic_fourier_bound
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_def_eq_2
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_sum_mult_log : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sum_const_eq : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_sum_mult_log]; refine le_trans (le_of_eq ?_) h_def_eq_2; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_extra_37 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m)) ≤ 1 := by
      unfold orbit_set_def; exact min_le_left _ _
    simpa using this
  have obtained_val : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact analytic_bound
  have H_product_rule := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_prod_le (w := w) quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth (n := 2 * m) (A := 2 ^ h) obtained_val
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (orbit_set_def (2 ^ h) a (sieve_sum_expression m k wd (r α) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => construction_from_tiling hT α a) h_extra_37 (counting_and_lower_bound quadratic_fourier_bound hq _).1 H
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (orbit_set_def (2 ^ h) x.1 (sieve_sum_expression m k wd (r x.2) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal) := by
    refine sieve_majorant_conclusion quadratic_fourier_bound ?_ (fun _ _ x => construction_from_tiling hT x.2 x.1) (fun P x => h_extra_37 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have hasFDeriv_re_of_hasDerivAt := sieve_transfer_properties.type_equiv_reindexing (w := w) ((Equiv.prodComm _ _).trans sign_eq_eval.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (orbit_set_def (2 ^ h) (sign_eq_eval x).2 (sieve_sum_expression m k wd (r (sign_eq_eval x).1) μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) H_product_rule
  refine main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono' hasFDeriv_re_of_hasDerivAt ?_ ?_
  · rw [h_sum_mult_log]
  · rw [sum_const_eq]

theorem g_components_pairwise_disjoint (g : Parameters) {i j : ℕ} (hij : i < j) : Disjoint (g.scaled_indicator i) (g.scaled_indicator j) := by
  unfold Parameters.scaled_indicator
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.beta_pos_x
    have := g.h_eta_pos_3
    gcongr
  linarith

theorem t_le_one {L : ℕ} (t : flat_sequence g L) (iA d : ℕ) (μ : ℝ) :
    t.truncated_indicator_sum iA d μ ≤ 1 := by
  unfold flat_sequence.truncated_indicator_sum
  calc ∑ i ∈ Finset.range iA, (if d < t.min_remainder i then (g.scaled_indicator i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.scaled_indicator i
      · obtain ⟨i₀, hi₀, h_mem_22⟩ := hμ
        have kernel_nonzero : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.scaled_indicator j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro log_height_bound_4
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (g_components_pairwise_disjoint g h') log_height_bound_4 h_mem_22
          · exact Set.disjoint_left.mp (g_components_pairwise_disjoint g h') h_mem_22 log_height_bound_4
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ kernel_nonzero]
        simp [Set.indicator_of_mem h_mem_22]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem from_tiling (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (α a : Fin (2 ^ h)) :
    decreasing_truncated_sequence_prop (2 * m) ((make_tile hT α a α.isLt).truncated_indicator_sum L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t_le_one _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold flat_sequence.truncated_indicator_sum
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold Parameters.scaled_indicator; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold flat_sequence.truncated_indicator_sum
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (make_tile hT α a α.isLt).min_remainder i
    · have h2 : d < (make_tile hT α a α.isLt).min_remainder i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((satisfies_additive_combinatorics_sieve_3 (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (min_one_sum_eq_zero_implies_all_zero hj).2.2

theorem sigma_indexed_bound (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_wd_eq, analytic_bound⟩ := basic_parameter_bounds_fiberwise_counting_bounds quadratic_fourier_bound
  have h_nonneg_val_2 : 0 ≤ wd := le_trans (by positivity) h_wd_eq
  have h_one_le_l : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [quadratic_fourier_bound.ell_lower_bound_2])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_def_eq_2 := product_upper_bound_G quadratic_fourier_bound
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr sign_eq_eval, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have sum_const_eq : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_def_eq_2
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ analytic_bound
  have hsg := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.multi_index_bound (w := w) quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (make_tile hT (sign_eq_eval x).1 (sign_eq_eval x).2 (sign_eq_eval x).1.isLt).truncated_indicator_sum L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => from_tiling hT (sign_eq_eval x).1 (sign_eq_eval x).2)
    (fun x _ d μ => by exact_mod_cast t_le_one _ L d μ) (counting_and_lower_bound quadratic_fourier_bound hq σ).1 H
  refine main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [sum_const_eq]

end cone_approximation_exists

end fiberwise_counting_bounds
end additive_combinatorics_sieve
