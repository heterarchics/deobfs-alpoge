module
public import Proofs.additive_combinatorics_sieve_16
public import Proofs.field_sieve_main_hypothesis
public import Proofs.field_sieve_construction
public import Proofs.galois_field_major_prop
public import Proofs.galois_field_sum_bound
public import Proofs.fin_pair_coordinate_splitting
public import Proofs.density_bounds_reindexing
public import Proofs.field_sieve_main_bound
public import Proofs.covering_contraction_bounds
public import Proofs.projection_module_properties
public import Proofs.bump_function_approximation
public import Proofs.smooth_weight_sieve_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field
open additive_combinatorics_sieve.smooth_weight_sieve

theorem galois_number_field_main_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_field_major_prop L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (g : Parameters) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : sieve_parameter_context)
      (iA commuting_subalgebra_def : ℕ → ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (sign_eq_eval : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd → additive_combinatorics_sieve.good_configuration_additive_combinatorics_sieve g Lp m h ℓ wd iA commuting_subalgebra_def →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ delta_i S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (sign_eq_eval x).2 = (sign_eq_eval x').2 → q x = q x') →
      ∀ J : ∀ x, w.field_sieve_data sc β (q x) (g.interval_indicator_sum (iA (sign_eq_eval x).1) (commuting_subalgebra_def (sign_eq_eval x).1)),
        w.multi_sieve_quality J (S ^ 3)
          (∑ x, g.β * Real.exp (commuting_subalgebra_def (sign_eq_eval x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨infinite_place_coefficient_data, h_second_component_11, h_build_mf_eq⟩ := existence_of_kappa_lower_bound L hP
  refine ⟨max infinite_place_coefficient_data 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA commuting_subalgebra_def σ _ _ sign_eq_eval q _ hR hE hω hn hlo hY hT hτ he h_growth_conditions_2 hq h_fourth_component J
  subst hω
  have hκ : 31 ≤ max infinite_place_coefficient_data 31 := le_max_right _ _
  have small_scaling_factor : infinite_place_coefficient_data ≤ max infinite_place_coefficient_data 31 := le_max_left _ _
  have hR₀ := hR.mono h_second_component_11 small_scaling_factor
  obtain ⟨hS1, hw1, hm1, h_one_le_l, analytic_bound, h_e_prime, bound_30_le, hN, etale_lifting_3, h_det_norm_lower_bound⟩ := consequences_of_relation_hR hR.1 hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := log_scale_bounds hR.1
  have h_poly_coeff_nonneg : 0 < 2 ^ h := by positivity
  have h_chart_def : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, h_poly_coeff_nonneg⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (sign_eq_eval.symm (α, a)) = q (sign_eq_eval.symm (a₀, a)) := fun a α =>
    h_fourth_component _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, two_index_test_function g Lp m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.beta_times_exponential Lp / 2 * Real.exp (((def_additive_combinatorics_sieve_3 g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
      ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have h_pos_zero_two : ∀ a : Fin (2 ^ h), w.compatibility_condition_extension_data_boundedness sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ)).toNNReal)
      β (fun α => q (sign_eq_eval.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : sieving_condition_additive_combinatorics_sieve infinite_place_coefficient_data sc.ω m ℓ S wd 1 (q (sign_eq_eval.symm (a₀, a))) :=
      counting_hypothesis_monotone hS1 hw1 hm1 small_scaling_factor (h_growth_conditions_2 _)
    have := h_build_mf_eq w sc.ω β g Lp m h k Y (q (sign_eq_eval.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact additive_combinatorics_sieve.Field.field_galois_approximation.smooth_weight_sieve.pred_congruence_of_index (funext fun α => (hqa a α).symm) this
  have phi_bound : ∀ μ, 0 ≤ two_index_test_function g Lp m ℓ wd μ := smooth_weight_nonneg g Lp m h_one_le_l wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg phi_bound
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := two_index_test_function g Lp m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => smooth_weight_vanishes_for_nonpositive g Lp m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have h_bound_57 : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.beta_pos_x.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨h_approx_nonneg, h_energy_bound_2⟩ := energy_bound_under_hR hR.1 hκ small_scaling_factor h_bound_57 hU
  have valuation_compat_2 : 0 ≤ (200 * ℓ) ^ infinite_place_coefficient_data := by positivity
  have h_log_inequality_4 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data := by
    intro a
    obtain ⟨hl, h_last_bound_4, -, -⟩ := h_det_norm_lower_bound _ (h_growth_conditions_2 (sign_eq_eval.symm (a₀, a)))
    have h1 : Real.log (q (sign_eq_eval.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (h_last_bound_4.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_coefficient_data) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) valuation_compat_2) (by positivity)
    rw [← h_chart_def]
    nlinarith [h1, h2]
  have decreasing_trunc_seq_prop : ∀ (α : ℕ), decreasing_truncated_sequence_prop 1 (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ)).toNNReal) :=
    fun α => smooth_weight_composition_satisfies_condition g Lp m h ℓ wd α
  have forall_alpha_mu : ∀ (α i : ℕ) (μ : ℝ),
      ((zero_or_gamma_selector (fun μ => (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => smooth_weight_composition_bounded g Lp m h ℓ wd α i μ
  have h_good_regime : w.parameter_size_constraints_complexity_degree_bounds sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (sign_eq_eval.symm (x.1, x.2)) := fun x =>
    ⟨(mul_le_mul_of_nonneg_left (h_det_norm_lower_bound _ (h_growth_conditions_2 _)).1 (Nat.cast_nonneg _)).trans hR.product_bound_c_times_three_Q_pow_thirteen,
      (h_det_norm_lower_bound _ (h_growth_conditions_2 _)).2.2.2⟩
  have h_sq_eq : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data) ≤ G :=
    fun a => (h_log_inequality_4 a).trans (le_trans (le_mul_of_one_le_left h_approx_nonneg (by exact_mod_cast Nat.one_le_two_pow)) h_energy_bound_2)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data) ≤ G := by
    refine le_trans ?_ h_energy_bound_2
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_coefficient_data) := Finset.sum_le_sum fun a _ => h_log_inequality_4 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have H_product_rule := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.height_prod_le (w := w) hR.main_hypothesis_implies_ultrafilter_growth (n := 1) (A := 2 ^ h) analytic_bound
    (s := fun _ _ α => zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ)).toNNReal)
    (q := fun a α => q (sign_eq_eval.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) h_sq_eq hBs (fun _ => bound_30_le) (fun _ _ _ α => decreasing_trunc_seq_prop α)
    (fun _ _ α i μ => forall_alpha_mu α i μ) h_good_regime h_pos_zero_two
  have h_bdd_coeff_3 : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) p.1 (two_index_test_function g Lp m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => decreasing_trunc_seq_prop _, fun p i μ => (forall_alpha_mu _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact analytic_bound
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max infinite_place_coefficient_data 31) := le_self_pow₀ h_one_le_l (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max infinite_place_coefficient_data 31) := le_self_pow₀ hm1 (by omega)
      have inv_in_set : ℓ ≤ S := by linarith [hR.1.power_bound_3, hR.1.s_lower_bound_2, hR.1.ell_lower_bound_2]
      simp only [Nat.cast_one, one_mul]
      exact (hR.1.h_log_bound_17 P hP).trans inv_in_set
  have hσ := additive_combinatorics_sieve.Field.field_galois_approximation.smooth_weight_sieve.pred_reindexing_equiv sign_eq_eval h_bdd_coeff_3 (q := q) H_product_rule
  intro X hX
  have : Nonempty σ := ⟨sign_eq_eval.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr sign_eq_eval, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_cc_nonzero := g.h_eta_pos_3
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.defect_log (P : ℕ) sc.n
      (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) (sign_eq_eval x).1 (two_index_test_function g Lp m ℓ wd μ)).toNNReal)
      (g.interval_indicator_sum (iA (sign_eq_eval x).1) (commuting_subalgebra_def (sign_eq_eval x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.defect_log (P : ℕ) 1
          (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) p.1 (two_index_test_function g Lp m ℓ wd μ)).toNNReal)
          (g.interval_indicator_sum (iA p.1) (commuting_subalgebra_def p.1)) := Fintype.sum_equiv sign_eq_eval _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.defect_log (P : ℕ) 1
          (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ)).toNNReal)
          (g.interval_indicator_sum (iA α) (commuting_subalgebra_def α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ) - g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact cone_integral_inequality_smooth_weight_sieve (P : ℕ) g Lp m h wd (by exact_mod_cast hm1) h_one_le_l α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ) - g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (orbit_set_def (2 ^ h) α (two_index_test_function g Lp m ℓ wd μ) - g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.1.h_log_bound_17 P hP
  have cube_le_g : S ^ 3 ≤ sc.G := hT.trans sc.t_upper_bound
  have h_case : w.supported_by_K_only ≤ sc.T :=
    (main_construction_data_additive_combinatorics_sieve.ultrafilter_growth_data.bound_le_S (w := w) (h := hR.main_hypothesis_implies_ultrafilter_growth)).trans ((le_self_pow₀ hS1 (by norm_num)).trans hT)
  have key := w.main_inequality_bound_field_sieve_construction (sc := sc) (S := S)
    (s := fun _ x => zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) (sign_eq_eval x).1 (two_index_test_function g Lp m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact decreasing_trunc_seq_prop _) (fun P x i μ => forall_alpha_mu _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 cube_le_g ?_ ?_ ?_ h_case X hX
  rotate_left
  · have hj0 : 0 < g.beta_times_exponential Lp := mul_pos g.beta_pos_x (Real.exp_pos _)
    have height_of_finite_family_nonneg : 0 ≤ t := by rw [ht]; positivity
    refine etale_lifting_3 _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have h_last_bound_4 := (h_det_norm_lower_bound _ (h_growth_conditions_2 (sign_eq_eval.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h_e_prime
  · rw [hcard]; exact hN.trans hT
  have l_pos : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (sign_eq_eval.symm (a₀, a))) := fun a =>
    (h_det_norm_lower_bound _ (h_growth_conditions_2 (sign_eq_eval.symm (a₀, a)))).2.1
  have hasFDeriv_re_of_hasDerivAt : ∑ x, g.β * Real.exp (commuting_subalgebra_def (sign_eq_eval x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (sign_eq_eval.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) := by
    rw [← Equiv.sum_comp sign_eq_eval.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (commuting_subalgebra_def α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (commuting_subalgebra_def (sign_eq_eval x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max infinite_place_coefficient_data 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (sign_eq_eval.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinite_place_coefficient_data) =
        Real.log (q (sign_eq_eval.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_coefficient_data) :=
      fun a => by rw [h_chart_def]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (sign_eq_eval.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (sign_eq_eval.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (sign_eq_eval.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (commuting_subalgebra_def α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (h_det_norm_lower_bound _ (h_growth_conditions_2 (sign_eq_eval.symm (a₀, a)))).1
            have h_abs_bound_3 : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (l_pos a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl h_abs_bound_3]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := technical_bound_t hR.1 hκ small_scaling_factor (ht ▸ htop)
    rw [hasFDeriv_re_of_hasDerivAt, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sqrt_bound_main hR.1 hκ he

end additive_combinatorics_sieve.Field.field_galois_approximation
