import Mathlib
import Proofs.abc_approximation_weighted
import Proofs.coverable_bound_monotonicity
import Proofs.poly_eval_norm_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_polynomial_construction

open Polynomial Metric abc_analytic_foundation.A.abc_counting_estimates

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def coefficient_sum_norm (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖iterated_weighted_evaluation K g (w a α) l i‖

def bidegree_submodule (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  poly_from_coeffs_abc_polynomial_construction (fun i => iterated_weighted_evaluation K g (w a α) l i)

def root_finset (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (bidegree_submodule K g w x.1 x.2.1 x.2.2).roots.toFinset)

def degree_embedding (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def good_set_abc_polynomial_construction (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖e_anticommutation u‖ ≤ 1 ∧
    (∀ a, good_basis_data (coefficient_sum_norm K g w a) (degree_embedding K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ root_finset K g w, 1 ≤ ‖u - z‖}

theorem house_mul_power_bound {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((degree_embedding K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((degree_embedding K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖e_anticommutation u‖ ^ (l : ℕ) ≤ b k * ‖e_anticommutation u‖ ^ (k : ℕ) := by
  intro l hl
  rw [q_param_norm_formula, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [degree_embedding] using h l hl

theorem expansion_abc_polynomial_construction {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    approximation_via_transformed_coefficients K g v u = ∑ l : Fin (K + 1), e_anticommutation u ^ (l : ℕ) * ∑ i, iterated_weighted_evaluation K g v l i * u ^ (i : ℕ) := by
  unfold approximation_via_transformed_coefficients weighted_sum_expansion_abc_approximation_bounds
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_mul_power_law]
  ring

theorem schmidt_rank_bound_under_approximation (ideal_to_etale : etale_subring_valuation) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L rank_preserving_extension Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (h_cc_nonzero : 0 ≤ η) (analytic_coord_subalg : 4 ≤ L) (twisted_period_cond : 0 ≤ rank_preserving_extension) (hY : 1 ≤ Y)
    (left_kernel_of_one_minus_eps : ∀ a, Fintype.card (J a) ≤ m)
    (h_product_le_eta_l : (rank_preserving_extension + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖e_anticommutation u‖ ≤ 1 / 4 → ‖weighted_polynomial_sum_abc_approximation_bounds g (w a α) u - approximation_via_transformed_coefficients K g (w a α) u‖ ≤
      rank_preserving_extension * ‖iterated_weighted_evaluation K g (w a α)‖ * ‖e_anticommutation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (kernel_nonzero : ∀ a, ∃ α, iterated_weighted_evaluation K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ upper_half_plane_abc_analytic_foundation, c a u α = weighted_polynomial_sum_abc_approximation_bounds g (w a α) u) :
    auxiliary_structure_for_height_bound c r η (good_set_abc_polynomial_construction K g w L Y) ((root_finset K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have h_sigma_exists_2 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have zero_in_roots : (0 : ℂ) ∈ root_finset K g w := by unfold root_finset; exact Finset.mem_insert_self _ _
  have h_roots_subset : ∀ a α l, ∀ z ∈ (bidegree_submodule K g w a α l).roots, z ∈ root_finset K g w := by
    intro a α l z hz
    unfold root_finset
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have exists_orthogonal_nilpotent_element : ∀ u : ℂ, ∃ z ∈ root_finset K g w, ∀ z' ∈ root_finset K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (root_finset K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, zero_in_roots⟩
  choose int_matrix_to_rat_integer_matrix_properties obtain_decomp orth_nilpotent_prop using exists_orthogonal_nilpotent_element
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : good_basis_data (coefficient_sum_norm K g w a) (degree_embedding K) L (-2 * Real.pi * u.im) then h.choose else 0
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨floor_finite_range_result, h_sum_eq_11, h_floor_range_2⟩ := floor_finite_range (Real.log 2) 0 (Real.log (Y + 1)) h_log_two_nonneg
  have corollary_Q : ∀ a l, 0 ≤ coefficient_sum_norm K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_witness_21 : ∀ u ∈ good_set_abc_polynomial_construction K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have h_diff_on_ball_6 : ∀ u ∈ good_set_abc_polynomial_construction K g w L Y, 1 ≤ ‖u - int_matrix_to_rat_integer_matrix_properties u‖ ∧ ‖u - int_matrix_to_rat_integer_matrix_properties u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (obtain_decomp u), (orth_nilpotent_prop u 0 zero_in_roots).trans (by simpa using h_witness_21 u hu)⟩
  have hq : ∀ u ∈ good_set_abc_polynomial_construction K g w L Y, 0 < ‖e_anticommutation u‖ ∧ ‖e_anticommutation u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖e_anticommutation u‖ := by rw [q_param_norm_formula]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ good_set_abc_polynomial_construction K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * coefficient_sum_norm K g w a l * ‖e_anticommutation u‖ ^ (l : ℕ) ≤ coefficient_sum_norm K g w a (kf u a) * ‖e_anticommutation u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact house_mul_power_bound _ L u _ h.choose_spec
  have h_exponent_pos : ∀ u ∈ good_set_abc_polynomial_construction K g w L Y, ∀ a, 0 < coefficient_sum_norm K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := kernel_nonzero a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < coefficient_sum_norm K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖iterated_weighted_evaluation K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖iterated_weighted_evaluation K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * coefficient_sum_norm K g w a l * ‖e_anticommutation u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < coefficient_sum_norm K g w a (kf u a) * ‖e_anticommutation u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ root_finset K g w, 1 ≤ ‖u0 - z‖) →
      coefficient_sum_norm K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (bidegree_submodule K g w a α k).eval u0)‖)) := by
    intro a k u0 h_integrable_10
    have log_height_bound_2 : ∀ α i, ‖iterated_weighted_evaluation K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (bidegree_submodule K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (bidegree_submodule K g w a α k).coeff i = iterated_weighted_evaluation K g (w a α) k i := poly_from_coeffs_coeff_abc_polynomial_construction _ i
      rw [← hc']
      refine (coeff_bound_via_eval_abc_polynomial_construction _ u0 (fun z hz => h_integrable_10 z (h_roots_subset a α k z hz)) _).trans ?_
      have hd : (bidegree_submodule K g w a α k).natDegree ≤ δ := poly_from_coeffs_nat_degree_le _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (bidegree_submodule K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (bidegree_submodule K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have phi_preserves_sum_condition : ‖(bidegree_submodule K g w a α k).eval u0‖ ≤ ‖(fun α => (bidegree_submodule K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (bidegree_submodule K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (bidegree_submodule K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (bidegree_submodule K g w a α k).natDegree * ‖(bidegree_submodule K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(bidegree_submodule K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold coefficient_sum_norm
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => log_height_bound_2 α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine fiber_product_bound_abc_counting_estimates c r η _ (fun u => (int_matrix_to_rat_integer_matrix_properties u, ⌊Real.log ‖u - int_matrix_to_rat_integer_matrix_properties u‖ / Real.log 2⌋, kf u))
    (root_finset K g w ×ˢ floor_finite_range_result ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := h_diff_on_ball_6 u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨obtain_decomp u, h_floor_range_2 _ (Real.log_nonneg moller_column_decomposition) (Real.log_le_log (by linarith) modular_difference_expression_derivative)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at h_sum_eq_11
    push_cast
    have : (0 : ℝ) ≤ (root_finset K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((root_finset K g w).card : ℝ) * ((floor_finite_range_result.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (root_finset K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, a1_2⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have last_component_3 : ∀ u ∈ {u | u ∈ good_set_abc_polynomial_construction K g w L Y ∧
        (int_matrix_to_rat_integer_matrix_properties u, ⌊Real.log ‖u - int_matrix_to_rat_integer_matrix_properties u‖ / Real.log 2⌋, kf u) = (ζ, n, a1_2)},
        u ∈ good_set_abc_polynomial_construction K g w L Y ∧ int_matrix_to_rat_integer_matrix_properties u = ζ ∧ kf u = a1_2 ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have moller_column_decomposition := (h_diff_on_ball_6 u hu).1
      have factorial_smul_divided_power : 0 < ‖u - int_matrix_to_rat_integer_matrix_properties u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - int_matrix_to_rat_integer_matrix_properties u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - int_matrix_to_rat_integer_matrix_properties u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ h_log_two_nonneg] at hfl
      rw [div_lt_iff₀ h_log_two_nonneg] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log factorial_smul_divided_power]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log factorial_smul_divided_power]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have h_integrable_10 : ∀ u ∈ {u | u ∈ good_set_abc_polynomial_construction K g w L Y ∧
        (int_matrix_to_rat_integer_matrix_properties u, ⌊Real.log ‖u - int_matrix_to_rat_integer_matrix_properties u‖ / Real.log 2⌋, kf u) = (ζ, n, a1_2)},
        ∀ a α, ∀ z ∈ (bidegree_submodule K g w a α (a1_2 a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, norm_le_one_2, -⟩ := last_component_3 u hu
      rw [← hz'] at norm_le_one_2
      exact norm_le_one_2.trans (orth_nilpotent_prop u z (h_roots_subset a α _ z hz))
    apply ideal_to_etale ι J c (fun a z α => (bidegree_submodule K g w a α (a1_2 a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) h_sigma_exists_2 hr0 h_cc_nonzero
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (last_component_3 u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := last_component_3 u0 hu0
      have ideal_restriction_norm_bound := hFn a (a1_2 a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have uniform_height_bound_for_large_k := h_exponent_pos u0 hH a
        rw [hk] at uniform_height_bound_for_large_k
        have k_nonneg_2 : (fun α => (bidegree_submodule K g w a α (a1_2 a)).eval u0) = 0 := h0
        rw [k_nonneg_2, norm_zero] at ideal_restriction_norm_bound
        simp at ideal_restriction_norm_bound
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (eval_bound_near_root_free_ball (bidegree_submodule K g w a α (a1_2 a)) (poly_from_coeffs_nat_degree_le _) u0 z h
          (fun ρ' h_one_le_rho => h_integrable_10 u0 hu0 a α ρ' h_one_le_rho) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (bidegree_submodule K g w a α (a1_2 a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := last_component_3 u hu
      obtain ⟨h_alg_indep_apply, -, -, -⟩ := last_component_3 u0 hu0
      have ideal_restriction_norm_bound := hFn a (a1_2 a) u0 h_alg_indep_apply.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(e_anticommutation u ^ (a1_2 a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (R_subset hH.1), bidegree_submodule, poly_from_coeffs_eval_abc_polynomial_construction]
      have cone_satisfaction_2 := hkf u hH a
      rw [hk] at cone_satisfaction_2
      have hest := monoid_inequality_bound (iterated_weighted_evaluation K g (w a α)) (coefficient_sum_norm K g w a) (a1_2 a) L rank_preserving_extension (e_anticommutation u) u (weighted_polynomial_sum_abc_approximation_bounds g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖iterated_weighted_evaluation K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) twisted_period_cond (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 cone_satisfaction_2
        (by rw [← expansion_abc_polynomial_construction]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (bidegree_submodule K g w a α (a1_2 a)).eval u0)‖ with hX
      have h_log_height_nonneg_4 : 0 ≤ X := norm_nonneg _
      have h_bound_plus_kappa : ∀ v ∈ good_set_abc_polynomial_construction K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v ratio_le_sum_cross =>
        pow_le_pow_left₀ (by positivity) (by linarith [h_witness_21 v ratio_le_sum_cross]) δ
      have l_pos : 0 < L := by linarith
      rw [div_le_iff₀ l_pos]
      have hb_cast_k := corollary_Q a (a1_2 a)
      have low_bound_apply : coefficient_sum_norm K g w a (a1_2 a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine ideal_restriction_norm_bound.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast left_kernel_of_one_minus_eps a
        have := h_bound_plus_kappa u0 h_alg_indep_apply
        gcongr
      have house_pow_le_pow_house : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [house_pow_le_pow_house] at h_product_le_eta_l
      have hK0 : (0 : ℝ) ≤ rank_preserving_extension + K := by positivity
      calc (1 + ‖u‖) ^ δ * coefficient_sum_norm K g w a (a1_2 a) * (rank_preserving_extension + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (rank_preserving_extension + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (h_bound_plus_kappa u hH) low_bound_apply hb_cast_k (by positivity)) hK0
        _ = ((rank_preserving_extension + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right h_product_le_eta_l h_log_height_nonneg_4
        _ = η * X * L := by ring

end

end

end abc_analytic_foundation.A.abc_polynomial_construction
