module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence
public import Proofs.predicate_height_bounds
public import Proofs.admissible_function_sieve
public import Proofs.weight_decomposition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem monotone_parameter_extension {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → grid_function_type} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ cost_structure h_cost em : ℝ}
    (S : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ cost_structure h_cost em) {D' R' o' ν' e' U' δ' delta_prime h_cost_param em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ delta_prime) (hΛ : h_cost ≤ h_cost_param) (hem : em ≤ em') :
    ∃ S' : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' delta_prime cost_structure h_cost_param em', S'.y = S.y := by
  obtain ⟨ζ, hζ, box_extension_bound⟩ := S.Z_satisfies_relation
  refine ⟨{ y := S.y
            rat := matrix_word_data.predicate_monotone_upper_predicate_height_bounds S.rat hR hD ho
            ball_bounds := S.ball_bounds.trans hν
            Z_satisfies_relation := ⟨ζ, hζ, fun X hX => (box_extension_bound X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := canonical_submodule_pair.mono_in_U_delta hU hδ S.abv
            upper := fun ζ₁ hζ₁ => matrix_word_data.le_monotone_in_delta (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := matrix_word_data.monotone_predicate_height_bounds_3 S.mod hΛ hem }, rfl⟩

theorem nonempty_solution_with_larger_params {sc : sieve_parameter_context} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := canonical_submodule_pair.approximation_data_admissible_function_sieve.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact canonical_submodule_pair.mono_in_U_delta hU hδ S.abv }⟩

theorem solution_constraint_reduction {c c' : ℕ} {Θ tiling_type : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M M' : ℕ} (S : threshold_conditions c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ tiling_type) (coeff_zero_eq : tiling_type ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ tiling_type) : threshold_conditions c' tiling_type sc h η M' := by
  exact ⟨S.ge.trans hΘ, coeff_zero_eq, hM, S.eta.trans hΘ, S.param_b_n_k_product.trans hΘ, S.hT.trans hΘ, S.coeff_at_shifted_index, S.eta_le_s_neg_three,
    S.h_threshold_8⟩

theorem card_formula_main_existence_framework_2 (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (constrained_pair_type m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : constrained_pair_type m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem sum_weight_bound_main_existence_framework_2 {σ : Type} [Fintype σ] (a : σ → grid_function_type) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (eta_le_one : η ≤ 1 / 10000) (m : ℕ) : ∑ α, grid_function_type.wt (a α) η m 0 (log_threshold_exponent η) ≤ Fintype.card σ * m := by
  have hw : (log_threshold_exponent η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold log_threshold_exponent
    exact (Int.ceil_lt_add_one _).le
  have h2 : (log_threshold_exponent η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have exp_nilpotent_intertiner : Real.exp (log_threshold_exponent η * η) ≤ 2 := by
    calc Real.exp (log_threshold_exponent η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ log_threshold_exponent η := by
    unfold log_threshold_exponent
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ α, grid_function_type.wt (a α) η m 0 (log_threshold_exponent η) ≤ m := fun α => by
    have h := weight_exp_upper_bound (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, grid_function_type.wt (a α) η m 0 (log_threshold_exponent η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => house_one_le_one_house_function_and_theta_polynomials α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem Y_at_least_one_additive_combinatorics_sieve {ce c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h) : 1 ≤ sc.Y := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hs.t_pow_le_h
  have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_extra_bound_2 : sc.lo ≤ sc.Y := le_trans (sc.scaled_component_has P hP).1 (sc.scaled_component_has P hP).2
  exact ((one_le_pow₀ h_mem_t).trans hs.lower_endpoint_bound).trans h_extra_bound_2

theorem sc_component_bounds {ce c : ℕ} {B x Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ} (hs : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h)
    (hS : threshold_conditions c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have height_product_bound : sc.T ≤ h := (le_self_pow₀ analytic_approx hc0).trans hs.t_pow_le_h
  have norm_le_one_2 : 1 ≤ h := analytic_approx.trans height_product_bound
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_extra_bound_2 : sc.lo ≤ sc.Y := le_trans (sc.scaled_component_has P hP).1 (sc.scaled_component_has P hP).2
  have h_mem_t : 100 ≤ h * sc.T := by nlinarith [sc.sc_T_lower_bound]
  have house_pow_le_pow_house : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.lower_endpoint_bound]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have h_log_y_eq : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_y_eq).trans hS.param_b_n_k_product
  have h_u_exists : Real.log sc.T ≤ Θ := (Real.log_le_log valuation_subring_integral (by nlinarith)).trans hS.hT
  exact ⟨sc.sc_T_lower_bound, height_product_bound, he, hn, h_u_exists⟩

theorem sc_Y_power_lower_bound {c : ℕ} {Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ} (hS : threshold_conditions c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith [hS.ge]
  have h_defect_lower_bound : 1 ≤ Θ := by linarith [hS.ge]
  have h_third_3 : 0 < Θ ^ c := pow_pos h_cast_nonneg_4 c
  unfold zmod_equidistribution_main.sieve_decay_power
  have house_pow_le_pow_house : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [house_pow_le_pow_house]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h_third_3 hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
