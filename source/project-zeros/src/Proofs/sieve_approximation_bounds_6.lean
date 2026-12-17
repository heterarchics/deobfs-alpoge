module
public import Proofs.weighted_sum_construction_3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.approximation_relation_substitution
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem relation_substitution_all {τ' e : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp term_mvzjqw : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : approximation_condition_sieve_approximation sc τ' y yp e) (heq : ∀ P E, uniform_random_variable E → yp P E = term_mvzjqw P E) : approximation_condition_sieve_approximation sc τ' y term_mvzjqw e :=
  fun X hX => prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem relation_substitution_on_set {τ' e : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp term_mvzjqw : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : approximation_condition_sieve_approximation sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, term_mvzjqw P = yp P) : approximation_condition_sieve_approximation sc τ' y term_mvzjqw e :=
  fun X hX => prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem relation_monotone_error {τ' e e' : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : approximation_condition_sieve_approximation sc τ' y yp e) (he : e ≤ e') : approximation_condition_sieve_approximation sc τ' y yp e' :=
  fun X hX => prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem power_inequality_T {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg valuation_subring_integral.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add valuation_subring_integral]
        ring_nf

theorem sieve_decay_bound {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold zmod_equidistribution_main.sieve_decay_power
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]
        push_cast
        ring_nf

theorem bounds_five_six (hT : zmod_equidistribution_main.sieve_condition sc) :
    10 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ∧
      1 / sc.T ≤ 10 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have h1 := power_inequality_T (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := power_inequality_T (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  rw [Real.rpow_neg valuation_subring_integral.le, Real.rpow_one] at h5
  have h_rank_bound : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold zmod_equidistribution_main.sieve_decay_power
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem bound_product_approximation_relation_substitution (hT : zmod_equidistribution_main.sieve_condition sc) {Z x : ℝ} {r : ℕ} (h_radial_scaling_diff : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (h_lin_indep_3 : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (h_is_integral_14 : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 1 * x)) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_z_nonneg : 0 ≤ Z := hr0.trans h_lin_indep_3
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ h_z_nonneg h_radial_scaling_diff 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast valuation_subring_integral.le]; norm_num
  have weight_product_bound : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  have bilinear_sum_eq : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  have hfin := power_inequality_T (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul h_lin_indep_3 h_is_integral_14 hx0 h_z_nonneg
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [weight_product_bound]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [bilinear_sum_eq]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = zmod_equidistribution_main.sieve_decay_power sc 6 := rfl

theorem main_bound_T_G {c : ℕ} {g : Parameters} (hW : integral_section_main c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, k_eta_bound_2, h_bound_122, -, -, -, -, -⟩ := hW
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ beta_in_t).trans hG
  have h_archimedean_val : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have exp_le_bound : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_archimedean_val g.h_eta_pos_4.le)).trans k_eta_bound_2
  have h_sc_sq_le_beta : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ analytic_approx hc).trans h_bound_122
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) h_poly_ineq_6
  have h_indep_family_2 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_sc_lower_bound valuation_subring_integral.le
  have h_open_condition : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left exp_le_bound (by linarith)
    have h_coeff_eq_5 := (pow_le_pow_right₀ beta_in_t (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at h_coeff_eq_5
    rw [hϖ]
    linarith
  refine ⟨h_open_condition, h_varpi_le_sc, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_varpi_le_sc (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have field_descent_to_valuation : 1 ≤ sc.G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
  have h_scale_lower : (100 : ℝ) ≤ sc.G := le_trans h_sc_lower_bound sc.t_upper_bound
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right h_scale_lower (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem prime_exceeds_bound_r {c : ℕ} {g : Parameters} (hW : integral_section_main c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, h_bound_122, term_rcuemq, -, hlo, volume_real_thin_eq, -⟩ := hW
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_beta_bound_12 := pow_le_pow_right₀ beta_in_t hc
  rw [pow_one] at h_beta_bound_12
  have pow_le_pow_scaled : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have r_le_lower_bound : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (volume_real_thin_eq P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact r_le_lower_bound
    exact_mod_cast this
  omega

theorem power_bound_for_large_theta {Θ : ℝ} (lam_ge_hundred : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have boolean_component_weight : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add h_cast_nonneg_4, Real.rpow_neg h_cast_nonneg_4.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have theta_pow_le_sc : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) lam_ge_hundred 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [boolean_component_weight]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 theta_pow_le_sc) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end spectral_character_approximation.normalization_structure.approximation_relation_substitution
