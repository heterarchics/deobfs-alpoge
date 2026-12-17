module
public import Proofs.sieve_weighted_indicator
import Proofs.low_discrepancy_existence
import Proofs.rational_approx_sum
import Proofs.rational_approximation_projection
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem addition_approximation_error_bound (ω : prime_weight_structure) {a b : w.A.M.F} {G o : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 10 ≤ ω.Λ)
    (ha : w.approximation_sequence a G G o) (hb : w.approximation_sequence b G G o) :
    w.approximation_sequence (a ⊞₂ b) (G + G + 1 / G) (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) (2 * o + 1 / G) ∧
      ω.weight_exception_sum_bound (1 / G) fun P => dist (w.A.field_map P (a ⊞₂ b)) (w.A.field_map P a ⊞₂ w.A.field_map P b) ≤ 4 * o + 2 / G := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, boolean_component_weight, hvb⟩ := hb
  have h_min_spec : 0 < G := by linarith
  have hδ1 : 1 / G ≤ 1 := by rw [div_le_one h_min_spec]; linarith
  obtain ⟨z, hz, h_extra_34, obtain_decomp⟩ :=
    rational_approximation_sum_existence w.f_prime_additive ω hG le_rfl hδ1 le_rfl le_rfl le_rfl le_rfl hΛ hu boolean_component_weight
  have height_product_bound_height_invariance_and_dependence : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (op_lipschitz u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / G := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, prime_weight_structure.weight_exception_sum_bound.mono ω obtain_decomp le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.field_map P (a ⊞₂ b)) (w.A.field_map P z) ≤ 2 * o + 1 / G := by
    rw [dist_comm]; exact (w.dist_nonexpanding_under P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.field_map P u ⊞₂ w.A.field_map P v) (w.A.field_map P a ⊞₂ w.A.field_map P b) ≤ o + o :=
    (op_lipschitz _ _ _ _).trans (add_le_add ((w.dist_nonexpanding_under P u a).trans hua) ((w.dist_nonexpanding_under P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.field_map P (a ⊞₂ b)) (w.A.field_map P z) (w.A.field_map P u ⊞₂ w.A.field_map P v)
    (w.A.field_map P a ⊞₂ w.A.field_map P b)
  have e2 : 2 / G = 2 * (1 / G) := by ring
  linarith [hP.1]

theorem error_sum_less_than_one {G Λ ε : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 20 ≤ Λ) (hε : ε ≤ 1 / 10) :
    1 / 4 + ε + ε + ε + 1 / G + 1 / G +
        ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
            2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) < 1 := by
  have h_min_spec : 0 < G := by linarith
  have nonvanishing_log_representation : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith)
  have h_log_nonneg_59 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
  have field_descent_to_valuation : (10 : ℝ) ^ 6 ≤ G ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  have hB : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) ≤ 10 ^ 5 * G ^ 2 := by
    have : 10 ^ 4 * (G + G + 1) * Real.log G ≤ 10 ^ 4 * (G + G + 1) * G :=
      mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
    nlinarith
  have hnum : (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) ≤ 5000 * G ^ 5 := by
    have e1 : 2000 * G ^ 2 * (2 * G ^ 2 / (1 / G)) = 4000 * G ^ 5 := by field_simp; ring
    have e2 : 2 * (10 ^ 5 * G ^ 2) ≤ 1000 * G ^ 5 := by
      have : G ^ 5 = G ^ 2 * G ^ 3 := by ring
      rw [this]; nlinarith [pow_pos h_min_spec 2]
    rw [e1]; linarith
  have h_pow_le_pow_5 : (10 : ℝ) ^ 22 ≤ G ^ 11 := by
    have : (100 : ℝ) ^ 11 ≤ G ^ 11 := pow_le_pow_left₀ (by norm_num) hG 11
    norm_num at this ⊢; linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 4) * Λ := by positivity
  have fraction_surj : ((G + G + 10 ^ 4 * (G + G + 1) * Real.log G) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log G) +
      2000 * G ^ 2 * (2 * G ^ 2 / (1 / G))) / (1 / (8 * G ^ 4) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have : 5000 * G ^ 5 ≤ 1 / 100 * (1 / (8 * G ^ 4) * Λ) := by
      rw [show 1 / 100 * (1 / (8 * G ^ 4) * Λ) = Λ / (800 * G ^ 4) by field_simp <;> norm_num]
      rw [le_div_iff₀ (by positivity)]
      have : 5000 * G ^ 5 * (800 * G ^ 4) = 4000000 * G ^ 9 := by ring
      rw [this]
      have h_pow_le_pow_48 : G ^ 20 = G ^ 9 * G ^ 11 := by ring
      have : 4000000 * G ^ 9 ≤ G ^ 9 * G ^ 11 := by nlinarith [pow_pos h_min_spec 9]
      linarith
    linarith
  have coeff_zero_ne : 1 / G ≤ 1 / 100 := by
    rw [div_le_div_iff₀ h_min_spec (by norm_num)]; linarith
  linarith

theorem decay_rate_bound {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (h_ideal_gen_prop : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have height_of_finite_family_nonneg : 0 < t := Real.rpow_pos_of_pos valuation_subring_integral _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ valuation_subring_integral h_ideal_gen_prop
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 height_of_finite_family_nonneg.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem sieve_leq_distance_bound (hT : zmod_equidistribution_main.sieve_condition sc) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ)
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ sc.G sc.G o) (hyR : matrix_word_data.shift_invariance_bounds y sc.G sc.G o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε)
    (hD : sc.ω.weight_exception_sum_bound (1 / 4) fun P => approx_pair_shift_probabilistic_independence_bounds_2 δ (core_prime_bound P) (yp P)) :
    Le zmod_shift_add ξ y (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 1) := by
  have hG : 100 ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  have h_min_spec : 0 < sc.G := by linarith
  have h_iterate_sum_bound : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have h_g_pow_le_omega : sc.G ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_min_spec.le ?_ 20) sc.scale_bound
    rw [le_div_iff₀ sc.chain_edge_lengths_positive]; nlinarith [mul_le_mul_of_nonneg_left he1 h_min_spec.le]
  have h_complex_ineq : sc.G ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_g_pow_le_omega
  have hτ1 : τ' ≤ 1 := by
    refine h_tendsto_5.trans (le_trans sc.tau_le_bound_2 (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le (by linarith [sc.sc_T_lower_bound])) ?_))
    rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound]
  refine ⟨fun d => ?_, fun A X h_mul_le_16 => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => zmod_shift_add a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zmod_shift_add p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl }
    have h_proper_action : uniform_random_variable (shifted_pair (fun o => zmod_shift_add (A o) (X o)) X) := independent_family_measure.indep_equiv_map h_mul_le_16 sh
    have hA : uniform_random_variable A := independent_family_measure.indep_fst h_mul_le_16
    have hX : uniform_random_variable X := independent_family_measure.pair_independent_snd h_mul_le_16
    have hAs : uniform_random_variable fun o => zmod_shift_add (A o) (X o) := independent_family_measure.indep_fst h_proper_action
    obtain ⟨hx, h_deriv_on_ratfunc⟩ := addition_approximation_error_bound sc.ω hG h_complex_ineq (h_xi_in_r A hA) (hyR X hX)
    obtain ⟨hx', approx_closure_witness⟩ := addition_approximation_error_bound sc.ω hG h_complex_ineq (h_xi_in_r _ hAs) (hyR X hX)
    have h1 := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hD (hξ A hA)
    have h2 := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h1 (hξ _ hAs)
    have h3 := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h2 (hy X hX)
    have h4 := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h3 h_deriv_on_ratfunc
    have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h4 approx_closure_witness
    have h_main_bound_3 : sc.ω.weight_exception_sum_bound (1 / 4 + ε + ε + ε + 1 / sc.G + 1 / sc.G) fun P =>
        dist (w.A.field_map P (ξ.Y A ⊞₂ y.Y X)) (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G := by
      refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨h_measure_bound_4, hsA⟩, nested_witness⟩, poly_sum_expr⟩, hr0⟩, hr1⟩ := h
      have h_diag : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.scaled_component_has P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', h_idempotent, subalgebra_le_e, h_eval_ne_prob, h_intro_39⟩ := low_discrepancy_existence.existence_of_low_discrepancy_triple h_mul_le_16 hτ1 hm hQ
      have trunc_error_bound : uniform_random_variable E := independent_family_measure.indep_fst h_idempotent
      have proper_analytic_data_20 : uniform_random_variable E' := independent_family_measure.pair_independent_snd h_idempotent
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have h_snd_surjective : uniform_random_variable (shifted_pair (fun o => E o + E' o) E') := independent_family_measure.indep_equiv_map h_idempotent pl
      have cover_by_balls : uniform_random_variable fun o => E o + E' o := independent_family_measure.indep_fst h_snd_surjective
      have d1 := hsA E trunc_error_bound subalgebra_le_e
      have d2 := poly_sum_expr E' proper_analytic_data_20 h_eval_ne_prob
      have d3 := nested_witness (fun o => E o + E' o) cover_by_balls h_intro_39
      have linear_combination_bounded_by_exponential := h_measure_bound_4 E E' h_idempotent
      have derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : dist (w.A.field_map P (ξ.Y A) ⊞₂ w.A.field_map P (y.Y X))
          ((w.core P).core_morphism_map (core_prime_bound P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).additive_probabilistic_independence_bounds]; exact (op_lipschitz _ _ _ _).trans (add_le_add d1 d2)
      have fourier_transform_sum_b_identity : dist (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o))) ⊞₂ w.A.field_map P (y.Y X))
          ((w.core P).core_morphism_map (core_prime_bound P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).additive_probabilistic_independence_bounds]; exact (op_lipschitz _ _ _ _).trans (add_le_add d3 d2)
      have derivation_lift_to_poly : dist ((w.core P).core_morphism_map (core_prime_bound P E ⊞₂ yp P E'))
          ((w.core P).core_morphism_map (core_prime_bound P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).core_map_is_isometry.dist_eq, dist_comm]; exact linear_combination_bounded_by_exponential
      have t1 := dist_triangle4 (w.A.field_map P (ξ.Y A ⊞₂ y.Y X)) (w.A.field_map P (ξ.Y A) ⊞₂ w.A.field_map P (y.Y X))
        ((w.core P).core_morphism_map (core_prime_bound P E ⊞₂ yp P E')) ((w.core P).core_morphism_map (core_prime_bound P (fun o => E o + E' o) ⊞₂ yp P E'))
      have h_dist_le_fourier := (dist_comm _ _).le.trans fourier_transform_sum_b_identity
      have h_rprime_le_card := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).core_morphism_map (core_prime_bound P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o))) ⊞₂ w.A.field_map P (y.Y X))
        (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X))
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := dist_triangle (w.A.field_map P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).core_morphism_map (core_prime_bound P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.field_map P (ξ.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G = 2 * (1 / sc.G) := by ring
      have bounded_rational_projection_from_linear_map : 4 / sc.G = 4 * (1 / sc.G) := by ring
      linarith
    have hS : sc.G + sc.G + 1 / sc.G + 2 * (1 / sc.G) ≤ sc.G ^ 2 := by
      have : 1 / sc.G ≤ 1 := by rw [div_le_one h_min_spec]; linarith
      nlinarith
    have key := w.dist_bound_via_covering (δ := 1 / sc.G) (S := sc.G ^ 2) (K := 1 / (8 * sc.G ^ 4)) hx hx'
      (by positivity) hS hS (by positivity) sc.ω h_main_bound_3 (error_sum_less_than_one hG h_g_pow_le_omega hε)
    have hsq : Real.sqrt (8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 2 * (1 / (8 * sc.G ^ 4)) = (1 / sc.G) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have h_sum_bound_3 := decay_rate_bound h_iterate_sum_bound sc.t_upper_bound ho
    have : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have bounded_rational_projection_from_linear_map : 4 / sc.G = 4 * (1 / sc.G) := by ring
    have h_complexity_bound_8 : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end spectral_character_approximation.normalization_structure
