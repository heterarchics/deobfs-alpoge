module

public import Proofs.approximation_error_energy_bound
public import Proofs.zmod_surjection_bounds
public import Proofs.convex_sum_pairing_bounds
public import Proofs.entropy_log_bounds
public import Proofs.repr_coefficient_house_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem evaluation_mod_p_power (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) :
    E.lift_to_power r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [main_structure_spectral_character_approximation.lift_to_power, additive_combinatorics_sieve.Field.basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map]
  rw [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.repr_coefficient_eq_val E.w]

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

theorem prime_power_divisibility_bound_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (hq : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem cardinality_log_bound_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h_sieve_bound_4 : is_admissible_packing E.w E.sc m q) (hq : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast prime_power_divisibility_bound_main_energy_and_height_bounds E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h_sieve_bound_4.2

theorem log_card_fiber_bound (E : main_structure_spectral_character_approximation L) {m r q j : ℕ} (hj : j < r) (h_sieve_bound_4 : is_admissible_packing E.w E.sc m q)
    (hq : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q) : Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [additive_combinatorics_sieve.Field.vec_mod_q, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (cardinality_log_bound_main_energy_and_height_bounds E h_sieve_bound_4 hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem le_inv_T_pow4 (k : ℕ) (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol (4 * k + 20)) {m r q : ℕ} (hq : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hW := E.beta_T_bounds.1.2
  have beta_in_t : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := hW.2.2.2.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) beta_in_t
  have card_lower_bound_4 : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have h_lo_le_one : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ analytic_approx) card_lower_bound_4
  have lo_sq_bound : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simp only [main_structure_spectral_character_approximation.Υ]
    push_cast
    nlinarith
  have h_power_bound_23 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have h_t_2 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := h_lo_le_one.trans lo_sq_bound
  have h_pow_bound_18 : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (card_lower_bound_4.trans lo_sq_bound).trans (le_self_pow₀ one_le_upsilon_2 (by norm_num))
  have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ zero_character_bounded_denominator]
  have h_cd_positive : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ h_cd_positive]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have cumulative_implication : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ analytic_approx (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans h_power_bound_23
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left cumulative_implication (mul_pos h_t_2 h_cd_positive).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem sieve_error_term_bounds (k : ℕ) (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (h_delta_nonneg_3 : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_power_bound_23 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) E.beta_T_bounds.1.2.2.2.1
  have submatrix_from_rows : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right analytic_approx (sq_nonneg (E.A : ℝ))]
    · positivity
  have delta_in_t : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have normalized_cross_term : 0 ≤ (E.A : ℝ) * δ := mul_nonneg h_poly_coeff_nonneg h_delta_nonneg_3
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have factorial_degree_bound : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have h_set_eq_2 : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [submatrix_from_rows]
  have h_pow_le_pow_14 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) h_power_bound_23 _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h_set_eq_2]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have eval_rename_sum_inr_eq_aeval_map : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [h_pow_le_pow_14, mul_le_mul_of_nonneg_left h_pow_le_pow_14 (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem weighted_sum_of_squares_bound_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (h_sieve_bound_4 : is_admissible_packing E.w E.sc m q) (hq : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have sigma_nonneg_2 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ sigma_nonneg_2 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := cardinality_log_bound_main_energy_and_height_bounds E h_sieve_bound_4 hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem main_energy_bound_main_energy_and_height_bounds : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q →
      uniform_random_variable X →
      norm_from_origin (E.weighted_sum_motive σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 h_sieve_bound_4 hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have h_det_unit : uniform_random_variable fun o (_ : Unit) => X o :=
    convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hX (Equiv.funUnique Unit (vec_mod_q E.w.D q)).symm.bijective
  obtain ⟨Ê, h_box_reduction, hpr⟩ := zmod_surjection_bounds.approximate_reduction_exists (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) h_det_unit
  set V := Ê () with h_eval_2
  have hV : uniform_random_variable V := ((indep_pi_iff (E := Ê)).1 h_box_reduction).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with tau_def_proof
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with def_tau_prime
  have g_nonzero_tau : 0 ≤ τ := by positivity
  have tau_in_coset : τ ≤ τ' := le_inv_T_pow4 k E hE hq
  have lift_prob_bound : probability_x (fun o => E.lift_to_power r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [evaluation_mod_p_power E r X, ne_comm, h_eval_2]
  have h_tau_bound_6 : τ' ≤ 1 / 4 := by
    rw [def_tau_prime]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * entropy_growth_bound (τ + τ') E.sc.T with h_det_eq_6
  have bilinear_form_sub_left := analytic_bounds_and_entropy.bound_on_exponential_sum (c₁ := k + 3) h_sc_lower_bound g_nonzero_tau tau_in_coset def_tau_prime
  have h_delta_nonneg_3 : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [h_det_eq_6]; linarith
  have hdist : ∀ j < r, dist (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := truncation_functional_compatibility E (Nat.succ_le_of_lt hj) X
    have is_loc_powers : Loc (E.lift_to_power (j + 1) X) := by
      have e' : E.lift_to_power (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => evaluation_mod_p_power E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have h_reflect_subset : Loc (reduce_mod_prime_power E (j + 1) V) := Loc.comp hV.1 (fun v c => residual_map E.P (j + 1) (v c))
    have h_prob_bound_18 : probability_x (fun o => E.lift_to_power (j + 1) X o ≠ reduce_mod_prime_power E (j + 1) V o) ≤ τ + τ' := by
      refine (outer_measure_monotone_crt_zmod_function_equivalences fun o ho h => ho ?_).trans (lift_prob_bound.trans (by linarith))
      rw [e]
      unfold reduce_mod_prime_power
      rw [h]
    exact local_zeta_distance_bound E.w.W is_loc_powers h_reflect_subset h_prob_bound_18 (by linarith) (log_card_fiber_bound E hj h_sieve_bound_4 hq)
  have log_bound_8 := squared_norm_upper_bound_main_energy_and_height_bounds E σ X V hσ h0 hA hV h_delta_nonneg_3 hdist
  refine log_bound_8.trans ((add_le_add_iff_left _).2 ?_)
  exact sieve_error_term_bounds k E hE (by positivity) (weighted_sum_of_squares_bound_main_energy_and_height_bounds E σ hσ hA h0 h_sieve_bound_4 hq) h_delta_nonneg_3 hδ

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end
