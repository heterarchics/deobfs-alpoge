module

public import Proofs.automorphism_energy
public import Proofs.convex_sum_pairing_bounds
public import Proofs.cone_measure_approximation
public import Proofs.smoothed_fourier_convolution_bound
public import Proofs.product_entropy_bounds
public import Proofs.entropy_mutual_info_bound
public import Proofs.pairwise_independence_sum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sieve_transfer_coboundary_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_ratio_bound (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : bounded_measurable_function L}
    (ha : chain_and_tails_property w sc c B m a) (hQ : is_admissible_packing w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW
  have hT := sc.sc_T_lower_bound
  have hτ := sc.tau_positive_2
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := h_continuous_3.trans h_bound_122
  have prime_factor_result : 0 < g.β := by linarith
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_product_ge_one (by omega)).trans term_rcuemq
  have h_beta_tau_ge_one : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left term_dkpmwk prime_factor_result.le
    rwa [mul_inv_cancel₀ prime_factor_result.ne'] at this
  obtain ⟨-, h_diag⟩ := sc.scaled_component_has P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have p_eq_maximal_ideal : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le h_diag m
  have log_height_nonneg : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le p_eq_maximal_ideal
  have h_root_exists_2 : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have h_lo_nonneg_2 : 0 < sc.lo := by linarith
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos log_height_nonneg h_lo_nonneg_2) h_root_exists_2
  rw [div_le_div_iff₀ h_log_height_nonneg_2 (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right p_eq_maximal_ideal (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) h_beta_tau_ge_one) log_height_nonneg.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo log_height_nonneg.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left h_root_exists_2 hτ.le

theorem single_prime_sieve_bound (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (imaginary_part_inequality : ∀ j μ, a j μ ≤ 1) {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    norm_from_origin (w.omega_is_good.parallel_set P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (w.omega_is_good.parallel_set P n a E)), ← norm_sq_eq_sq_norm, w.triangle_bound P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := multi_self_pairing_bound (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast imaginary_part_inequality j μ)
    simpa using h
  · have h0 : w.omega_is_good.parallel_set P n a E = 0 := by
      unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem norm_subadditive_norm_group_action_properties (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) (imaginary_part_inequality : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o) :
    norm_from_origin (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (main_existence_theorem.product_metric_entropy_bounds.finset_sum_norm_triangle _ _).trans ?_
  calc ∑ i ∈ Finset.univ, norm_from_origin (w.omega_is_good.parallel_set P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => single_prime_sieve_bound w P (ha i) (imaginary_part_inequality i) (fiberwise_independent hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem closeness_of_nearby_sieve_configurations (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) {Γ : Type} [Fintype Γ] {Z Z' : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : probability_x (fun o => Z o ≠ Z' o) ≤ δ) (siegel_height_bound : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (kernel_quotient_path_construction w.W Z) (kernel_quotient_path_construction w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have hτ := sc.tau_le_bound_2
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_mul_le_26 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 valuation_subring_integral
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt valuation_subring_integral.le
  have h_delta_nonneg_3 : 0 ≤ δ := (modular_update_probability.nonneg_modular_update_probability _).trans hδ
  have one_lt_e : sc.e ≤ 1 := he1.trans (by rw [div_le_one valuation_subring_integral]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le one_lt_e
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := siegel_height_bound
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ valuation_subring_integral.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have eta_in_interval : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have h_t_sq_le_t_cube : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [eta_in_interval]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h_t_sq_le_t_cube)
  have h_prod_ne_zero : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee valuation_subring_integral.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le one_lt_e
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := local_zeta_distance_bound w.W one_point_weighted_sum_probabilistic_independence_bounds hZ' hδ h12 hΓ
  have bilinear_form_add_left_pointwise_product_bilinear_shift := entropy_and_mutual_information_bounds.upper_bound_entropy_and_mutual_information_bounds h_delta_nonneg_3 (by positivity) h12 hx h_prod_ne_zero
  calc dist (kernel_quotient_path_construction w.W Z) (kernel_quotient_path_construction w.W Z') ≤ 2 * entropy_growth_bound δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem sieve_transfer_with_perturbation (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)} {V : ν → product_finite_type → vec_mod_q w.D q₁} {V' : ν → product_finite_type → vec_mod_q w.D q₂}
    (h : w.evasion_condition_field_sieve_construction_2 P n ε E fun k => w.twisted_module_map 1 (V' k))
    (hδ : probability_x (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.evasion_condition_field_sieve_construction_2 P n (ε + δ) E fun k => w.twisted_module_map 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (modular_update_probability.measure_subadditivity_union (B := fun o => E (α, τ') o ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have boolean_component_weight : w.twisted_module_map 1 (V α) o = w.twisted_module_map 1 (V' α) o := by
    show additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (V α o) = additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (V' α o)
    simp only [additive_combinatorics_sieve.Field.lift_vec_to_O, hC α]
  show ¬(E (α, τ') o ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (V α) o))
  rw [boolean_component_weight, hB]
  exact fun h' => h' rfl

theorem bound_kd_by_T {T k d c : ℝ} (hT : 100 ≤ T) (from_membership : 1 ≤ k) (tk_plus_one_le : k ^ 4 ≤ T) (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ c)
    (supported_by_k_3 : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have valuation_subring_integral : 0 < T := by linarith
  have hc1 : 1 ≤ c := moller_column_decomposition.trans hdc
  have h_c_sq_bound : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans supported_by_k_3
  have term_zasiob : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans h_c_sq_bound
  have iterated_tower_bounds_2 : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) valuation_subring_integral.le (by norm_num)).1 h4

theorem dist_bound_via_shared_orbit {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using op_lipschitz a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := op_lipschitz b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem coboundary_lipschitz_bound {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (a y y' : X) (h : inner_product_form a y' = 0) :
    |inner_product_form a y| ≤ norm_from_origin a * dist y y' := by
  have := cross_inner_product_approx a y y'
  rwa [h, sub_zero] at this

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sieve_transfer_coboundary_bounds
