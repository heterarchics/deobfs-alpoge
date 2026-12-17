module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound
public import Proofs.sparse_sum_distance_bound
public import Proofs.rational_approximation_existence
public import Proofs.entropy_density_lifting_bounds
public import Proofs.density_equidistribution
public import Proofs.box_embedding_decomposition
public import Proofs.multicomplex_approximation
public import Proofs.rational_approximation_projection
public import Proofs.uniform_fiber_surjectivity
import Proofs.riemann_sum_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.root_continuity_and_factorization

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def box_to_zmod_up (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.rescale_modulus a Q)) : ZMod (e.rescale_modulus a Q (e.up ())) :=
  X' (e.up ())

theorem box_to_zmod_up_nonzero (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q) : uniform_fiber_cardinality (e.box_to_zmod_up (Q := Q) a) := by
  exact box_projection_surjectivity.box_projection_surjective_box_surjectivity_constructions (Q := e.rescale_modulus a Q) (e.up ())

def box_to_zmod_lo (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.rescale_modulus a Q)) : ZMod (Q (e.lo ())) :=
  ((e.lifted_coordinate a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem box_to_zmod_lo_nonzero (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q) : uniform_fiber_cardinality (e.box_to_zmod_lo (Q := Q) a) := by
  exact box_projection_surjectivity.lifted_coordinate_surjective e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem main_equidistribution_bound_box_lifting_fundamentals : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (irrelevant_ideal : w.field_sieve_data sc (e.rescale_modulus a Q (e.up ())) X) (h_approx_cond_12 : w.field_sieve_data sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.weight_exception_sum_bound (1 / 8) (fun P =>
      ∀ E₁ E₂ : product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (shifted_pair E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P)) → ((a : ℕ) : algebraic_closure_zmod P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : algebraic_closure_zmod P) ≠ 0) →
        ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
            t • (w.parallel_set P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.parallel_set P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • limit_of_frobenius_twists (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
              ((((wi : ℤ) : algebraic_closure_zmod P) + ((a : ℕ) : algebraic_closure_zmod P)⁻¹ : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
            (w.parallel_set P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.parallel_set P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      corner_distance_structure (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi)
          (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (add (preimage_2 (e.box_to_zmod_up a) (e.box_to_zmod_up_nonzero ha) irrelevant_ideal.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
          (preimage_2 (e.box_to_zmod_lo a) (e.box_to_zmod_lo_nonzero ha) h_approx_cond_12.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha main_implication_one_holds_number_theoretic_transfer k ν hν k_at_least_three h_length_bound_2 Hn diff_helper wi hw0 hwH hoff log_bound_30 hQ t ht hΛ R hR st J approximation_step_ten sY irrelevant_ideal h_approx_cond_12 δ₀
    hyp he X' hX'
  open approximation_bounds in
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h_t_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have transition_matrix_existence : 0 < k := by omega
  have imaginary_part_inequality : 1 ≤ a := ha.1
  have one_le_h : 1 ≤ Hn := le_trans (by exact_mod_cast (diff_helper ⟨0, transition_matrix_existence⟩).1) (diff_helper ⟨0, transition_matrix_existence⟩).2
  have root_le_t : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2_intertwining : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) root_le_t)
  obtain ⟨h_log_bound_37, -, -, h_mul_le_mul_19⟩ := at_power hT h_ideal_gen_prop height_eq_one_when_in_ring hΛ
  set def_height_bounds_and_constructions_4 : product_finite_type → Box Q := fun o => e.ex a wi (X' o) with weighted_triple_approx
  have maps_to_approx : uniform_random_variable def_height_bounds_and_constructions_4 := composition_preserves_property_predicate_height_bounds (e.box_lifting_is_valid ha wi) X' hX'
  obtain ⟨h_congruence_bound_2, ideal_restriction_norm_bound, h_discrepancy_bound, h_derivation_rule⟩ := lifting_congruence_bounds e ha main_implication_one_holds_number_theoretic_transfer hw0 one_le_h hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → approximation_data_field_sieve_construction w (Box Q) := fun v =>
    preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) with z_def
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with pt_def
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [pt_def]; ring⟩,
      fun v h => hoff v (by simp only [pt_def] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have h_t_cubed_le_s : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos valuation_subring_integral 2]
  have h_s1_lower_bound : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have g_le_s_one : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with obtain_extra_2
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have h_frobenius_lifting : ∀ {restricted_subring_mem mv_poly_def : ℕ} [NeZero restricted_subring_mem] [NeZero mv_poly_def] {a' c' : ℕ → ℝ → ℝ≥0} (extended_configuration_data : w.field_sieve_data sc restricted_subring_mem a')
      (shifted_vector_descent_approximation_framework : w.field_sieve_data sc mv_poly_def c') {B : product_finite_type → ZMod restricted_subring_mem} {V : product_finite_type → ZMod mv_poly_def}, uniform_random_variable B → uniform_random_variable V →
      w.approximation_sequence (extended_configuration_data.Y B ⊞₂ shifted_vector_descent_approximation_framework.Y V) R₁ D₁ o := by
    intro restricted_subring_mem mv_poly_def _ _ a' c' extended_configuration_data shifted_vector_descent_approximation_framework B V hB hV
    exact addition_of_bounded_elements sc.ω h_s1_lower_bound g_le_s_one g_le_s_one g_le_s_one g_le_s_one (h_log_bound_37.trans' (by rw [hS₁])) (extended_configuration_data.approx _ hB) (shifted_vector_descent_approximation_framework.approx _ hV)
  have almost_every : ∀ X : product_finite_type → Box Q, uniform_random_variable X → ∀ v, w.approximation_sequence ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [z_def, y_map_decomposition_via_embedding e J (ν v) X]
    exact h_frobenius_lifting (J _) (J _) (a_measurable (composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) X hX) _)
      (a_measurable hX _)
  have h_s_one_pos : 0 < S₁ := by linarith
  have h_inverse_bound_4 : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have t_sq_inv_bound : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have inv_s1_nonneg : 0 ≤ 1 / S₁ := by positivity
  have h_o_nonneg : 0 ≤ o := by rw [ho]; linarith
  have h_log_deriv_inv : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have h_eq_image : o ≤ 1 := by linarith
  have r_one_le : 1 ≤ R₁ := by rw [hR₁]; linarith
  have log_s1_nonneg_2 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_d1_nonneg : 0 ≤ D₁ := by
    rw [obtain_extra_2]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) log_s1_nonneg_2
    linarith
  have h_sum_bound_31 : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.linear_log_cubic_bound.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have h_r0_lower_bound : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have r0_bound : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have h_base_le_r : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left h_sum_bound_31 (by positivity)
    linarith
  have h_coeff_filter : ∀ v, approximable_by_ball (z v) ((R₀ : ℝ) / t) o := by
    intro v Z one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨u, hu, hdu⟩ := almost_every Z one_point_weighted_sum_probabilistic_independence_bounds v
    refine ⟨u, step_function_threshold_probabilistic_independence_bounds.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) h_o_nonneg
    linarith
  have approx_bound_result := approximation_bound_monotone_predicate_height_bounds hν existence_special_eigenvector transition_matrix_existence h_t_pos h_base_le_r z h_coeff_filter def_height_bounds_and_constructions_4 maps_to_approx
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast k_at_least_three) h_length_bound_2
  have h_pow_le_pow_56 : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_pow_lower : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have h_mem_filter : 100 * u ≤ sc.T := by
    rw [← h_pow_le_pow_56, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right h_pow_lower (by linarith : (0 : ℝ) ≤ u); linarith
  have k_le_t_2 : (k : ℝ) ≤ sc.T := by linarith
  set ideal_generation_bounds : ℝ := 3 * Hn with h_ge_three
  have ideal_gen_bound : 1 ≤ ideal_generation_bounds := by rw [h_ge_three]; linarith
  have nu_bounded : ∀ v, |(ν v : ℝ)| ≤ ideal_generation_bounds := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(diff_helper v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, h_ge_three]; linarith [(diff_helper v).2]
  have h_constants_bound : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h_log_bound_63 : Real.log ideal_generation_bounds ≤ sc.T := by
    rw [h_ge_three, Real.log_mul (by norm_num) (by linarith)]; linarith
  have h_weighted_hom : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_submodule_base_ge_one : (1 : ℝ) ≤ a := by exact_mod_cast imaginary_part_inequality
  have h_per_vertex_budget : (a : ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
  have h_abs_pt_bounds : |(pt.1 : ℝ)| ≤ ideal_generation_bounds ∧ |(pt.2 : ℝ)| ≤ ideal_generation_bounds := by
    have h_nonneg_product_13 : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) h_weighted_hom
    have a_wi_le_2hn : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right h_per_vertex_budget h_weighted_hom).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, h_radius_2, hr1, norm_inv_two_real_le_one⟩ := approximation_existence_entropy_density_box_inequalities (w := w) (sc := sc) (Γ := Box Q) transition_matrix_existence k_le_t_2 hν ideal_gen_bound nu_bounded
    h_log_bound_63 existence_special_eigenvector h_abs_pt_bounds ht r_one_le h_d1_nonneg h_o_nonneg h_eq_image h_r0_lower_bound r0_bound (at_power hT h_ideal_gen_prop height_eq_one_when_in_ring hΛ).2.1 z def_height_bounds_and_constructions_4 maps_to_approx (almost_every def_height_bounds_and_constructions_4 maps_to_approx)
  have hUp : uniform_random_variable fun o => e.box_to_zmod_up a (X' o) := composition_preserves_property_predicate_height_bounds (e.box_to_zmod_up_nonzero ha) X' hX'
  have h_last_component_15 : uniform_random_variable fun o => e.box_to_zmod_lo a (X' o) := composition_preserves_property_predicate_height_bounds (e.box_to_zmod_lo_nonzero ha) X' hX'
  set tgt := irrelevant_ideal.Y (fun o => e.box_to_zmod_up a (X' o)) ⊞₂ h_approx_cond_12.Y (fun o => e.box_to_zmod_lo a (X' o)) with h_t_zero_beyond_m
  have h_approx_seq_2 : w.approximation_sequence tgt R₁ D₁ o := h_frobenius_lifting irrelevant_ideal h_approx_cond_12 hUp h_last_component_15
  have h_box_to_zmod_eq : (fun o => e.box_to_zmod_lo a (X' o)) = fun o => def_height_bounds_and_constructions_4 o (e.lo ()) := funext fun o => ideal_restriction_norm_bound o
  have hB : ∀ v, uniform_random_variable fun o => e.rel_update (ν v) (def_height_bounds_and_constructions_4 o) (e.up ()) := fun v =>
    a_measurable (composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) def_height_bounds_and_constructions_4 maps_to_approx) _
  have proper_analytic_data_7 : uniform_random_variable fun o => def_height_bounds_and_constructions_4 o (e.lo ()) := a_measurable maps_to_approx _
  have h_eval_property := sc.ω.weight_condition_finset_sum Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    distance_bound_sparse_sums e2_intertwining (J (e.up ())) (J (e.lo ())) (hB v) proper_analytic_data_7)
  have m_eq_n_mul_two_t := distance_bound_sparse_sums e2_intertwining irrelevant_ideal h_approx_cond_12 hUp h_last_component_15
  have h_power_ineq_6 := injective_modular_construction sc.ω hν one_le_h diff_helper imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have h_inv_twelve_bound : sc.e ≤ 1 / 2 := sc.linear_log_cubic_bound.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ valuation_subring_integral (by positivity)]; nlinarith only [h_inv_twelve_bound, valuation_subring_integral]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have cumulative_implication : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, transition_matrix_existence⟩⟩
  have h_intro_56 := prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω
      (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω norm_inv_two_real_le_one hyp) h_eval_property) m_eq_n_mul_two_t) h_power_ineq_6) le_rfl (Q' := fun P =>
      dist (w.A.field_map P r) (w.A.field_map P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P h_weighted_homog_sum ⟨⟨⟨⟨hP1, hP2⟩, h_theta⟩, h_fourth_chosen⟩, hinj, h_in_annihilator, injectivity_x⟩
    obtain ⟨E₁, E₂, hE, h_approx_condition, h_prob_indep_bound_5⟩ := existence_approximate_zmod_lifts e J maps_to_approx h_weighted_homog_sum
    have h_proper_analytic_17 : uniform_random_variable E₂ := pair_independent_snd hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.parallel_set P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.parallel_set P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.field_map P ((z v).Y def_height_bounds_and_constructions_4)) (y v) ≤ 5 / sc.T := by
      intro v
      have coord_compatible := y_map_decomposition_via_embedding e J (ν v) def_height_bounds_and_constructions_4
      rw [show (z v).Y def_height_bounds_and_constructions_4 = _ from coord_compatible]
      refine h_theta v (Finset.mem_univ _) _ E₂ ?_ h_proper_analytic_17 ?_ (h_prob_indep_bound_5.trans (by linarith))
      · have := unit_matrix_preserves_relation hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := density_linear_combination_triangle (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := lift_vec_to_O fun o => def_height_bounds_and_constructions_4 o (e.up ()))
          (V₂ := lift_vec_to_O fun o => def_height_bounds_and_constructions_4 o (e.lo ())) (W := lift_vec_to_O fun o => e.rel_update (ν v) (def_height_bounds_and_constructions_4 o) (e.up ())) 1 (ν v)
        have h3 : probability_x (fun o => lift_vec_to_O (fun o => e.rel_update (ν v) (def_height_bounds_and_constructions_4 o) (e.up ())) o ≠
            1 * lift_vec_to_O (fun o => def_height_bounds_and_constructions_4 o (e.up ())) o + ν v * lift_vec_to_O (fun o => def_height_bounds_and_constructions_4 o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact h_derivation_rule (ν v) (by linarith [(diff_helper v).1]) (diff_helper v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have h_sieve_weight_2 : ∀ v, |(y v).step_mean| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.field_map P ((z v).Y def_height_bounds_and_constructions_4)).step_mean = 0 := by
        rw [box_projection_surjectivity.preserved_under_prime_map]; exact (z v).mean def_height_bounds_and_constructions_4 maps_to_approx
      have := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.field_map P ((z v).Y def_height_bounds_and_constructions_4)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have coeff_zero_injective : Function.Injective fun v : Fin k => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) p) with hz'
    have z_prime_eq_t_smul : ∀ v, z' (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun coeff_zero_injective v)
    set s : algebraic_closure_zmod P := ((wi : ℤ) : algebraic_closure_zmod P) + ((a : ℕ) : algebraic_closure_zmod P)⁻¹ with hs
    have h_sum_bound_5 : ∀ v, s ≠ ((ν v : ℤ) : algebraic_closure_zmod P) := by
      intro v h
      apply injectivity_x v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have span_eq_maximal_ideal : s * (pt.2 : algebraic_closure_zmod P) = (pt.1 : algebraic_closure_zmod P) := by
      rw [pt_def, hs]; push_cast; field_simp
    have hA := hP1 hinj s h_sum_bound_5 span_eq_maximal_ideal y z' z_prime_eq_t_smul
    have hH := hP2 E₁ E₂ hE hinj h_in_annihilator injectivity_x z' z_prime_eq_t_smul
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_in_annihilator ((CharP.cast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have h_eval_ne_prob : uniform_random_variable fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := unit_matrix_preserves_relation hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have h_probability_bound : probability_x (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          slice_by_fixed_q _ (lift_vec_to_O fun o => e.box_to_zmod_up a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := density_linear_combination_triangle (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := lift_vec_to_O fun o => def_height_bounds_and_constructions_4 o (e.up ()))
        (V₂ := lift_vec_to_O fun o => def_height_bounds_and_constructions_4 o (e.lo ())) (W := lift_vec_to_O fun o => e.box_to_zmod_up a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : probability_x (fun o => lift_vec_to_O (fun o => e.box_to_zmod_up a (X' o)) o ≠ (a : ℤ) * lift_vec_to_O (fun o => def_height_bounds_and_constructions_4 o (e.up ())) o +
          ((a : ℤ) * wi + 1) * lift_vec_to_O (fun o => def_height_bounds_and_constructions_4 o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ h_discrepancy_bound
        congr 1; funext o; congr 1; simp only [lift_vec_to_O, root_continuity_and_factorization.box_to_zmod_up]; ring
      have h2 : probability_x (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => e.box_to_zmod_up a (X' o)) o) =
          probability_x (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => e.box_to_zmod_up a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have h_prob_bound_9 : probability_x (fun o => E₂ o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => e.box_to_zmod_lo a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [h_box_to_zmod_eq]; linarith
    have hT' := h_fourth_chosen _ E₂ h_eval_ne_prob h_proper_analytic_17 h_probability_bound h_prob_bound_9
    have hsum : (∑ v, (dist (w.A.field_map P ((z v).Y def_height_bounds_and_constructions_4)) (y v) + |(y v).step_mean|)) / k ≤ 10 / sc.T := by
      have h_zero_ne_k : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
      rw [div_le_iff₀ h_zero_ne_k]
      calc (∑ v, (dist (w.A.field_map P ((z v).Y def_height_bounds_and_constructions_4)) (y v) + |(y v).step_mean|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (h_sieve_weight_2 v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.field_map P r) (w.A.field_map P tgt)
        ≤ dist (w.A.field_map P r) (((k : ℝ≥0) * t)⁻¹ • limit_of_frobenius_twists (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z' (s : OnePoint (algebraic_closure_zmod P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • limit_of_frobenius_twists (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z' (s : OnePoint (algebraic_closure_zmod P)))
              (w.parallel_set P sc.n approximation_step_ten (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.parallel_set P sc.n sY E₂) +
            dist (w.parallel_set P sc.n approximation_step_ten (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.parallel_set P sc.n sY E₂)
              (w.A.field_map P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.field_map P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have h_norm_nonzero : 0 < sc.ω.Λ := by have reduction_coordinate_height_dichotomy := pow_pos valuation_subring_integral 6; linarith
  have h_log_cubed_eq_2 : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have h_k_times_hundred_le : (k : ℝ) * 100 ≤ sc.T := by linarith only [h_length_bound_2, h_mem_filter]
      rw [mul_div_assoc', div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith only [h_k_times_hundred_le]
    have h_minkowski_approx : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [one_le_h])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), log_bound_30, h_mem_filter, hu3]
    have h_log_bound_91 : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [one_le_h])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have from_membership : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h_length_bound_2, h_mem_filter, hT, hu3]) 2
      have h_t_pow : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have implies_chain_step : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right h_t_pow (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := implies_chain_step.trans h_mul_le_mul_19
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_norm_nonzero]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have map_r_eq_s : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [h_inverse_bound_4, t_sq_inv_bound]
    have h2 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, h_ideal_gen_prop]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [map_r_eq_s, h_o_nonneg]
  have hfin := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.dist_bound_via_covering (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, h_radius_2, (dist_self r).le⟩ h_approx_seq_2
    (one_div_pos.2 valuation_subring_integral) map_r_eq_s hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, h_ideal_gen_prop])) (pow_pos valuation_subring_integral 2)))
    sc.ω h_intro_56 ((add_le_add h_log_cubed_eq_2 (at_power hT h_ideal_gen_prop height_eq_one_when_in_ring hΛ).2.2.1).trans_lt (by norm_num))
  have gz_nonzero : sc.G ≠ 0 := by linarith only [hT, h_ideal_gen_prop]
  have type_nonempty : sc.T ≠ 0 := valuation_subring_integral.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 valuation_subring_integral).le
  rw [hsq] at hfin
  have h_j_bound_2 := thirty_over_T_bound hT
  have h_val_one_implies_w_zero : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) valuation_subring_integral.le)
    have reduction_coordinate_height_dichotomy : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [h_log_deriv_inv, h4, reduction_coordinate_height_dichotomy]
  have div_ineq : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((to_multilinear_map hν pt t R z).Y def_height_bounds_and_constructions_4) tgt ≤ _
  calc dist ((to_multilinear_map hν pt t R z).Y def_height_bounds_and_constructions_4) tgt
      ≤ dist ((to_multilinear_map hν pt t R z).Y def_height_bounds_and_constructions_4) ((to_multilinear_map hν pt t R₀ z).Y def_height_bounds_and_constructions_4) + dist ((to_multilinear_map hν pt t R₀ z).Y def_height_bounds_and_constructions_4) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [h_val_one_implies_w_zero, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, h_j_bound_2, div_ineq]

end spectral_character_approximation.canonical_submodule_pair.root_continuity_and_factorization
