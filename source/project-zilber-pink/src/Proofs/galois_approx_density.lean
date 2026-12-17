module
public import Proofs.field_sieve_approximation_2
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.log_sqrt_asymptotics
public import Proofs.sieve_density_estimate
import Proofs.weighted_prime_exception
import Proofs.vojta_integral_functional
import Proofs.reduction_map_commutes
import Proofs.lift_matrix_approximation
import Proofs.projection_norm_lipschitz
import Proofs.outer_measure_properties
import Proofs.submodule_coloring_predicate
import Proofs.sup_convolution_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem equals_res_projection (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P y = (w.res (w.prime_index_pair P hP)).field_map y := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  rw [dif_pos hP]
  rfl

private theorem commutes_with_field_galois_approximation_2 (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (A : ℝ≥0) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P (y.is_rat_trunc A) = (w.truncated_composition_in_kernel P y).is_rat_trunc A := by
  rw [equals_res_projection w hP, equals_res_projection w hP]
  exact reduction_data_field_valuation_galois.proj_dilation _ A y

private theorem commutes_with_field_galois_approximation_3 (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P y.is_rat_of = (w.truncated_composition_in_kernel P y).is_rat_of := by
  rw [equals_res_projection w hP, equals_res_projection w hP]
  exact reduction_data_field_valuation_galois.lift_proj_commutes _ y

private theorem preserves_and_field_galois_approximation (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) :
    (w.truncated_composition_in_kernel P y).step_mean = y.step_mean ∧ p_adic_norm_formula (w.truncated_composition_in_kernel P y) = p_adic_norm_formula y := by
  rw [equals_res_projection w hP]
  exact masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure (w.prime_index_pair P hP) y

theorem disagreement_bound_from_two_approximations (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} {n : ℕ} {τ₁ τ₂ : ℝ} {E E' : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    {V : σ → saturation_set → 𝓞 L} (hE : w.valid_modular_assignment P n τ₁ E V) (h_k_exists_3 : w.valid_modular_assignment P n τ₂ E' V) (α : σ) :
    probability_x (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := sieve_projection_bounds.outer_measure_subadditive_zmod_encode_decode (hE.2 α) (h_k_exists_3.2 α)
  refine le_trans (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem main_construction_data_additive_combinatorics_sieve.large_sieve_main_estimate (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (h_nu_not_mem : ν ≤ S ^ 2)
    (h_red : ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun o α => E α o) →
      p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.valid_modular_assignment P n (4 * delta_i S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (independent_on_Z : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P => dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.approximation_bound_condition_field_sieve_construction ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.prime_lower_bound_2
  have h_poly_coeff_nonneg : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have h_single_le_sum : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := nu_sqrt_log_le_cubic_bound hS hν h_nu_not_mem
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun o α => E' α o) →
      dist (w.omega_is_good.cone_module_from_family P n (a P) E') ((w.omega_is_good.cone_module_from_family P n (a P) E').is_rat_trunc (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' h_k_exists_3 =>
    dist_to_truncation_bound_additive_combinatorics_sieve (fun k => w.omega_is_good.even_moment_bound P (h7 P hP) (htP P hP).1 h_k_exists_3 k) hS hν h_nu_not_mem (h_red P hP E' h_k_exists_3)
  generalize ha_def_2 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at h_poly_coeff_nonneg h_single_le_sum htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ h_poly_coeff_nonneg
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) independent_on_Z
  have inv_pos_2 : 0 < S⁻¹ := inv_pos.2 hS0
  have h_inv_in_b : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have h_one_mem_2 : 1 / S = S⁻¹ := one_div S
  have three_div_s : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have h_sieve_weight_2 : ∀ P ∈ ω.S, ∀ E' : σ → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun o α => E' α o) →
      (w.omega_is_good.cone_module_from_family P n (a P) E').step_mean = 0 := fun P hP E' h_k_exists_3 => w.omega_is_good.has_zero_mean P (h7 P hP) (htP P hP).1 h_k_exists_3
  have equivariant_data : ∀ P ∈ ω.S, ∀ E' : σ → saturation_set → ZMod ((P : ℕ) ^ n), (proper_analytic_action_data fun o α => E' α o) →
      dist ((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal) (w.omega_is_good.cone_module_from_family P n (a P) E') ≤
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' h_k_exists_3
    have h1 : dist ((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal) ((w.omega_is_good.cone_module_from_family P n (a P) E').is_rat_trunc A.toNNReal) ≤
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E') := by
      simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz A.toNNReal).dist_le_mul (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E')
    have h2 := htail P hP E' h_k_exists_3
    rw [dist_comm] at h2
    exact (dist_triangle _ ((w.omega_is_good.cone_module_from_family P n (a P) E').is_rat_trunc A.toNNReal) _).trans (add_le_add h1 h2)
  have h_lower_bound_7 : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have z_sub_x_ne_zero : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one inv_pos_2.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, h_log_height_nonneg_2, hg0⟩ := prime_weight_structure.weight_exception_sum_bound.witness_bound ω h_approx_bound_6 hε g hg independent_on_Z
  have gcd_ne_zero : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), h_one_mem_2]
    have matrix_right_inverse : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left h_lower_bound_7 he0
    have matrix_left_inverse : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 inv_pos_2.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have step_mean_bound : |(y.is_rat_trunc A.toNNReal).step_mean| ≤ e * (1 + 1 / S) + 1 / S := by
    have h_proper_analytic_2 : proper_analytic_action_data fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (entropy_decomposition_determinant.probabilistic_independence_bounds.proj_dist_le_dist (matrix_reduction_relation.sub_unit_trivial _) ((w.truncated_composition_in_kernel P0 y).is_rat_trunc A.toNNReal)
      (h_sieve_weight_2 P0 hP0 (E P0) h_proper_analytic_2)).2
    have hm : ((w.truncated_composition_in_kernel P0 y).is_rat_trunc A.toNNReal).step_mean = (y.is_rat_trunc A.toNNReal).step_mean := by
      rw [← commutes_with_field_galois_approximation_2 w (hIn hP0), (preserves_and_field_galois_approximation w (hIn hP0) _).1]
    rw [hm] at h1
    have h2 := equivariant_data P0 hP0 (E P0) h_proper_analytic_2
    have pfaffian_as_determinant_of_submatrix : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [three_div_s, h_one_mem_2]; nlinarith
    linarith [h_log_height_nonneg_2]
  have hyr : w.IsRat (y.is_rat_trunc A.toNNReal).is_rat_of (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.is_rat_trunc A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [step_mean_bound]
  have h_transform_set_2 : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [h_one_mem_2]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [h_one_mem_2]; exact h_inv_in_b
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with q_zero_eq
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have c0_nonneg : 0 ≤ c0 := by positivity
  have h_main_goal_3 : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.is_rat_trunc A.toNNReal).is_rat_of, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.gaussian_sum_one_dim_bound, ← Finset.sum_filter, ← Finset.sum_mul]
    have ht_result : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := h_approx_bound_6
      unfold prime_weight_structure.weight_exception_sum_bound at h
      convert h using 3
    have h_lift_5 : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul ht_result this h_main_goal_3 (by positivity)
    have reduction_coordinate_height_dichotomy : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, three_div_s, h_one_mem_2]
      have pm_identity : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have four_arg_typed_product : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one inv_pos_2.le (by linarith) (by norm_num)
        linarith
      have pointwise_has_witness : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one inv_pos_2.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' h_k_exists_3
    dsimp only
    have h_main_bound_2 : w.truncated_composition_in_kernel P (y.is_rat_trunc A.toNNReal).is_rat_of = ((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal).is_rat_of := by
      rw [commutes_with_field_galois_approximation_3 w (hIn hP), commutes_with_field_galois_approximation_2 w (hIn hP)]
    rw [h_main_bound_2]
    have proper_analytic_data_6 : proper_analytic_action_data fun o α => E' α o := h_k_exists_3.1
    by_cases hq : Q P
    · have h1 := (entropy_decomposition_determinant.probabilistic_independence_bounds.proj_dist_le_dist (matrix_reduction_relation.sub_unit_trivial _) ((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal)
        (h_sieve_weight_2 P hP E' proper_analytic_data_6)).1
      have h2 := equivariant_data P hP E' proper_analytic_data_6
      have g_nonzero_tau : 0 ≤ 5 * delta_i S := by unfold delta_i; positivity
      have hτ1 : 5 * delta_i S ≤ 1 := by
        unfold delta_i
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one inv_pos_2.le (by linarith) (by norm_num)
        linarith
      have hd := w.omega_is_good.distance_bound_via_agreement P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 proper_analytic_data_6
        g_nonzero_tau hτ1 (fun α => by have := additive_combinatorics_sieve.Field.field_galois_approximation.disagreement_bound_from_two_approximations w (hE P hP) h_k_exists_3 α; linarith)
      have h_log_nonneg_29 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := cubic_quartic_inequality hS g_nonzero_tau le_rfl h_log_nonneg_29 (htP P hP).2.2.1
      have hκ : 0 ≤ sqrt_three_tau_power_plus_tau_h (5 * delta_i S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.omega_is_good.cone_module_from_family P n (a P) (E P)) (w.omega_is_good.cone_module_from_family P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.omega_is_good.cone_module_from_family P n (a P) (E P)) (w.omega_is_good.cone_module_from_family P n (a P) E')
            ≤ 4 * S * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (5 * delta_i S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * sqrt_three_tau_power_plus_tau_h (5 * delta_i S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have hq' : dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      have h4 : dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E') ≤ g P + S⁻¹ ^ 2 + S⁻¹ ^ 4 :=
        (dist_triangle _ (w.omega_is_good.cone_module_from_family P n (a P) (E P)) _).trans (add_le_add hq' h3)
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : p_adic_norm_formula (((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal).is_rat_of) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← h_main_bound_2, (preserves_and_field_galois_approximation w (hIn hP) _).2]
        exact (hyr.range.ball_bounds w.W.mass).1
      have hn2 := h_red P hP E' proper_analytic_data_6
      have h5 := dist_le_norm_sum (((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal).is_rat_of) (w.omega_is_good.cone_module_from_family P n (a P) E')
      have reduction_coordinate_height_dichotomy : dist (((w.truncated_composition_in_kernel P y).is_rat_trunc A.toNNReal).is_rat_of) (w.omega_is_good.cone_module_from_family P n (a P) E') ≤
          A + (e * (1 + 1 / S) + 1 / S) + ν := h5.trans (add_le_add hn1 hn2)
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end additive_combinatorics_sieve.Field.field_galois_approximation
