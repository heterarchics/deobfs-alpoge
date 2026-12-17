module
public import Proofs.spectral_frame_parameters
import Proofs.additive_combination_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace supremum_norm_inequality

theorem supremum_inequality_rho {A : matroid_structure_entropy_decomposition_determinant_3} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    norm_from_origin (y ⊞₂ ρ • x) * norm_from_origin x - ρ * norm_from_origin x ^ 2 ≤ inner_product_form y x + norm_from_origin y ^ 2 / (2 * ρ) := by
  have hN2 : norm_from_origin (y ⊞₂ ρ • x) ^ 2 = norm_from_origin y ^ 2 + (ρ : ℝ) ^ 2 * norm_from_origin x ^ 2 + 2 * ρ * inner_product_form y x := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; ring
  have hq : norm_from_origin (y ⊞₂ ρ • x) * norm_from_origin x - ρ * norm_from_origin x ^ 2 - inner_product_form y x ≤ norm_from_origin y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (norm_from_origin (y ⊞₂ ρ • x) - ρ * norm_from_origin x)]
  linarith

end supremum_norm_inequality

open supremum_norm_inequality

theorem main_sieve_bound_existence : ∃ C : ℝ, 0 < C ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve) (y x : w.A.M.F) (R D o Hx Rx polarization_compatibility_structure T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.step_mean = 0 → w.approximation_sequence y R D o → field_surj_onto w.A x →
    norm_from_origin x ^ 2 ≤ Hx → w.approximation_sequence (ρ • x) Rx polarization_compatibility_structure (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ polarization_compatibility_structure →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.apply_pl_b_to_v P y (t • x)) →
      w.approximation_sequence (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (inner_product_form y x + norm_from_origin y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + polarization_compatibility_structure +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx polarization_compatibility_structure T ρ t Qs γ hy0 hyA hx hxH h_28 hR hH h_config_exists hb_ne_zero hT h_o_nonneg h_eq_image hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have valuation_subring_integral : 0 < T := by linarith
  have rho_cont_diff : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_delta_bound_3 : (0 : ℝ) < ρ := by linarith
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.step_mean = 0 := by rw [← hxe]; exact (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx₀).1
  have hnx : norm_from_origin x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have obtain_extra_2 : w.d.D w₁ ≤ D := h₁.ht
  let ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A :=
    ⟨Qs, fun P => (w.A.pl P).base_point (t • x), fun P => ((w.A.pl P).g_lipschitz_and_bilinear_bound (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, boolean_component_weight, h_forall_k_j, hν⟩ := rational_approximation_pair w h₁ hp0 h_28 hδ hδ1 hR h_config_exists rfl rfl
  have nu_lt_one := hν ν
  simp only [map_decomposition_field_galois_approximation] at nu_lt_one
  have pair_fst_arg : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [pair_fst_arg] at nu_lt_one
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have h_val_ideal : ∀ z : w.A.M.F, z.step_mean = 0 → z.is_rat_of = z := fun z hz => by
    rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, hz, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  have h_step_mean_zero_17 : (t • x).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx0, mul_zero]
  have norm_proj_bound : (y ⊞₂ ρ • x).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have l_pos : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have height_one_spectrum_of_maximal : weighted_log_distance ν = L * (t * norm_from_origin x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).base_point (t • x)) filtration_data_field_galois_approximation.o = L * (t * norm_from_origin x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).dist_projection_to_origin_eq_norm, h_val_ideal _ h_step_mean_zero_17, norm_smul_nnreal]
  have hts' : weighted_log_distance ν ≤ L * t * Real.sqrt Hx := by
    rw [height_one_spectrum_of_maximal, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg l_pos height_of_finite_family_nonneg)
  have h_le_length : 0 ≤ weighted_log_distance ν := lipschitz_constant_nonneg ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ field_element_sum ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).base_point (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have sieve_nonzero_cond : field_element_sum ν (y ⊞₂ ρ • x) - field_element_sum ν (ρ • x) ≤
      t * L * (inner_product_form y x + norm_from_origin y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).base_point (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).base_point (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have nonvanishing_log_representation : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ nonvanishing_log_representation
    have bound_monotone_exponent := (le_abs_self _).trans ((w.A.pl P).bilinear_form_bounded_by_norm_times_distance (y ⊞₂ ρ • x) ((w.A.pl P).base_point (t • x)))
    rw [(w.A.pl P).dist_projection_to_origin_eq_norm, h_val_ideal _ norm_proj_bound, h_val_ideal _ h_step_mean_zero_17, norm_smul_nnreal] at bound_monotone_exponent
    have hlo := ((w.A.pl P).inner_product_and_distance_inequality (ρ • x) (t • x)).1
    rw [h_val_ideal _ hp0, h_val_ideal _ h_step_mean_zero_17, smul_invariant_dist, norm_sq_eq_sq_norm] at hlo
    have hk' := mul_le_mul_of_nonneg_left (supremum_inequality_rho y x h_delta_bound_3) height_of_finite_family_nonneg
    have e1 : (t : ℝ) * (norm_from_origin (y ⊞₂ ρ • x) * norm_from_origin x - ρ * norm_from_origin x ^ 2) =
        norm_from_origin (y ⊞₂ ρ • x) * (t * norm_from_origin x) - ρ * t * norm_from_origin x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (lipschitz_bound_on_w_function ν w₁ y)).1
  have h_val_le_r : dist w₁ y * weighted_log_distance ν ≤ o * weighted_log_distance ν := mul_le_mul_of_nonneg_right hd₁ h_le_length
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := op_lipschitz w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have h_mul_self_sqrt := (abs_le.mp (lipschitz_bound_on_w_function ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * weighted_log_distance ν ≤ (o + 1 / T) * weighted_log_distance ν :=
    mul_le_mul_of_nonneg_right hdist h_le_length
  have h_mul_le_25 := mul_le_mul_of_nonneg_right hE h_le_length
  have h_sum_bound_3 : (2 * o + 2 * (1 / T)) * weighted_log_distance ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * weighted_log_distance ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' h_le_length (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have eval_rename_sum_inr_eq_aeval_map : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have bounded_rational_projection_from_linear_map : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * weighted_log_distance ν =
      o * weighted_log_distance ν + (o + 1 / T) * weighted_log_distance ν + 1 / T * weighted_log_distance ν := by ring
  refine ⟨v, ⟨boolean_component_weight.fin, boolean_component_weight.mean, boolean_component_weight.range, ?_⟩, hdist⟩
  linarith only [nu_lt_one, obtain_extra_2, hw₁, h_val_le_r, h_mul_self_sqrt, hvv', h_mul_le_25, hby, sieve_nonzero_cond, h_sum_bound_3, e2]

end spectral_character_approximation
