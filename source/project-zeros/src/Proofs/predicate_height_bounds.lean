module
public import Proofs.shear_matrix_equidistribution
import Proofs.rational_approximation_bounds_5
import Proofs.rational_approx_sum
import Proofs.rational_approximation_bounds_3
import Proofs.rational_approximation_projection
import Proofs.projection_norm_lipschitz
import Proofs.independent_rename_partition
import Proofs.independent_family_props
import Proofs.product_metric_approx
import Proofs.crt_and_log_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

structure parameter_constraints_predicate_height_bounds (S S₁ δ : ℝ) : Prop where
  s_lower_bound_2 : 100 ≤ S
  h_height_lower_bound_2 : 10 ^ 9 ≤ S₁
  s_one_le_s : S₁ ≤ S
  s1_pow_eight_le_s : S₁ ^ 8 ≤ S
  delta_lower_bound : 1 / S₁ ≤ δ
  delta_le_one_3 : δ ≤ 1
  leaf_x : ∃ ω : prime_weight_structure, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem predicate_monotone_upper_predicate_height_bounds {y : approximation_data_field_sieve_construction w Γ} {R R' D D' o o' : ℝ} (h : shift_invariance_bounds y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : shift_invariance_bounds y R' D' o' := by
  exact fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ (h X hX) hR hD ho

theorem predicate_preserved_under_map {f : Γ' → Γ} (hf : uniform_fiber_cardinality f) {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (preimage_2 f hf y) R D o := by
  exact fun X hX => h _ (composition_preserves_property_predicate_height_bounds hf X hX)

theorem predicate_smul_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : approximation_data_field_sieve_construction w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by have := hr.h_height_lower_bound_2; positivity) hr.delta_lower_bound
  have nonvanishing_log_representation : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
  have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.h_height_lower_bound_2]) 6) nonvanishing_log_representation
  refine ⟨c • r, (IsRat.smul w.f_prime_additive hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [normed_smul_metric_space.dist_smul_nnreal]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem predicate_compose_map_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : ∀ X : product_finite_type → Γ, uniform_random_variable X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : approximation_data_field_sieve_construction w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (perturbed_element_construction ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  have hS := hr.s_lower_bound_2
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_le_s := hr.s_one_le_s
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have hδ1 := hr.delta_le_one_3
  have nonvanishing_log_representation : 0 < Real.log S := Real.log_pos (by linarith)
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, theorem_aux, -⟩ := rational_approximation_of_family w.f_prime_additive one_point_weighted_sum_probabilistic_independence_bounds hσ h_delta_nonneg_3 hδ1 (hH X hX)
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_sigma_decomposition : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ h_delta_nonneg_3]
    have : 1 ≤ S₁ * δ := by
      have h_delta_g_le := hr.delta_lower_bound
      rw [div_le_iff₀ (by linarith)] at h_delta_g_le
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) h_delta_nonneg_3)).trans (by linarith)
  have log_nonneg_6 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  set upper_bound_nnreal := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_pos_product_3 : 0 ≤ upper_bound_nnreal := by positivity
  have h_rho_lattice_bound : ρ * upper_bound_nnreal ≤ 40 * S₁ ^ 4 := by
    have h1 : upper_bound_nnreal ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * upper_bound_nnreal ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 h_pos_product_3 (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have rho_le_iterate : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have ring_hom_row_transfer_2 : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have alg_dep_matroid_closure : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) h_s1_le_s 4
  have power_inequality_4 : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have h_s_le_bound : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.delta_lower_bound
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h_lambda_nonneg_2 : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have h_obtain_mid : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω ring_hom_row_transfer_2 hinv hδ1 (by linarith) (by nlinarith) h_obtain_mid
    (by nlinarith) h_lambda_nonneg_2 hr' (IsRat.smul w.f_prime_additive hs ρ)
  have log_five_le_four : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [log_five_le_four] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * upper_bound_nnreal = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * upper_bound_nnreal + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have l_ne_one : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have l_pos : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      rho_le_iterate.trans (le_mul_of_one_le_right (by positivity) l_ne_one)
    have hB : 10 ^ 4 * (R + ρ * upper_bound_nnreal + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have h_sq_le_pow4 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have orbit_separation_2 := mul_le_mul_of_nonneg_right hC l_pos
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * upper_bound_nnreal + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := normed_smul_metric_space.op_lipschitz r (ρ • s) (y.Y X) (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o))
    rw [normed_smul_metric_space.dist_smul_nnreal] at h1
    have h2 := mul_le_mul_of_nonneg_left theorem_aux h_delta_bound_3
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o))
    nlinarith

theorem predicate_push_bound [Nonempty Φ] {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) {y : approximation_data_field_sieve_construction w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) : shift_invariance_bounds (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_independent_rename Φ hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hind.symm⟩
  rw [push_y_evaluates_component y X U h_x_le_u]
  obtain ⟨r, hr', hd⟩ := h _ h_x_le_u
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  have hS := hr.s_lower_bound_2
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_le_s := hr.s_one_le_s
  have house_pow_le_pow_house : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.h_height_lower_bound_2]) (by norm_num)) hr.s1_pow_eight_le_s
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have hδ1 := hr.delta_le_one_3
  have h_basic_open : 1 ≤ S₁ * δ := by
    have h_delta_g_le := hr.delta_lower_bound
    rw [div_le_iff₀ (by linarith)] at h_delta_g_le
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have a_eta_eq : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ h_delta_nonneg_3]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have valuation_bound_submodule_2 : 0 < N := Nat.succ_pos _
  have norm_eq_a : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_factorial_bound : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_contradiction : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) h_s1_le_s) hr.delta_lower_bound
  obtain ⟨u, hu, hud, -⟩ := approximation_with_local_data w.f_prime_additive ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' valuation_bound_submodule_2 h_contradiction
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt norm_eq_a
  have h_sqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast valuation_bound_submodule_2)
  have h_vf_bound : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ h_sqrt_pos]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have l_ne_one : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have h_reduction_bound : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul h_factorial_bound (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have reduction_coordinate_height_dichotomy : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_reduction_bound (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) l_ne_one
    have := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy l_ne_one
    nlinarith
  · have h1 := field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds X r (y.Y (shifted_pair X U))
    have h2 := dist_triangle u (preserves_truncation X r) (preserves_truncation X (y.Y (shifted_pair X U)))
    linarith

theorem predicate_theta_transform_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (h_growth_2 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (scale_tower θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : height_increment_crt.main_hypothesis_bundle_main_sieve_estimate S S₁ δ := ⟨hr.h_height_lower_bound_2, hr.s1_pow_eight_le_s,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.h_height_lower_bound_2]) (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound, hr.delta_le_one_3, hr.leaf_x⟩
  intro X hX
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by have := hr.h_height_lower_bound_2; positivity) hr.delta_lower_bound
  have hS : 0 ≤ S := by linarith [hr.s_lower_bound_2]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.delta_lower_bound
    rw [div_le_iff₀ (by linarith [hr.h_height_lower_bound_2])] at h
    rw [div_le_div_iff₀ (by linarith [hr.h_height_lower_bound_2]) (by norm_num)]
    linarith
  have hA := height_increment_crt.tow_bound hro hη (by linarith [hr.delta_le_one_3]) hX (y.fix X hX) θ hθ hσ h_growth_2 hH (h X hX)
    (by linarith [hr.delta_le_one_3]) (by linarith)
  have h_delta_in_prime : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) h_delta_nonneg_3.le
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hA (by linarith [hr.delta_le_one_3]) le_rfl (by linarith)

theorem predicate_product_bound_predicate_height_bounds {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  exact product_metric_approximation.multi_sequence_approximation_bound hr.s_lower_bound_2 hr.h_height_lower_bound_2 hr.s_one_le_s hr.delta_lower_bound hr.delta_le_one_3 ω hΛ hN hR hD h

end One

section valuation_subring_residue_field

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem predicate_zmod_transform_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (injective_reindex ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : height_increment_crt.main_hypothesis_bundle_main_sieve_estimate S S₁ δ := ⟨hr.h_height_lower_bound_2, hr.s1_pow_eight_le_s,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.h_height_lower_bound_2]) (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound, hr.delta_le_one_3, hr.leaf_x⟩
  exact height_increment_crt.preservation_rho hro hr.delta_lower_bound ρ hρ q' hσ h_growth_2 hH hR hR' hD h

theorem predicate_zmod_theta_transform_bound {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (push_product_fst_snd θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : height_increment_crt.main_hypothesis_bundle_main_sieve_estimate S S₁ δ := ⟨hr.h_height_lower_bound_2, hr.s1_pow_eight_le_s,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.h_height_lower_bound_2]) (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound, hr.delta_le_one_3, hr.leaf_x⟩
  exact height_increment_crt.preservation_theta hro hr.delta_lower_bound θ hθ q' hσ h_growth_2 hH hR hR' hD h

end valuation_subring_residue_field

end matrix_word_data

end spectral_character_approximation
