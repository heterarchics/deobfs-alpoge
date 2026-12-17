module
public import Proofs.field_sieve_construction
public import Proofs.covering_contraction_bounds
public import Proofs.field_element_sum_def
public import Proofs.galois_covering_bound
public import Proofs.weighted_integral_bounds
public import Proofs.approx_homomorphism_bounds
public import Proofs.field_reduction_bounds
public import Proofs.projection_module_properties
public import Proofs.weighted_entropy_sections
public import Proofs.cone_evaluation_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L}

private theorem field_bound_nonneg {G : ℝ} (moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.supported_by_K_only * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans moller_column_decomposition w.card_D_le_bound)) (by linarith)

private theorem field_bound_upper {G : ℝ} (moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.supported_by_K_only * (√G + 1) ≤ 3000 * w.supported_by_K_only * G := by
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (by norm_num) (le_trans moller_column_decomposition w.card_D_le_bound)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb spec_map_comp_eq
  linarith

private theorem field_G_upper {G : ℝ} (moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.supported_by_K_only * G := by
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := le_trans moller_column_decomposition w.card_D_le_bound
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_local_map {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    (hc : w.supported_by_K_only ≤ sc.T) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {Δ : Type} [Fintype Δ] {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinite_place_coefficient_data : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * basis_repr_max_nat_abs (w.ext_galois_basis β) (infinite_place_coefficient_data c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) ⊞₂ gamma_condition w.W Z) (J.Y X ⊞₂ gamma_condition w.W Z) ≤ 50 * sc.e := by
  have hω : w.monotone_predicate_le sc.ω := J.omega_is_valid
  have hX' : proper_analytic_action_data (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) :=
    (Indep.apply_equiv_x hX hXZ fun c => Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis β) q (infinite_place_coefficient_data c))).1
  have hτ : 0 < sc.τ := sc.tau_positive
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ w.truncated_composition_in_kernel P (gamma_condition w.W Z))
        (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ w.truncated_composition_in_kernel P (gamma_condition w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω n₁ n₂)
      (by linarith [le_trans sc.degree_bound_under_map_over_morphism (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E, trunc_error_bound_2, h_indep_15, hE, h_k_exists_3⟩ := field_reduction_single w hX hXZ infinite_place_coefficient_data hκ hSp sc.n
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]
      push_cast
      have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      have h_diff_at_9 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_find_spec_3) moller_column_decomposition
      linarith only [h_find_spec_3, J.hat, h_diff_at_9]
    have span_eps_eq_span_h : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => inv_apply_2 (w.ext_galois_basis β) (X o)) := ⟨trunc_error_bound_2, by linarith⟩
    have exceptional_set_density : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o)))
        (fun o => inv_apply_2 (w.ext_galois_basis β) (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z) o)) := by
      refine ⟨(Indep.apply_equiv_x trunc_error_bound_2 h_indep_15 fun c => Equiv.addRight (w.gamma_existence_2 P sc.n (infinite_place_coefficient_data c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ exceptional_set_density
    have d₂ := h₂ _ span_eps_eq_span_h
    have hcone : w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂
        gamma_condition (w.A.res P) Z = w.omega_is_good.span_membership_set P sc.n a E ⊞₂ gamma_condition (w.A.res P) Z := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds]
      erw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun c => w.gamma_existence_2 P sc.n (infinite_place_coefficient_data c)) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) trunc_error_bound_2 h_indep_15
      simpa only [one_smul] using this
    rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
    calc dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ gamma_condition (w.A.res P) Z) (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ gamma_condition (w.A.res P) Z)
        ≤ dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ gamma_condition (w.A.res P) Z)
            (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ gamma_condition (w.A.res P) Z) +
          dist (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ gamma_condition (w.A.res P) Z)
            (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ gamma_condition (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.degree_bound_under_map_over_morphism (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have hF0 : (gamma_condition w.W Z).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound_2 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hsq he he1 (by rw [growth_lower_bound_2]; exact hH)
  rw [growth_lower_bound_2] at hFa
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (field_bound_nonneg w moller_column_decomposition hsq) (field_bound_upper w moller_column_decomposition hG) h_ae_nonsingular
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_two_constructions {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    (hc : w.supported_by_K_only ≤ sc.T) (J' : w.field_sieve_data sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : saturation_set → uniform_ball w.D q}
    {Y' : saturation_set → uniform_ball w.D q'} (hXY : proper_analytic_action_data (pair_height_add X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.monotone_predicate_le sc.ω := J.omega_is_valid
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have hX' : proper_analytic_action_data (w.elementary_row_map β X (w.twisted_module_map β Y')) :=
    (Indep.apply_equiv_x hX h_prob_indep fun c => Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis β) q (inv_apply_2 (w.ext_galois_basis β) c))).1
  have hτ : 0 < sc.τ := sc.tau_positive
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_res_eq_zero : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y'))) ⊞₂ w.truncated_composition_in_kernel P (J'.Y Y'))
        (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ w.truncated_composition_in_kernel P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₃ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names Y' hY
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.degree_bound_under_map_over_morphism (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
    have h_diff_at_9 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) h_find_spec_3) moller_column_decomposition
    obtain ⟨E, h_field_reduction, h_idempotent, hE, h_winding_integral, hsum⟩ := field_reduction_pair w (β := β) hXY hSp sc.n
    obtain ⟨trunc_error_bound_2, h_prob_bound_8, h_eisenstein_data⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_idempotent
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast; linarith only [h_find_spec_3, J.hat, h_diff_at_9]
    have h_ratio_bound_3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]; push_cast; linarith only [h_find_spec_3, J'.hat, h_diff_at_9]
    have h_eq_q : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ zero_character_bounded_denominator]; linarith
    have d₁ := h₁ (fun o => E o + h_field_reduction o)
      ⟨(Indep.apply_equiv_x h_prob_bound_8 h_eisenstein_data.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨trunc_error_bound_2, by linarith⟩
    have d₃ := h₃ h_field_reduction ⟨h_prob_bound_8, by linarith⟩
    have hcone : w.omega_is_good.span_membership_set P sc.n a (fun o => E o + h_field_reduction o) ⊞₂ w.omega_is_good.span_membership_set P sc.n a' h_field_reduction =
        w.omega_is_good.span_membership_set P sc.n a E ⊞₂ w.omega_is_good.span_membership_set P sc.n a' h_field_reduction := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      erw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_shift_invariance_cone_evaluation_decomposition (w.sys P h7) J.iterative_join J'.iterative_join 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_idempotent
      simpa using this
    calc dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y'))) ⊞₂ w.truncated_composition_in_kernel P (J'.Y Y'))
          (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ w.truncated_composition_in_kernel P (J'.Y Y'))
        ≤ dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (w.twisted_module_map β Y'))) ⊞₂ w.truncated_composition_in_kernel P (J'.Y Y'))
            (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + h_field_reduction o) ⊞₂ w.omega_is_good.span_membership_set P sc.n a' h_field_reduction) +
          dist (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + h_field_reduction o) ⊞₂ w.omega_is_good.span_membership_set P sc.n a' h_field_reduction)
            (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ w.truncated_composition_in_kernel P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.degree_bound_under_map_over_morphism (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have const_fn_bound : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc (J.approx _ hX') (J.approx X hX) (J'.valid_implies_well_formed Y' hY).step_mean
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (field_G_upper w moller_column_decomposition hG) h_ae_nonsingular
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_tau0 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    (hc : w.supported_by_K_only ≤ sc.T) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {Δ : Type} [Fintype Δ] {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinite_place_coefficient_data : Δ → 𝓞 L) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * basis_repr_max_nat_abs (w.ext_galois_basis β) (infinite_place_coefficient_data c) ≤ τ₀ * q) :
    dist (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) ⊞₂ gamma_condition w.W Z) (J.Y X ⊞₂ gamma_condition w.W Z) ≤
      50 * sc.e + 20 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.monotone_predicate_le sc.ω := J.omega_is_valid
  have hX' : proper_analytic_action_data (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) :=
    (Indep.apply_equiv_x hX hXZ fun c => Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis β) q (infinite_place_coefficient_data c))).1
  have hτ : 0 < sc.τ := sc.tau_positive
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.degree_bound_under_map_over_morphism (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tau_le_bound_2]
  have h_sqrt_nonneg : 0 ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hX'
    have hn₂ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J hX
    have hd : dist (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) ⊞₂ gamma_condition w.W Z) (J.Y X ⊞₂ gamma_condition w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change p_adic_norm_formula _ + p_adic_norm_formula _ ≤ _
      linarith
    have epsilon_minus_one_mem : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have h_binomial_expansion : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) epsilon_minus_one_mem
    have hs : √(sc.T / 4) ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [h_binomial_expansion, hε, hT])
    have h_matroid_closure : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_mul_le_16 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ w.truncated_composition_in_kernel P (gamma_condition w.W Z))
        (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ w.truncated_composition_in_kernel P (gamma_condition w.W Z)) ≤
          2 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω n₁ n₂)
      (by linarith [le_trans sc.degree_bound_under_map_over_morphism (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E, trunc_error_bound_2, h_indep_15, hE, h_k_exists_3⟩ := field_reduction_single w hX hXZ infinite_place_coefficient_data hκ hSp sc.n
    obtain ⟨E'', h_inclusion_matrix⟩ := w.v_mod_p_reduction hSp (n := sc.n) hX'
    have integrality_iff_real_cast : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast
      have h_find_spec_3 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      have h_diff_at_9 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) h_find_spec_3) moller_column_decomposition
      linarith only [h_find_spec_3, J.hat, h_diff_at_9]
    have h_remaining_20 : τ₀ * q / q = τ₀ := by field_simp
    rw [h_remaining_20] at h_k_exists_3
    have proper_analytic_data_6 : proper_analytic_action_data (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) :=
      (Indep.apply_equiv_x trunc_error_bound_2 h_indep_15 fun c => Equiv.addRight (w.gamma_existence_2 P sc.n (infinite_place_coefficient_data c))).1
    have d₁ := h₁ E'' ⟨h_inclusion_matrix.1, by linarith [h_inclusion_matrix.2]⟩
    have d₂ := h₂ E ⟨trunc_error_bound_2, by linarith⟩
    have hcone : w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂
        gamma_condition (w.A.res P) Z = w.omega_is_good.span_membership_set P sc.n a E ⊞₂ gamma_condition (w.A.res P) Z := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds]
      erw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun c => w.gamma_existence_2 P sc.n (infinite_place_coefficient_data c)) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) trunc_error_bound_2 h_indep_15
      simpa only [one_smul] using this
    have hp : probability_x (fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o)) ≠
        w.gamma_existence_2 P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o))
      have : probability_x (fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) ≤
          probability_x (fun o => E'' o ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) +
            probability_x (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o)) ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) :=
        modular_update_probability.measure_subadditivity_union (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_inclusion_matrix.2]
    have h_prob_bound_6 : probability_x (fun o => E'' o ≠ w.gamma_existence_2 P sc.n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := h_inclusion_matrix.2
    have h_log_decomposition : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_diag
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_13, mul_le_mul_of_nonneg_left log_witness_bound quadratic_form_real_part_nonnegativity]
    have log_nonneg_4 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o)))) ≤
        Real.binEntropy (probability_x fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) +
          (probability_x fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_bound_by_cardinality (modular_update_probability.loc_pair_fst_snd h_inclusion_matrix.1.1 proper_analytic_data_6.1 (fun a b => a - b)) 0
    have hp0 := modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 (fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0)
    have h_binomial_expansion : Real.binEntropy (probability_x fun o => E'' o - (E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_decomposition log_nonneg_4 (by linarith)
    have infimum_related_value : dist (w.omega_is_good.span_membership_set P sc.n a E'')
        (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o)))) ≤
        4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7]
      simp only [main_construction_data_additive_combinatorics_sieve.omega_is_good]
      erw [(w.core P).core_map_is_isometry.dist_eq]
      refine le_trans (additive_combinatorics_sieve.Cone.cone_lipschitz_bound (w.sys P h7) J.iterative_join (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        h_inclusion_matrix.1 proper_analytic_data_6) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
    calc dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ gamma_condition (w.A.res P) Z) (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ gamma_condition (w.A.res P) Z)
        ≤ dist (w.truncated_composition_in_kernel P (J.Y (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z))) ⊞₂ gamma_condition (w.A.res P) Z)
            (w.omega_is_good.span_membership_set P sc.n a E'' ⊞₂ gamma_condition (w.A.res P) Z) +
          dist (w.omega_is_good.span_membership_set P sc.n a E'' ⊞₂ gamma_condition (w.A.res P) Z)
            (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ gamma_condition (w.A.res P) Z) +
          dist (w.omega_is_good.span_membership_set P sc.n a (fun o => E o + w.gamma_existence_2 P sc.n (infinite_place_coefficient_data (Z o))) ⊞₂ gamma_condition (w.A.res P) Z)
            (w.truncated_composition_in_kernel P (J.Y X) ⊞₂ gamma_condition (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_) (le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add infimum_related_value le_rfl
          · rw [hcone]
            refine le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have hF0 : (gamma_condition w.W Z).step_mean = 0 := (w.W.F_d_vanishes (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound_2 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds hsq he he1 (by rw [growth_lower_bound_2]; exact hH)
  rw [growth_lower_bound_2] at hFa
  have key := w.approx_homomorphism_lipschitz_transfer sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (field_bound_nonneg w moller_column_decomposition hsq) (field_bound_upper w moller_column_decomposition hG) h_ae_nonsingular
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
