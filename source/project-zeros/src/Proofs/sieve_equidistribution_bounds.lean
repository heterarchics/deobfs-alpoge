module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.sieve_measure_decay_bounds
public import Proofs.approximation_sieve_threshold
public import Proofs.tower_shift_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.coboundary_entropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem algebraic_inequality_bound_sieve_equidistribution_uniqueness {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have h_bound_65 : 1 ≤ P * t := by nlinarith
  have imaginary_part_inequality : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ h_bound_65
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have height_of_pair_u_one : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ height_of_pair_u_one]
    nlinarith
  have opaque_X_property_from_group_data : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt opaque_X_property_from_group_data
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left imaginary_part_inequality ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one height_of_finite_family_nonneg]
    linarith
  have reduction_coordinate_height_dichotomy : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem main_inequality_k_points (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
        dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
            kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
          ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := sieve_measure_decay_bounds.small_Y_bound hS (2 * c₁ + 4)
  obtain ⟨c₃, height_bound_witness⟩ := sieve_measure_decay_bounds.main_approximation_existence_sieve_measure_decay_bounds hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_omega_bound_2
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_omega_bound_2
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, stabilizer_shifted_pair_3, hd⟩ :=
    height_bound_witness c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_omega_bound_2
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hB' : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_omega_bound_2).1
  have hV : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := Q) (N := N)) _ h_omega_bound_2
  set a := (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) with a_def
  have ha : a.step_mean = 0 := (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).mean _ hV
  have bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_coloring (shifted_pair B' Z) a := by
    refine ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    show zmod_shift_add (B' ω) (Z ω) = zmod_shift_add (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z = preserves_truncation Z (a ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
    unfold step_intersection
    rw [approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B' Z h_omega_bound_2]
    show preserves_truncation Z (a ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') = _
    rw [one_smul]
  have h_norm_bound_13 := (spectral_character_approximation.jacobian_chart_compatibility_lifting.distance_bound_with_tower_shift w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha bilinear_form_add_left_pointwise_product_bilinear_shift ha₂ stabilizer_shifted_pair_3 hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H B' ≤ sc.T ^ 2 := by
    rw [entropy_eq_log_card_uniform hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_exp_bound_35 : Real.sqrt (entropy_decomposition_determinant.probabilistic_independence_bounds.H B') ≤ sc.T :=
    calc Real.sqrt (entropy_decomposition_determinant.probabilistic_independence_bounds.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine h_norm_bound_13.trans ?_
  have house_pow_le_pow_house : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [house_pow_le_pow_house]
  exact algebraic_inequality_bound_sieve_equidistribution_uniqueness hT (one_le_pow₀ analytic_approx) (Real.sqrt_nonneg _) h_exp_bound_35

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness
