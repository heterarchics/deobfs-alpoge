module
public import Proofs.theta_series_integral_frame
public import Proofs.gaussian_norm_degree_bounds
public import Proofs.poly_root_norm_bound
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

private theorem aeval_eval_commute_gaussian_theta_transformations_2 {M : ℕ} (N : integral_frame_structure g M) (x : invertible_matrix_opens g)
    (q : MvPolynomial (extended_domain_as_option g) ℂ) :
    (MvPolynomial.aeval (fun i => ∑ b, (N.coeff i b : ℂ) • scaled_matrix_function (g := g) M b) q).1 x =
      MvPolynomial.eval (fun i => (N.four_point_cayley_matrix i).1 x) q := by
  have h := congrArg (fun φ : MvPolynomial (extended_domain_as_option g) ℂ →ₐ[ℂ] ℂ => φ q)
    (MvPolynomial.comp_aeval (R := ℂ) (fun i => ∑ b, (N.coeff i b : ℂ) • scaled_matrix_function (g := g) M b)
      (smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x))
  simp only [AlgHom.comp_apply] at h
  change smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x _ = _
  rw [h, MvPolynomial.aeval_eq_eval₂Hom]
  rfl

theorem integral_frame_structure.norm_bound_exists_gaussian_theta_transformations {M : ℕ} (N : integral_frame_structure g M) : ∃ C : ℝ,
    ∀ x : invertible_matrix_opens g, ‖fun a => (scaled_matrix_function M a).1 x‖ ≤ C * ‖fun i => (N.four_point_cayley_matrix i).1 x‖ := by
  have hC : ∀ a, ∃ C : ℝ, ∀ x : invertible_matrix_opens g, ‖(scaled_matrix_function M a).1 x‖ ≤ C * ‖fun i => (N.four_point_cayley_matrix i).1 x‖ := by
    intro a
    obtain ⟨m, Q, -, hQ, heq⟩ := N.integral a
    obtain ⟨C, hC⟩ := root_magnitude_bound_by_norm m Q hQ
    refine ⟨C, fun x => hC _ _ ?_⟩
    have h := congrArg (smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    simpa only [smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate, AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply,
      ← aeval_eval_commute_gaussian_theta_transformations_2 N x] using h
  choose C hC using hC
  refine ⟨∑ a, max (C a) 0, fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (hC a x).trans ?_
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (C a) 0)
    (fun b _ => le_max_right _ _) (Finset.mem_univ a))

private def polynomial_growth_bound_gaussian_theta_transformations_2 {M : ℕ} (N : integral_frame_structure g M) (F : localized_ring_gaussian_theta_transformations g) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D

private theorem one_le_one_plus_norm_gaussian_theta_transformations {ι : Type*} [Fintype ι] (w : ι → ℂ) : 1 ≤ 1 + ‖w‖ :=
  le_add_of_nonneg_right (norm_nonneg w)

private theorem growth_bound_monotone_exponent {M : ℕ} {N : integral_frame_structure g M} {F : localized_ring_gaussian_theta_transformations g} {C : ℝ} {D E : ℕ}
    (hC : 0 ≤ C) (hDE : D ≤ E) (h : ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D)
    (x : invertible_matrix_opens g) : ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ E :=
  (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_one_plus_norm_gaussian_theta_transformations _) hDE) hC)

private theorem polynomial_growth_bound_gaussian_theta_transformations_2.add {M : ℕ} {N : integral_frame_structure g M} {F G : localized_ring_gaussian_theta_transformations g}
    (hF : polynomial_growth_bound_gaussian_theta_transformations_2 N F) (hG : polynomial_growth_bound_gaussian_theta_transformations_2 N G) : polynomial_growth_bound_gaussian_theta_transformations_2 N (F + G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C + C', max D D', add_nonneg hC hC', fun x => ?_⟩
  calc ‖(F + G).1 x‖ ≤ ‖F.1 x‖ + ‖G.1 x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ max D D' + C' * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ max D D' :=
      add_le_add (growth_bound_monotone_exponent hC (le_max_left _ _) hF x) (growth_bound_monotone_exponent hC' (le_max_right _ _) hG x)
    _ = _ := by ring

private theorem polynomial_growth_bound_gaussian_theta_transformations_2.mul {M : ℕ} {N : integral_frame_structure g M} {F G : localized_ring_gaussian_theta_transformations g}
    (hF : polynomial_growth_bound_gaussian_theta_transformations_2 N F) (hG : polynomial_growth_bound_gaussian_theta_transformations_2 N G) : polynomial_growth_bound_gaussian_theta_transformations_2 N (F * G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun x => ?_⟩
  calc ‖(F * G).1 x‖ = ‖F.1 x‖ * ‖G.1 x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D) * (C' * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D') :=
      mul_le_mul (hF x) (hG x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem integrality_of_algebra_map {M : ℕ} (N : integral_frame_structure g M) (r : ℂ) :
    polynomial_growth_bound_gaussian_theta_transformations_2 N (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) r) :=
  ⟨‖r‖, 0, norm_nonneg r, fun x => by simp⟩

private theorem integrality_closed_under_finite_sum {M : ℕ} {N : integral_frame_structure g M} (s : Finset ℕ) (G : ℕ → localized_ring_gaussian_theta_transformations g)
    (hG : ∀ d ∈ s, polynomial_growth_bound_gaussian_theta_transformations_2 N (G d)) : polynomial_growth_bound_gaussian_theta_transformations_2 N (∑ d ∈ s, G d) := by
  induction s using Finset.induction_on with
  | empty => simpa using integrality_of_algebra_map N 0
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hG d (Finset.mem_insert_self d s)).add (ih fun e he => hG e (Finset.mem_insert_of_mem he))

theorem integral_frame_structure.polynomial_growth_bound_gaussian_theta_transformations_3 {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∀ (N : integral_frame_structure g M) (F : localized_ring_gaussian_theta_transformations g), F ∈ adjoin_theta_series_subalgebra g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D := by
  intro N F hF
  obtain ⟨C₁, hC₁⟩ := N.norm_bound_exists_gaussian_theta_transformations
  have group_convolution_form : ∀ (d : ℕ) (G : localized_ring_gaussian_theta_transformations g), G ∈ generated_subalgebra_closure g M → is_polynomial_of_degree d G → polynomial_growth_bound_gaussian_theta_transformations_2 N G := by
    intro d G hG h_log_height_bound_11
    obtain ⟨K, hK⟩ := norm_bound_from_family hL d G hG h_log_height_bound_11
    refine ⟨max K 0 * max C₁ 0 ^ d, d, by positivity, fun x => ?_⟩
    have hθ : ‖fun a => (scaled_matrix_function M a).1 x‖ ≤ max C₁ 0 * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) :=
      (hC₁ x).trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (le_max_right _ _))
    calc ‖G.1 x‖ ≤ K * ‖fun a => (scaled_matrix_function M a).1 x‖ ^ d := hK x
      _ ≤ max K 0 * ‖fun a => (scaled_matrix_function M a).1 x‖ ^ d := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (max C₁ 0 * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖)) ^ d := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hP : polynomial_growth_bound_gaussian_theta_transformations_2 N F := by
    refine Algebra.adjoin_induction (p := fun F _ => polynomial_growth_bound_gaussian_theta_transformations_2 N F) (fun G hG => ?_)
      (integrality_of_algebra_map N) (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ _ _ hF hG => hF.mul hG) hF
    obtain ⟨D, G', hG', rfl⟩ := existence_of_degree_bound_gaussian_theta_transformations g M G hG
    exact integrality_closed_under_finite_sum _ _ fun d _ => group_convolution_form d (G' d) (hG' d).1 (hG' d).2
  obtain ⟨C, D, -, hCD⟩ := hP
  exact ⟨C, D, hCD⟩

theorem integral_frame_structure.uniform_growth_bound_for_large_M (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : integral_frame_structure g M) (F : localized_ring_gaussian_theta_transformations g), F ∈ adjoin_theta_series_subalgebra g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M m_le_m_sq hM h4 N F hF => N.polynomial_growth_bound_gaussian_theta_transformations_3 (h_continuous_bound M m_le_m_sq hM h4) F hF⟩

end bounded_height_framework.gaussian_theta_transformations
