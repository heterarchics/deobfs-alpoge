module
public import Proofs.theta_series_gaussian_expansion
public import Proofs.cyclotomic_integrality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

abbrev mv_poly_option_type (g M : ℕ) : Type := MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℚ

def option_degree_one (g M : ℕ) : Option (derivation_rank_kernel_structure g M) → ℕ := fun o => o.elim 0 fun _ => 1

def aeval_to_cyclotomic (g M : ℕ) : mv_poly_option_type g M →ₐ[ℚ] localized_ring_gaussian_theta_transformations g :=
  aeval fun o => o.elim (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)) (theta_series_with_characteristic M)

def aeval_to_complex {M : ℕ} (v : derivation_rank_kernel_structure g M → ℂ) : mv_poly_option_type g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (root_of_unity_exponential M) v

def restrict_j_th_algebra_hom {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : mv_poly_option_type (g' + 1) M →ₐ[ℚ] localized_ring_gaussian_theta_transformations g' :=
  aeval fun o => o.elim (algebraMap ℂ (localized_ring_gaussian_theta_transformations g') (root_of_unity_exponential M))
    fun a => if (a.1 j : ℕ) = 0 then theta_series_with_characteristic M (a.erase j) else 0

abbrev permutation_power_pair_type (g M : ℕ) : Type := Equiv.Perm (derivation_rank_kernel_structure g M) × (derivation_rank_kernel_structure g M → Fin (8 * M ^ 2))

def permutation_power_endomorphism {M : ℕ} (s : permutation_power_pair_type g M) : mv_poly_option_type g M →ₐ[ℚ] mv_poly_option_type g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem weighted_homogeneous_in_submodule (M : ℕ) (r : mv_poly_option_type g M) : aeval_to_cyclotomic g M r ∈ generated_subalgebra_closure g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (generated_subalgebra_closure g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [aeval_to_cyclotomic] using constant_in_lattice (g := g) M
    · simpa [aeval_to_cyclotomic] using eisenstein_series_in_lattice M a

private theorem aeval_bounded_and_lipschitz {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w ratio_le_sum_cross hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w ratio_le_sum_cross hw).1 (h₂ v w ratio_le_sum_cross hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w ratio_le_sum_cross hw).2 (h₂ v w ratio_le_sum_cross hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w ratio_le_sum_cross hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨h_matrix_identity, h_divides_2⟩ := h v w ratio_le_sum_cross hw
    have sup_tangent_det_pos := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul h_matrix_identity (hx v ratio_le_sum_cross) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul h_matrix_identity hd (norm_nonneg _) hK)
              (mul_le_mul h_divides_2 (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem vanishing_preserved_under_matrix_twist {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : mv_poly_option_type (g' + 1) M) (hr : restrict_j_th_algebra_hom M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : positive_definite_imaginary_bound c τ) : aeval_to_complex (partial_sum_with_zero_check M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := extend_invertible_matrix (hτ.matrix_minor_at_index j).1 1
  have hc : ((bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).restrictScalars ℚ).comp (restrict_j_th_algebra_hom M j) =
      aeval_to_complex (partial_sum_with_zero_check M j τ) := by
    unfold restrict_j_th_algebra_hom aeval_to_complex
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, partial_sum_with_zero_check]
      split_ifs
      · show (theta_series_with_characteristic M (a.erase j)).1 x = _
        rw [eval_of_single_coefficient, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem exponential_decay_of_twisted_evaluation (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : mv_poly_option_type (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (option_degree_one (g' + 1) M) d → restrict_j_th_algebra_hom M j r = 0 →
        ∃ C : ℝ, ∀ τ, positive_definite_imaginary_bound c τ →
          ‖aeval_to_complex (theta_series_zero_linear_term M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', total_coeff_degree⟩ := approximation_error_bound_gaussian_theta_transformations_3 g' hc
  obtain ⟨B₁, hB₁⟩ := uniform_boundedness_of_discrete_sum (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := uniform_boundedness_of_discrete_sum g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := total_coeff_degree M hM
  obtain ⟨K, L, -, hL, hKL⟩ := aeval_bounded_and_lipschitz (max B₁ B₀) (root_of_unity_exponential M) r
  refine ⟨L * (Fintype.card (derivation_rank_kernel_structure (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have ratio_le_sum_cross : ∀ a, ‖theta_series_zero_linear_term M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖partial_sum_with_zero_check M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold partial_sum_with_zero_check
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.matrix_minor_at_index j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have house_zero_eq_zero_house_function_and_theta_polynomials := vanishing_preserved_under_matrix_twist j r hr hτ
  have hsum : ∑ a, ‖theta_series_zero_linear_term M τ a - partial_sum_with_zero_check M j τ a‖ ≤
      Fintype.card (derivation_rank_kernel_structure (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : derivation_rank_kernel_structure (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ ratio_le_sum_cross hw).2
  change ‖aeval_to_complex (theta_series_zero_linear_term M τ) r - aeval_to_complex (partial_sum_with_zero_check M j τ) r‖ ≤ _ at h
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (derivation_rank_kernel_structure (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end bounded_height_framework_2.gaussian_theta_transformations
