import Proofs.theta_series_lattice_shift
import Proofs.computable_vanishing_characterization

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private theorem aeval_map_commute_matrix_quadratic_forms {L σ ι : Type} [CommRing L] (i : K →+* L) (a : ι → MvPowerSeries σ K)
    (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem coprime_exponent_condition (hM : M ≠ 0) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) :
    n.Coprime M :=
  have prim := exp_two_over_M_sq_is_primitive_root hM
  (Nat.coprime_pow_right_iff two_pos _ _).1 ((prim.pow_iff_coprime (by positivity) n).1
    (hs ▸ ((hi ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective))

theorem existence_of_w_condition (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2))
    (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : symmetric_positive_definite_imaginary Ω) {y : derivation_rank_kernel_structure g M → K} (hy : residue_pair_def i y (theta_series_zero_linear_term M Ω)) :
    ∃ W, symmetric_positive_definite_imaginary W ∧ residue_pair_def s y (evaluation_map_def M n W 0) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  obtain ⟨σ, ε, hε, symmetric_approximation_existence, twist, theta⟩ := dual_element_existence (g := g) hM h₄ (coprime_exponent_condition hM hi hs)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := hy
  have hy : i ∘ y ∈ special_point_set g M := ⟨Ω, h, κ⁻¹, inv_ne_zero infinite_place_coefficient_data, by rw [hκ, inv_smul_smul₀ infinite_place_coefficient_data]⟩
  suffices key : (fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c))) ∈ special_point_set g M by
    obtain ⟨W, hW, c, c₀, e⟩ := key
    refine ⟨W, hW, c⁻¹, inv_ne_zero c₀, funext fun b => ?_⟩
    have e' := congrFun e (σ b)
    simp only [Equiv.symm_apply_apply, inv_mul_eq_iff_eq_mul₀ (ε₀ b), Pi.smul_apply, smul_eq_mul] at e'
    rw [theta W 0 b hW, Pi.smul_apply, Function.comp, e', smul_eq_mul, mul_left_comm c⁻¹, inv_mul_cancel_left₀ c₀]
    rfl
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (vanishing_characterization_matrix_quadratic_forms_3 g M hL h₄ _).1 hy
  refine (vanishing_characterization_matrix_quadratic_forms_3 g M hL h₄ _).2 ⟨⟨σ ∘ χ, symmetric_approximation_existence χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (multivariable_power_series_bounds.complexity_bound_B (degree_bound_matrix_quadratic_forms g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := multivariable_power_series_bounds.field_embedding_preserves_poly_vanishing s (a := multivariate_power_series_matrix_quadratic_forms M ζ) (y := y)
    (n := degree_bound_matrix_quadratic_forms g M ^ 3 * multivariable_power_series_bounds.complexity_bound_B (degree_bound_matrix_quadratic_forms g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (vanishing_coefficient_criterion_matrix_quadratic_forms_3 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hi, ← funext (mv_power_series_map_commutes i _), aeval_map_commute_matrix_quadratic_forms, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (vanishing_coefficient_criterion_matrix_quadratic_forms_3 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, mv_power_series_map_commutes, hs, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

theorem primitive_root_coprime_mapping (hM : M ≠ 0) (i s : K →+* ℂ) (h : ∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) :
    ∃ (ζ : K) (n : ℕ), n.Coprime M ∧ i ζ = ex (2 / M ^ 2) ∧ s ζ = ex (2 / M ^ 2) ^ n := by
  obtain ⟨ζ, hζ⟩ := h
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := exp_two_over_M_sq_is_primitive_root hM
  obtain ⟨m, -, hm⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hm
  obtain ⟨n, -, hn⟩ := prim.eq_pow_of_pow_eq_one
    (((hm ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective).pow_eq_one
  exact ⟨_, n, coprime_exponent_condition hM hm hn.symm, hm, hn.symm⟩

end matrix_quadratic_forms
