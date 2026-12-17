import Proofs.ideal_eval_analytic_system
import Proofs.power_series_vanishing
import Proofs.coordinate_degree_height_bound
import Proofs.gauss_sum_lattice_scaling
import Proofs.null_map_norm_bound
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

private theorem bound_implies_nonzero {g M : ℕ} (h : def_factorial_power_bound g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) h).ne'

private theorem aeval_map_commute_matrix_quadratic_forms {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem vanishing_characterization_matrix_quadratic_forms_3 : vanishing_characterization_matrix_quadratic_forms_2 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds (bound_implies_nonzero hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [twisted_eval_symmetric_case hτ.1]
    exact mul_ne_zero (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, derivative_injectivity, proper, -⟩ := existence_system_sym2_domain hL h₄
    rw [← cone] at h ⊢
    exact X.span_source_in_set derivative_injectivity (proper χ hχ) h₀ h

theorem vanishing_coefficient_criterion_matrix_quadratic_forms_3 : vanishing_coefficient_criterion_matrix_quadratic_forms_2 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := existence_system_sym2_domain hL h₄
  rw [← cone]
  refine X.system_homogeneous_poly_coefficient_vanishing ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact auxiliary_height_bound_matrix_quadratic_forms_2 (bound_implies_nonzero hL) b

theorem field_embedding_factorization_matrix_quadratic_forms_3 : field_embedding_factorization_matrix_quadratic_forms_2 := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := bound_implies_nonzero hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := exp_two_over_M_sq_is_primitive_root hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, symmetric_approximation_existence, twist⟩ := gauss_sum_ratio_decomposition hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (vanishing_characterization_matrix_quadratic_forms_3 g M hL h₄ _).1 hy
  refine (vanishing_characterization_matrix_quadratic_forms_3 g M hL h₄ _).2 ⟨⟨σ ∘ χ, symmetric_approximation_existence χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (complexity_bound_B (degree_bound_matrix_quadratic_forms g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := field_embedding_preserves_poly_vanishing s (a := multivariate_power_series_matrix_quadratic_forms M (ζ ^ n)) (y := y)
    (n := degree_bound_matrix_quadratic_forms g M ^ 3 * complexity_bound_B (degree_bound_matrix_quadratic_forms g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (vanishing_coefficient_criterion_matrix_quadratic_forms_3 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (mv_power_series_map_commutes i _), aeval_map_commute_matrix_quadratic_forms, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (vanishing_coefficient_criterion_matrix_quadratic_forms_3 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, mv_power_series_map_commutes, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem computable_of_computable_args {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => degree_bound_matrix_quadratic_forms (g x) (M x) := by
  unfold degree_bound_matrix_quadratic_forms
  fun_prop

theorem computable_matrix_quadratic_forms_4 : Computable₂ degree_bound_matrix_quadratic_forms :=
  computable_of_computable_args Computable.fst Computable.snd

end matrix_quadratic_forms
