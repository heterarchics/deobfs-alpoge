module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace rational_pair_aeval

theorem aevalAeval_eq_evalEval {F : Type} [Field F] [CharZero F] (g : lie_adjoint_and_bilinear_forms) (z : ℚ × ℚ) :
    aevalAeval (z.1 : F) (z.2 : F) g = (ev g z : F) := by
  have h : aevalAeval (R := ℚ) (z.1 : F) (z.2 : F) =
      (Algebra.ofId ℚ F).comp (aevalAeval (R := ℚ) z.1 z.2) := by
    apply (aevalAevalEquiv ℚ F).symm.injective
    simp
  rw [h, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval, Algebra.ofId_apply, eq_ratCast]
  rfl

theorem cube_root_exists_number_field (c : ℚ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (γ : F), γ ^ 3 = (c : F) := by
  let F := (X ^ 3 - C c : ℚ[X]).SplittingField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have total_coeff_degree : (X ^ 3 - C c : ℚ[X]).degree = 3 := by
    rw [degree_X_pow_sub_C (by norm_num)]; rfl
  have homogeneous_submodule_as_span := SplittingField.splits (X ^ 3 - C c : ℚ[X])
  obtain ⟨γ, hγ⟩ := homogeneous_submodule_as_span.exists_eval_eq_zero (by rw [degree_map, total_coeff_degree]; norm_num)
  refine ⟨F, inferInstance, ⟨⟩, γ, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hγ
  rw [hγ, eq_ratCast]

theorem aeval_sub_const_eq_sub {A : Type} [Field A] [CharZero A] (x y : A) (f : lie_adjoint_and_bilinear_forms) (a : ℚ) :
    aevalAeval x y (f - C (C a)) = aevalAeval x y f - a := by
  rw [map_sub, aevalAeval_C, aeval_C, eq_ratCast]

end rational_pair_aeval

open rational_pair_aeval in
theorem second_hypotheses_bundle : rational_pair_aeval := by
  intro hL hT hC hI f a b hm hd hab hga hgb
  obtain ⟨hsa, A₁, A₂, hA₁, hA₂, Ω, _, _, x, ρ, hfx, pred_trace⟩ := hga
  obtain ⟨quadratic_form_bound_by_rank, B, B', hB, -, Ω', _, _, x', ρ', -, h_trace_eq_rank⟩ := hgb
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact h_trace_eq_rank (by rw [map_zero, div_zero]; exact isAlgebraic_zero)
  have hG : ∀ e : ℚ, f - C (C e) ≠ 0 := by
    intro e h
    rw [sub_eq_zero] at h
    rw [h, natDegree_C] at hd
    omega
  have h_eval_ne_zero_2 : aevalAeval x ρ (f - C (C b)) ≠ 0 := by
    rw [aeval_sub_const_eq_sub, hfx, sub_ne_zero]
    exact_mod_cast hab
  obtain ⟨K, _, _, P, s, htop, hfin, hs, huniv⟩ := hC f a b hm hd hab hsa
  have hind := hI K Ω P x ρ (B * (f - C (C a))) (A₂ * (f - C (C b))) (A₁ * (f - C (C b)))
    (mul_ne_zero hB0 (hG a)) (by rw [map_mul, aeval_sub_const_eq_sub, hfx, sub_self, mul_zero])
    (by rwa [map_mul, map_mul, mul_div_mul_right _ _ h_eval_ne_zero_2])
  have hU := hind.ne_zero 0
  have hW : P.over_of_apply (A₁ * (f - C (C b))) ≠ 0 := fun h => hU (by simp [h])
  simp only [Matrix.cons_val_zero] at hU
  simp only [integral_data.over_of_apply, map_mul, aeval_sub_const_eq_sub] at hU hW hind
  have hBK := left_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have haK := right_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have hAK := left_ne_zero_of_mul hW
  have h_derivative_bound_3 := right_ne_zero_of_mul hW
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply haK
    rw [integral_data.over_of_apply] at hs
    rw [← hs]
    ring
  have hs' : s⁻¹ ^ 3 * (P.over_of_apply f - a) = P.over_of_apply f - b := by
    rw [← hs]
    field_simp
  let φ : Fin 3 → K := ![P.over_of_apply (A₁ * A₁ * B) / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b)),
    P.over_of_apply (B * B * A₁) / ((P.over_of_apply f - b) ^ 2 * (P.over_of_apply f - a)),
    P.over_of_apply (A₁ * A₂ * B) / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b))]
  have h_ratio_in_oval : ![φ 1 / φ 0, φ 2 / φ 0] = ![aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
      (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)), aevalAeval P.x P.y A₂ *
      (aevalAeval P.x P.y f - b) / (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b))] := by
    have h1 : φ 1 / φ 0 = aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.over_of_apply (B * B * A₁) / ((P.over_of_apply f - b) ^ 2 * (P.over_of_apply f - a)) /
        (P.over_of_apply (A₁ * A₁ * B) / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b))) = _
      simp only [integral_data.over_of_apply, map_mul]
      field_simp
    have h2 : φ 2 / φ 0 = aevalAeval P.x P.y A₂ * (aevalAeval P.x P.y f - b) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.over_of_apply (A₁ * A₂ * B) / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b)) /
        (P.over_of_apply (A₁ * A₁ * B) / ((P.over_of_apply f - a) ^ 2 * (P.over_of_apply f - b))) = _
      simp only [integral_data.over_of_apply, map_mul]
      field_simp
    ext i
    fin_cases i
    exacts [h1, h2]
  have hreg : ∀ i O, height_bound_valuation_framework O → P.algebraic_dependence_pair O 3 (φ i) := by
    intro i O hO
    fin_cases i
    · exact hT K P s f A₁ A₁ B a b hfin hm hab hs hsa quadratic_form_bound_by_rank hA₁ hA₁ hB O hO
    · exact hT K P s⁻¹ f B B A₁ b a hfin hm hab.symm hs' quadratic_form_bound_by_rank hsa hB hB hA₁ O hO
    · exact hT K P s f A₁ A₂ B a b hfin hm hab hs hsa quadratic_form_bound_by_rank hA₁ hA₂ hB O hO
  obtain ⟨H, h_alg_indep_apply, hfinite⟩ := hL K P s 3 φ htop (h_ratio_in_oval ▸ hind) hreg
  refine ⟨H, h_alg_indep_apply, fun c hc => ?_⟩
  classical
  obtain ⟨F, _, _, γ, hγ⟩ := cube_root_exists_number_field c
  let t : ℚ × ℚ → ℚ := fun z =>
    if h : ∃ t : ℚ, c * t ^ 3 * (ev f z - b) = ev f z - a then h.choose else 0
  let g : ℚ × ℚ → Fin 3 → F := fun z => ![(z.1 : F), (z.2 : F), γ * (t z : F)]
  have hinj : Function.Injective g := by
    intro z w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  refine Set.Finite.of_finite_image ((hfinite F).subset ?_) hinj.injOn
  rintro _ ⟨z, ⟨h_coeff_degree_3, ht⟩, rfl⟩
  have hg0 : aevalAeval (R := ℚ) (g z 0) (g z 1) = aevalAeval (z.1 : F) (z.2 : F) := rfl
  refine ⟨fun R hR => huniv F (g z) ?_ R hR, ?_⟩
  · have h_height_pair_u_one : c * t z ^ 3 * (ev f z - b) = ev f z - a := by
      simp only [t]
      split_ifs
      exact ht.choose_spec
    have h2 : g z 2 = γ * (t z : F) := rfl
    rw [hg0, h2, aevalAeval_eq_evalEval, mul_pow, hγ]
    exact_mod_cast h_height_pair_u_one
  · rw [hg0, aevalAeval_eq_evalEval]
    exact_mod_cast h_coeff_degree_3

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
