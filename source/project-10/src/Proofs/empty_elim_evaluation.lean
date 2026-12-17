module
public import Proofs.substitution_finite_cover

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core MvPolynomial

namespace bivariate_polynomial_evaluation
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem aeval_empty_elim_comp_eq_aeval (x : ι → S) : (mv_eval_with_integer_and_ring_vars Empty.elim x).comp (eval2_hom_substitution c) = mv_eval_with_integer_and_ring_vars c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, eval2_hom_substitution, mv_eval_with_integer_and_ring_vars, mv_eval_with_integer_and_ring_vars, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem aeval_empty_elim_rename_eq_aeval (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : mv_eval_with_integer_and_ring_vars Empty.elim x (eval2_hom_substitution c F) = mv_eval_with_integer_and_ring_vars c x F :=
  DFunLike.congr_fun (aeval_empty_elim_comp_eq_aeval c x) F

theorem eval_empty_elim_map_eq_eval (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_mod_p Empty.elim x Θ (a.map (eval2_hom_substitution c)) = eval_mod_p c x Θ a := by
  rw [eval_mod_p, Polynomial.eval₂_map, aeval_empty_elim_comp_eq_aeval, eval_mod_p]

theorem pderiv_inr_commutes_with_rename (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (eval2_hom_substitution c F) = eval2_hom_substitution c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [eval2_hom_substitution, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (eval2_hom_substitution c (X l)) = eval2_hom_substitution c (pderiv (.inr o) (X l)) := by
      rw [eval2_hom_substitution, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end bivariate_polynomial_evaluation
open bivariate_polynomial_evaluation

theorem substitution_preserves_evaluation_algebraic_height_bounds_5_2 : substitution_preserves_evaluation_algebraic_height_bounds_5_3 := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩, hdl, hW, slope_eq_lambda, hP⟩
  refine ⟨fun h S _ T Θ v hu hw boolean_component_weight => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold auxiliary_structure_system_frame.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, aeval_empty_elim_rename_eq_aeval]) (by rwa [← hW, eval_empty_elim_map_eq_eval])
      fun f => by rw [← hdl, aeval_empty_elim_rename_eq_aeval, ← (slope_eq_lambda f).1, eval_empty_elim_map_eq_eval, boolean_component_weight]
    simpa only [← hW, Polynomial.derivative_map, eval_empty_elim_map_eq_eval, ← fun f => (slope_eq_lambda f).1, ← fun f => (slope_eq_lambda f).2, ← hP,
      pderiv_inr_commutes_with_rename, aeval_empty_elim_rename_eq_aeval, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← reduction_coordinate_height_dichotomy, ← h7, ← z_sub_x_ne_zero] using this
  · exact ⟨by rw [← hdl, aeval_empty_elim_rename_eq_aeval], by rw [← hW, Polynomial.map_map, aeval_empty_elim_comp_eq_aeval],
      fun f => by rw [← (slope_eq_lambda f).2, Polynomial.map_map, aeval_empty_elim_comp_eq_aeval]⟩
  · rw [auxiliary_structure_system_frame.val, auxiliary_structure_system_frame.val, ← hdl, aeval_empty_elim_rename_eq_aeval, ← (slope_eq_lambda f).1, eval_empty_elim_map_eq_eval]

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
