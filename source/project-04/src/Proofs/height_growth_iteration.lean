import Proofs.lift_construction_height

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial V.algebraic_independence_bounding main_multivariable_approximation transcendence_height_bounds_2 lift_construction

theorem swap_zero_linear_maps : lift_construction := by
  intro intro_hypothesis_2 hPG h_intro_var_42 G h_meromorphic_entries g M E hMg hE F _ _ σ θ hθ y hy p_j_eq_two_false
  rcases height_bound_or_field_extension_dichotomy intro_hypothesis_2 h_meromorphic_entries hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, h_weight_bounded, h_dichotomy_right, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, h_dichotomy_right⟩ := h_dichotomy_right
  let h_convergence_2 : k := ⟨σ θ, hk⟩
  have h_forall_i_4 : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ nonvanishing_solution_set_algebraic_independence_derivations_3 (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (dehomogenize_algebraic_independence_derivations_3 h_convergence_2 P) (dehomogenize_preserves_homogeneity h_convergence_2 ha.1) (by rw [aeval_dehomogenize_commutes]; exact h_dichotomy_right P hP)
    rw [aeval_dehomogenize_commutes] at h1
    exact h1
  refine hgen ?_
  rcases p_j_eq_two_false with cone_hypothesis | ⟨s, a, h, group_convolution_form, complex_sign_to_zmod2, h_house_bound_4⟩
  · exact h_intro_var_42 k (M + 1) _ η b cone_hypothesis h_weight_bounded h_forall_i_4
  · refine hPG k (M + 1) _ {x | extend_eval_to_K (σ θ) x h = 0} η b a (dehomogenize_algebraic_independence_derivations_3 h_convergence_2 h) h_house_bound_4 h_weight_bounded h_forall_i_4
      (dehomogenize_preserves_homogeneity h_convergence_2 group_convolution_form.1) (fun x hx => by rw [aeval_dehomogenize_commutes]; exact hx) fun h0 => complex_sign_to_zmod2 ?_
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a (dehomogenize_algebraic_independence_derivations_3 h_convergence_2 h) (dehomogenize_preserves_homogeneity h_convergence_2 group_convolution_form.1) h0
    rw [aeval_dehomogenize_commutes] at h1
    refine (map_eq_zero σ).mp ((ring_hom_commutes_aeval_lift_construction σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end bounded_height_framework.algebraic_independence_derivations
