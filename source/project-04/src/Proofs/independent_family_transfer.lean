import Proofs.product_nonvanishing_ratio

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace local_biholomorphism_and_approximability
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : structure_with_polynomial_data X n} {J : X → ℂ}

theorem indep_of_opaque_property (sh : covering_basic_properties) (hU : U.connected_branch_chart) : U.Indep (fun i x => U.p x i) fun _ => 1 := by
  intro Q hQ
  obtain ⟨ξ, hξ⟩ := nonzero_polynomial_has_nonzero_point (mul_ne_zero hU.1.1 hQ)
  rw [map_mul] at hξ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hcard := (sh n X U hU.1).2.1
  have hpos : 0 < (U.fiber_of_p ξ).ncard := by
    rw [hcard ξ (left_ne_zero_of_mul hξ), ← hcard _ (hU.1.2.1 x₀ hx₀)]
    exact (ncard_pos (hU.1.2.2.2 _)).2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hp⟩ := nonempty_of_ncard_ne_zero hpos.ne'
  refine ⟨x, hx, one_ne_zero, ?_⟩
  simp only [div_one]
  exact (show U.p x = ξ from hp) ▸ right_ne_zero_of_mul hξ

theorem relation_transfer_same_p (h : U.graded_automorphism V J) (hp : V.p = U.p) : U.graded_automorphism V 1 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, regular_constant_function 1, fun _ _ => one_ne_zero, fun O σ hσ ξ hξ _ => ?_⟩
  have : V.p ∘ σ =ᶠ[𝓝 ξ] id := by
    filter_upwards [hσ.1.mem_nhds hξ] with ζ hζ
    rw [hp]
    exact (hσ.2.2 ζ hζ).2
  rw [this.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

end local_biholomorphism_and_approximability

theorem prop_implies_five_hypotheses : modular_axioms_implies_local_chart_refinement := by
  intro k sh deg_lex_monomial_order al pa n X _ U g hU hg g₀
  refine ⟨?_, fun f h hf hh hi => ?_⟩
  · obtain ⟨V, J, hV, hp, kernel_nonzero⟩ := local_biholomorphism_and_approximability.ratio_construction_on_open_set k.complex_analytic_subalgebra_discriminant_fiber_algebra sh deg_lex_monomial_order al pa hU hg g₀
      (fun i => by simpa only [MvPolynomial.eval_X] using mvpoly_eval_preserves_differentiability (U := U) (MvPolynomial.X i))
      (regular_constant_function 1) (local_biholomorphism_and_approximability.indep_of_opaque_property sh hU)
    have hp' : V.p = U.p := by simpa only [div_one] using hp
    exact ⟨V, local_biholomorphism_and_approximability.relation_transfer_same_p hV hp', hp', fun x hx => (kernel_nonzero x hx).1⟩
  · obtain ⟨V, J, hV, hp, kernel_nonzero⟩ := local_biholomorphism_and_approximability.ratio_construction_on_open_set k.complex_analytic_subalgebra_discriminant_fiber_algebra sh deg_lex_monomial_order al pa hU hg g₀ hf hh hi
    exact ⟨V, J, hV, fun x hx => ⟨(kernel_nonzero x hx).1, (kernel_nonzero x hx).2, fun i => by rw [hp]⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
