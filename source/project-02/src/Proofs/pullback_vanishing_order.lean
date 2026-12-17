import Proofs.vanishing_order_bump_functions

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core

section coprime_polynomial_existence

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : structure_with_polynomial_data X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma pullback_continuous_compose (hs : Continuous s) (h_unit_valuation : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').monodromy_around_circle f) : (U.pull π).monodromy_around_circle (f ∘ s) := by
  intro O σ hσ
  have threshold_bound_2 : (U.pull π').local_section O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [h_unit_valuation]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [h_unit_valuation]
      exact h₂
  exact hf O (s ∘ σ) threshold_bound_2

private lemma pull_back_preserves_vanishing_order (hs : Continuous s) (h_unit_valuation : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').bounded_function_subalgebra ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).bounded_function_subalgebra ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩ := hf
  refine ⟨pullback_continuous_compose hs h_unit_valuation non_splitting_chain, fun w hw => house_zero_eq_zero_house_function_and_theta_polynomials _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [h_unit_valuation]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (U.p (π w))) = Real.log (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (U.p (π' (s w))))
      rw [h_unit_valuation]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [h_unit_valuation]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma pull_back_preserves_vanishing_pointwise (hs : Continuous s) (h_unit_valuation : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').integral_element_at_point f (s y) μ) : (U.pull π).integral_element_at_point (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [h_unit_valuation]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [h_unit_valuation]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end coprime_polynomial_existence

private lemma vanishing_ideal_iff_eval_zero_analytic_approximation_and_vanishing {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem valuation_nonmembership_condition_holds : val_prop_16 := by
  intro hl frame_derivative_formula h_card_avoidance hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).lift_to_extended_index c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.finite_intermediate_fields j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have valid_branch_chart_2 : ∀ j, (U.pull (A.proj j)).valid_branch_chart := fun j =>
    (hl.cover n X (A.finite_intermediate_fields j) U (A.proj j) _ hU ((frame_derivative_formula X A j).2.1 n U)).1
  have infimum_related_value : ∀ j f, f ∈ (U.pull (A.proj j)).bounded_function_subalgebra ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).polynomial_growth_holomorphic f := by
    intro j f hf
    have h_generic := (hl.weakly_differentiable_of_norm_bounded n _ _ (valid_branch_chart_2 j)).2.2.2.2.2.2.1
    have h_cong_lift : (U.pull (A.proj j)).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span h_generic)
    exact ((hl.chart_growth_finiteness n _ _ (valid_branch_chart_2 j)).2 _ h_cong_lift).2.2.1 f (Or.inr hf)
  have h_lower_bound_10 : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (valid_branch_chart_2 j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (frame_derivative_formula X A j).2.2.2.2.2 i hij
    have h_unit_valuation : ∀ w, A.proj i (A.borel_step hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.borel_step hij w, ⟨?_, fun f hf h_homogeneous_in_set => hw.2 (f ∘ A.borel_step hij)
      (pull_back_preserves_vanishing_order hcov.continuous h_unit_valuation hf)
      (pull_back_preserves_vanishing_pointwise (y := Quotient.mk'' z) hcov.continuous h_unit_valuation h_homogeneous_in_set)⟩, ?_⟩
    · show A.proj i (A.borel_step hij w) ∈ U.Ω
      rw [h_unit_valuation]
      exact hw.1
    · show U.p (A.proj i (A.borel_step hij w)) = U.p (A.proj j w)
      rw [h_unit_valuation]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      h_card_avoidance n c μ (A.finite_intermediate_fields j) (U.pull (A.proj j)) (valid_branch_chart_2 j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.finite_intermediate_fields j) (U.pull (A.proj j)) g (valid_branch_chart_2 j) fun i => infimum_related_value j _ (hg i).1
    have h_sum_def : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [h_sum_def]
    refine ⟨hΔ, fun Q weighted_sum_def => hQ Q (vanishing_ideal_iff_eval_zero_analytic_approximation_and_vanishing.2 fun index_map_2 neg_varpi_le_xi => ?_)⟩
    rw [h_sum_def] at neg_varpi_le_xi
    exact neg_varpi_le_xi.2 Q weighted_sum_def
  obtain ⟨j₀, sieve_bound⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := sieve_bound
  have hinf : (S j₀).Infinite := by
    intro h_level_bound
    refine hfin ⟨j₀, (h_level_bound.biUnion fun ξ _ => (valid_branch_chart_2 j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have h_main_16 : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨h_lower_bound_10 j₀ ξ hξ, fun Q hQ => vanishing_ideal_iff_eval_zero_analytic_approximation_and_vanishing.1 hQ ξ hξ⟩
  obtain ⟨j, log_bound_2, j_eq_j_prime⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno h_main_16).and (eventually_ge_atTop j₀)).exists
  obtain ⟨h_factorization_11, r, g, hg, hbase⟩ :=
    h_card_avoidance n c μ (A.finite_intermediate_fields j) (U.pull (A.proj j)) (valid_branch_chart_2 j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := log_bound_2 r g (fun i => infimum_related_value j _ (hg i).1) fun ξ => by
    have h_set_eq_singleton : {w ∈ (U.pull (A.proj j)).fiber_of_p ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).lift_to_extended_index c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).fiber_of_p ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [h_set_eq_singleton]
    exact h_factorization_11 ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j j_eq_j_prime]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end bounded_height_framework.height_bound_conjectures_2.Core
