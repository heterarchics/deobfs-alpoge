module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_decomp_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.gaussian_theta_transformations Fintype
open scoped Nat

variable {g M : ℕ}

private lemma power_product_span_characterization {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    span_power B y n = Submodule.span B (Set.range (finsupp_single_sum y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [span_power, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [finsupp_single_sum]⟩
    | succ n ih =>
      rw [span_power, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (finsupp_single_sum y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (finsupp_single_sum y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (finsupp_single_sum y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [finsupp_single_sum, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact finsupp_single_sum_in_chart_scheme_span B y β

theorem finrank_bound_by_card_pow_n {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (span_power B y n) ≤ Fintype.card ι ^ n := by
  rw [power_product_span_characterization]
  have h := finrank_range_le_card (R := B) (finsupp_single_sum y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
