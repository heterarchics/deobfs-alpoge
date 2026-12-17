import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_approximation

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem inverse_unit_in_M {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem adjoin_shift_by_element {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem approximation_in_valuation_subrings (h_open_prop : dedekind_valuation_properties) (hPa : cone_module_product_expansion) (D : Subalgebra F K) (hD : dedekind_fraction_ring_structure D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.is_dedekind_domain
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (h_open_prop K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end valuation_subring_approximation

theorem valuation_subring_approximation : prop_f_field_extension_valuation := by
  classical
  intro intro_hyp hPl h_open_prop hPa hCA M Γ Q A ψ hA hψ
  have h_prob : transcendental_extension_field_extension_valuation M.F M.K := M.function.1
  have h_psi_injective_2 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have psi_zero_eq : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := intro_hyp M.F M.K h_prob ψ⁻¹ h_psi_injective_2
  have hfin := (hPl M.F M.K h_prob).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.adjoin_subalgebra
    obtain ⟨hD, -, h_theta_diff⟩ := hCA M ch hch
    have h_frobenius : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, nat_degree_eq_d, hf⟩ := valuation_subring_approximation.approximation_in_valuation_subrings h_open_prop hPa _ hD h_frobenius.toFinset (fun _ => b) ψ psi_zero_eq
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact valuation_subring_approximation.adjoin_shift_by_element P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (valuation_subring_approximation.inverse_unit_in_M hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact valuation_subring_approximation.inverse_unit_in_M hP.2.2)
    obtain ⟨a', ha', bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := (h_theta_diff f).1 nat_degree_eq_d
    refine ⟨a', ha', a' • f, hle bilinear_form_add_left_pointwise_product_bilinear_shift, fun P hP h_sigma_4 psi_not_in_p => ?_⟩
    have h_weighted_homog_sum : P ∈ h_frobenius.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, h_sigma_4, psi_not_in_p⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P h_weighted_homog_sum)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, h_b_le_e, hb⟩ := valuation_subring_approximation.approximation_in_valuation_subrings h_open_prop hPa _ hcov.1 hfin.toFinset ap ψ psi_zero_eq
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (valuation_subring_approximation.inverse_unit_in_M hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with h_sigma_4
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (h_sigma_4 hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact valuation_subring_approximation.inverse_unit_in_M hP.2)
    refine ⟨b, h_b_le_e, fun P hP h_sigma_4 psi_not_in_p => ?_, fun P hP h_sigma_4 psi_not_in_p => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, psi_not_in_p⟩)
      simpa [ap, h_sigma_4] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, psi_not_in_p⟩)
      simpa [ap, h_sigma_4] using h

end bounded_height_framework.smooth_proper_integral_curve
