module
public import Proofs.derivations_transcendence_basis
public import Proofs.dual_derivations
public import Proofs.derivation_kernel_uniqueness

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis

open Module

variable {K : Type} [Field K] [CharZero K]

theorem finitely_generated_implies_transcendence_basis_exists_derivations_transcendence_basis (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset height_one_spectrum_of_maximal).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

theorem derivation_vanishes_on_base_derivations_transcendence_basis (d : Derivation ℚ K K) {x : K} (hx : x ∈ (⊥ : IntermediateField ℚ K)) :
    d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {n : ℕ} (g : Fin n → K) (D : Fin n → Derivation ℚ K K) (x : K) :
    (∑ i, g i • D i) x = ∑ i, g i * D i x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem derivation_basis_from_transcendence_basis {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, hD, Finset.sum_ite_eq'] using h
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have house_zero_eq_zero_house_function_and_theta_polynomials : d - ∑ i, d (T i) • D i = 0 := by
      refine bounded_height_framework.V.derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · rw [Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, derivation_vanishes_on_base_derivations_transcendence_basis d hx]
        simp [derivation_vanishes_on_base_derivations_transcendence_basis _ hx]
      · rw [Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
        simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_submodule_as_span⟩

theorem derivation_module_result : dual_derivations_existence := by
  intro K _ _ hK
  obtain ⟨n, T, hT⟩ := finitely_generated_implies_transcendence_basis_exists_derivations_transcendence_basis hK
  obtain ⟨b⟩ := derivation_basis_from_transcendence_basis hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

end bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis
