module
public import Proofs.derivation_basis_jacobian
public import Proofs.dual_derivations
public import Proofs.derivation_kernel_uniqueness

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence

variable {K : Type} [Field K] [CharZero K]
open Module MvPolynomial

private theorem finitely_generated_implies_transcendence_basis_exists_derivations_transcendence_basis (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset height_one_spectrum_of_maximal).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

private theorem derivation_vanishes_on_base_derivations_transcendence_basis (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

private theorem derivation_basis_from_transcendence_basis {n : ℕ} {T : Fin n → K}
    (hT : IsTranscendenceBasis ℚ T) : Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [hD, Finset.sum_ite_eq'] using h
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have house_zero_eq_zero_house_function_and_theta_polynomials : d - ∑ i, d (T i) • D i = 0 := by
      refine bounded_height_framework.V.derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · simp [derivation_vanishes_on_base_derivations_transcendence_basis _ hx]
      · simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_submodule_as_span⟩

theorem fg_intermediate_field_implies_algebraic (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K := by
  obtain ⟨n, T, hT⟩ := finitely_generated_implies_transcendence_basis_exists_derivations_transcendence_basis hK
  obtain ⟨b⟩ := derivation_basis_from_transcendence_basis hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

theorem derivation_vanishes_on_algebraic_algebraic_independence_derivations_2 (D : Derivation ℚ K K) {a : K} (ha : IsAlgebraic ℚ a) :
    D a = 0 := by
  have hint := ha.isIntegral
  have h0 : Polynomial.aeval a (minpoly ℚ a) = 0 := minpoly.aeval ℚ a
  have hD := D.map_aeval (minpoly ℚ a) a
  rw [h0, map_zero, smul_eq_mul] at hD
  have kernel_nonzero := (minpoly.irreducible hint).separable.aeval_derivative_ne_zero h0
  exact (mul_eq_zero.mp hD.symm).resolve_left kernel_nonzero

theorem derivative_of_polys_vanishes {k : Type} [Field k] [NumberField k] [Algebra k K]
    (D : Derivation ℚ K K) (c : k) : D (algebraMap k K c) = 0 := by
  have hc : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  exact derivation_vanishes_on_algebraic_algebraic_independence_derivations_2 D (hc.algHom (algebraMap k K).toRatAlgHom)

private def kernel_of_derivation_is_intermediate_field_derivations_and_power_series_independence (k : Type) [Field k] [Algebra k K] (D : Derivation ℚ K K)
    (hk : ∀ c : k, D (algebraMap k K c) = 0) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' := hk
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivation_zero_on_generating_set_is_zero {k : Type} [Field k] [NumberField k] [Algebra k K]
    {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (D : Derivation ℚ K K) (hD : ∀ i, D (x i) = 0) : D = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤
      kernel_of_derivation_is_intermediate_field_derivations_and_power_series_independence k D (derivative_of_polys_vanishes D) :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hD i)
  rw [hx] at hle
  ext a
  exact hle (IntermediateField.mem_top (x := a))

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {k : Type} [Field k] [NumberField k] [Algebra k K] {σ : Type} [Fintype σ]
    (x : σ → K) (d : Derivation ℚ K K) (G : MvPolynomial σ k) :
    d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [derivative_of_polys_vanishes]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

end valuation_height_bounds_3.derivations_and_power_series_independence
