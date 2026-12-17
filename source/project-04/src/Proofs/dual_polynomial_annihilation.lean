import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace dual_polynomial_annihilation

open MvPolynomial
open Classical

def linear_map_preserves_reduction (ι : Type) [Fintype ι] : (ι → ℂ) →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)

lemma linear_form_to_mvpolynomial_eval {ι : Type} [Fintype ι] (w : ι → ℂ) : linear_map_preserves_reduction ι w = ∑ i, w i • X i := by
  simp [linear_map_preserves_reduction]

def submodule_x {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma homogeneous_poly_eval {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) :
    eval w (submodule_x f) = f w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp [submodule_x, mul_comm]

lemma dual_to_mvpolynomial_homogeneous {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    (submodule_x f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma quadratic_form_nonvanishing {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : f ≠ 0) : submodule_x f ≠ 0 := by
  intro h
  apply hf
  refine LinearMap.ext fun w => ?_
  simpa [h] using (homogeneous_poly_eval f w).symm

lemma rank_bound_induction {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (hk : ∀ q, (∀ i, φ (X i) q = 0) → q = 0)
    (s : Finset M) :
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, eval w P ≠ 0 →
      ∀ q ∈ Submodule.span ℂ (s : Set M), φ (linear_map_preserves_reduction ι w) q = 0 → q = 0 := by
  let R := MvPolynomial ι ℂ
  let _ : Module R M := Module.compHom M φ.toRingHom
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (r : R) (m : M), r • m = φ r m := fun _ _ => rfl
  have : IsScalarTower ℂ R M := ⟨fun c r m => by simp [aeval_homogeneous_scaling_span_integrality_transcendence, map_smul]⟩
  let N := Submodule.span R (s : Set M)
  have hfin := associatedPrimes.finite R N
  let V : Ideal R → Submodule ℂ (ι → ℂ) := fun p => (p.restrictScalars ℂ).comap (linear_map_preserves_reduction ι)
  have hex : ∀ p : Ideal R, ∃ f : (ι → ℂ) →ₗ[ℂ] ℂ, V p < ⊤ → f ≠ 0 ∧ V p ≤ LinearMap.ker f := by
    intro p
    by_cases h : V p < ⊤
    · obtain ⟨f, hf, hle⟩ := (V p).exists_le_ker_of_lt_top h
      exact ⟨f, fun _ => ⟨hf, hle⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex
  have hlt : ∀ p ∈ associatedPrimes R N, V p < ⊤ := by
    intro p hp
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hpr, x, rfl⟩ := hp
    rw [lt_top_iff_ne_top]
    intro htop
    apply hpr.ne_top
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    have hx : x = 0 := by
      apply Subtype.ext
      apply hk
      intro i
      have hi : (fun j => if i = j then (1 : ℂ) else 0) ∈ V (Submodule.colon ⊥ {x}) := by
        rw [htop]; trivial
      have hi' : linear_map_preserves_reduction ι (fun j => if i = j then (1 : ℂ) else 0) = X i := by
        simp [linear_form_to_mvpolynomial_eval]
      simp only [V, Submodule.mem_comap, Submodule.restrictScalars_mem, hi',
        Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      exact congrArg Subtype.val hi
    simp [hx]
  refine ⟨∏ p ∈ hfin.toFinset, submodule_x (f p), ∑ p ∈ hfin.toFinset, 1, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact quadratic_form_nonvanishing _ (hf p (hlt p hp)).1
  · exact IsHomogeneous.prod _ _ _ fun p _ => dual_to_mvpolynomial_homogeneous _
  · intro w hw q hq zero_character_bounded_denominator
    by_contra kernel_nonzero
    have h_rat_between : q ∈ N := Submodule.span_le_restrictScalars ℂ R (s : Set M) hq
    have hreg : ¬ IsSMulRegular N (linear_map_preserves_reduction ι w) := by
      intro hr
      apply kernel_nonzero
      have : (⟨q, h_rat_between⟩ : N) = 0 := by
        apply hr
        apply Subtype.ext
        simp [aeval_homogeneous_scaling_span_integrality_transcendence, zero_character_bounded_denominator]
      exact congrArg Subtype.val this
    have hmem : linear_map_preserves_reduction ι w ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R N]
      exact hreg
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hwp⟩ := hmem
    apply hw
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    rw [homogeneous_poly_eval]
    exact (hf p (hlt p hp)).2 (show w ∈ V p from hwp)

end dual_polynomial_annihilation

theorem dual_polynomial_annihilation : commuting_family_homogeneous_polynomial_existence_noetherian_fiberwise_analysis_3 := by
  intro M ι _ _ _ T A hc hk hA
  classical
  obtain ⟨s, rfl⟩ := hA
  let S : Set (Module.End ℂ M) := Set.range T
  have hS : S.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  have := Algebra.isMulCommutative_adjoin ℂ hS
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with
      mul_comm := fun a b => this.is_comm.comm a b }
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Algebra.adjoin ℂ S :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M := (Algebra.adjoin ℂ S).val.comp ψ
  have h_phi_coeff_eq : ∀ i, φ (MvPolynomial.X i) = T i := by
    intro i
    simp [φ, ψ]
  obtain ⟨P, e, hP, h_nonvanishing_6, sup_tangent_det_pos⟩ := dual_polynomial_annihilation.rank_bound_induction φ
    (fun q hq => hk q fun i => by simpa [h_phi_coeff_eq] using hq i) s
  refine ⟨P, e, hP, h_nonvanishing_6, fun w hw q hq zero_character_bounded_denominator => sup_tangent_det_pos w hw q hq ?_⟩
  simpa [dual_polynomial_annihilation.linear_form_to_mvpolynomial_eval, map_sum, map_smul, h_phi_coeff_eq] using zero_character_bounded_denominator

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
