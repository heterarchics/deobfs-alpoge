import Proofs.good_valuation_transfer
import Proofs.alg_iso_from_kernel_agreement
import Proofs.transcendence_basis_transfer_9
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
open MvPolynomial IntermediateField Set transcendence_basis_transfer factorization_of_derivative
theorem ambient_hypotheses_imply_good_point_uniqueness : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change := by
  intro o N d K R J _ _ _ _ _ G x hd ⟨⟨x0, g⟩, t⟩
  obtain ⟨l, n⟩ := Function.ne_iff.1 x0
  have z : ∀ i, aeval x (G i) = 0 := fun i => (g _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩
  refine ⟨⟨⟨x0, (Ideal.span_le (I := RingHom.ker (aeval x : exponential_map_posdef N K →ₐ[K] R))).2 (range_subset_iff.2 z)⟩, t⟩, FG_preserved_under_equiv t, fun R₂ _ _ x₂ ⟨⟨_, g₂⟩, t₂⟩ => ?_, fun Ω _ φ => ?_⟩
  · have n₂ : x₂ l ≠ 0 := fun e => n ((aeval_X x l).symm.trans ((g _ 1 (isHomogeneous_X K l)).1 ((g₂ _ 1 (isHomogeneous_X K l)).2 ((aeval_X x₂ l).trans e))))
    refine main_assembly (hermitian_norm n t) (hermitian_norm n₂ t₂) fun P => ?_
    obtain ⟨Q, h, e⟩ := exists_homogeneous_representative l P
    rw [← e R x n, ← e R₂ x₂ n₂, ← g Q _ h, ← g₂ Q _ h]
  let _ := φ.toAlgebra
  refine ⟨?_, fun R' _ _ j holds_commutation_under_algebra_map ⟨h1, h2, h3⟩ => ?_⟩
  · obtain ⟨L, i₁, i₂, _, _, j, f⟩ := o.to_function.2 K R (FG_preserved_under_equiv t) Ω
    exact ⟨L, i₁, i₂, j.toRingHom, fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply K Ω L c), f⟩
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower K Ω R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[K] R' := ⟨j, h1⟩
  obtain ⟨ge, ld, -⟩ := o.to_function.1 K Ω R' R j' (FG_preserved_under_equiv t) holds_commutation_under_algebra_map ⟨h2, h3⟩
  have t' : adjoin Ω {w | ∃ a b, w = (j ∘ x) a / (j ∘ x) b} = ⊤ := top_unique (h2.ge.trans (adjoin_le_iff.2 (forall_mem_range.2 fun a =>
    (t.ge.trans ((adjoin_le_iff (T := ((adjoin Ω {w | ∃ a b, w = (j ∘ x) a / (j ∘ x) b}).restrictScalars K).comap j')).2 (by
      rintro _ ⟨a, b, rfl⟩
      exact subset_adjoin Ω _ ⟨a, b, map_div₀ j _ _⟩))) mem_top)))
  have n' : (j ∘ x) l ≠ 0 := (map_ne_zero j).2 n
  refine ⟨⟨⟨Function.ne_iff.2 ⟨l, n'⟩, fun f k hf => ⟨fun s => ?_, fun z => alg_indep_elim j' ld x f z (saturation_2 (gen (span_2 φ G))) fun q coeff_map_sum e l' => ?_⟩⟩, t'⟩, ge, o.down K Ω R' R j' (FG_preserved_under_equiv t) ⟨h2, h3⟩,
    fun a => o.sub K Ω R' R j' a (FG_preserved_under_equiv t') ⟨fun a => isAlgebraic_algebraMap (⟨a, h2.ge mem_top⟩ : adjoin Ω (range j'))⟩⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : exponential_map_posdef N Ω →ₐ[Ω] R'))).2 (range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' (z i)).trans (map_zero _))) he
    rw [map_mul, map_pow, aeval_X] at z
    exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ n')
  · obtain ⟨e, he⟩ := (g q k fun α m => hf (mem_support_iff.1 (coeff_map_sum (mem_support_iff.2 m)))).2 e l'
    have m : map φ (X l' ^ e * q) ∈ gen (span_2 φ G) := (Ideal.span_le (I := (gen (span_2 φ G)).comap (map φ))).2 (range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end ideal_saturation_main_theorems.B
