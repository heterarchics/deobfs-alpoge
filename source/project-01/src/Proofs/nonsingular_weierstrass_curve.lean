import Proofs.elliptic_curve_dual_construction
import Proofs.smooth_algebra_conductor_lift

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open MvPolynomial

namespace dual_nonsingular_weierstrass

theorem elliptic_curve_points_nonsingular {F : Type*} [Field F] (W : WeierstrassCurve.Projective F)
    (hΔ : W.Δ ≠ 0) {P : Fin 3 → F} (hP : P ≠ 0) (h : W.Equation P) : W.Nonsingular P := by
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := by
      have h' := (WeierstrassCurve.Projective.equation_iff P).mp h
      simp only [hz, mul_zero, add_zero, zero_pow (two_ne_zero), pow_two] at h'
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination -h')
    have hy : P 1 ≠ 0 := fun hy ↦ hP (funext fun i ↦ by fin_cases i <;> simp [hx, hy, hz])
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨h, Or.inr ?_⟩
    simpa [hx] using hy
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp h)

theorem ideal_is_top_under_conditions {O : Type*} [CommRing O] (W : WeierstrassCurve.Projective O)
    (hΔ : IsUnit W.Δ) (k : Fin 3) (J : Ideal (MvPolynomial (Fin 3) O)) (hF : W.polynomial ∈ J)
    (hk : X k - 1 ∈ J) (hj : ∀ j, j ≠ k → pderiv j W.polynomial ∈ J) : J = ⊤ := by
  by_contra left_kernel_of_one_minus_eps
  obtain ⟨m, hm, h_in_restrict_support⟩ := Ideal.exists_le_maximal J left_kernel_of_one_minus_eps
  letI := Ideal.Quotient.field m
  set g := Ideal.Quotient.mk m
  set π : O →+* MvPolynomial (Fin 3) O ⧸ m := g.comp C
  set y : Fin 3 → MvPolynomial (Fin 3) O ⧸ m := fun i ↦ g (X i)
  have hg : ∀ p : MvPolynomial (Fin 3) O, eval y (p.map π) = g p := by
    intro p
    rw [eval_map]
    induction p using MvPolynomial.induction_on with
    | C a => simp [π]
    | add p q hp hq => simp [eval₂_add, hp, hq]
    | mul_X p i hp => simp [eval₂_mul, hp, y]
  have h0 : ∀ p ∈ J, g p = 0 := fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (h_in_restrict_support hp)
  have hyk : y k = 1 := by
    have := h0 _ hk
    rwa [map_sub, map_one, sub_eq_zero] at this
  set W' := W.map π
  have delta_ne_zero_3 : W'.Δ ≠ 0 := by
    have e : W'.Δ = π W.Δ := WeierstrassCurve.map_Δ _ _
    rw [e]
    exact (hΔ.map π).ne_zero
  have hE : eval y W'.polynomial = 0 := by
    rw [WeierstrassCurve.Projective.map_polynomial, hg]
    exact h0 _ hF
  have hj' : ∀ j, j ≠ k → eval y (pderiv j W'.polynomial) = 0 := fun j hjk ↦ by
    rw [WeierstrassCurve.Projective.map_polynomial, pderiv_map, hg]
    exact h0 _ (hj j hjk)
  have degree_le_x : eval y (pderiv k W'.polynomial) = 0 := by
    have hrel := W'.polynomial_relation y
    have hsum : ∑ i, y i * eval y (pderiv i W'.polynomial) = 0 := by
      rw [Fin.sum_univ_three]
      exact (hrel.symm.trans (by rw [hE, mul_zero]) : _)
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hj' j hjk, mul_zero]) (by simp), hyk,
      one_mul] at hsum
    exact hsum
  have embed_extended_into_augmented : ∀ j, eval y (pderiv j W'.polynomial) = 0 := fun j ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ degree_le_x
    · exact hj' j hjk
  have hy0 : y ≠ 0 := fun h ↦ by
    have := congrFun h k
    rw [hyk] at this
    exact one_ne_zero this
  have hns := elliptic_curve_points_nonsingular W' delta_ne_zero_3 hy0 hE
  unfold WeierstrassCurve.Projective.Nonsingular at hns
  rcases hns.2 with h | h | h
  · exact h (embed_extended_into_augmented 0)
  · exact h (embed_extended_into_augmented 1)
  · exact h (embed_extended_into_augmented 2)

theorem partial_derivatives_in_spanned_ideal {O : Type*} [CommRing O] (F : MvPolynomial (Fin 3) O)
    {j k : Fin 3} (hjk : j ≠ k) :
    pderiv j F ∈ derivation_lift_etale_smooth.cotangent_derivation_ideal O (Ideal.span {F, X k - 1}) := by
  set I : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {F, X k - 1}
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have h_g_in_i : X k - 1 ∈ I := Ideal.subset_span (by simp)
  set u : I.Cotangent := I.toCotangent ⟨F, hFI⟩
  set v : I.Cotangent := I.toCotangent ⟨X k - 1, h_g_in_i⟩
  let δ : Derivation O (MvPolynomial (Fin 3) O) I.Cotangent :=
    (LinearMap.toSpanSingleton _ _ (u - pderiv k F • v)).compDer (pderiv j) +
      (LinearMap.toSpanSingleton _ _ (pderiv j F • v)).compDer (pderiv k)
  have hδ : ∀ p, δ p = pderiv j p • (u - pderiv k F • v) + pderiv k p • (pderiv j F • v) := by
    intro p
    simp [δ, Derivation.coe_comp, LinearMap.toSpanSingleton_apply]
  have h_det_eq_8 : δ F = pderiv j F • u := by
    rw [hδ, smul_sub, smul_smul, smul_smul, mul_comm (pderiv k F)]
    abel
  have delta_eq_pderiv : δ (X k - 1) = pderiv j F • v := by
    rw [hδ]
    simp [pderiv_X, Pi.single_apply, hjk]
  refine ⟨δ, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
  have e : I.toCotangent ⟨a * F + b * (X k - 1), hf⟩ = a • u + b • v := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]))
  change δ (a * F + b * (X k - 1)) = _
  rw [e, map_add, Derivation.leibniz, Derivation.leibniz, h_det_eq_8, delta_eq_pderiv,
    Ideal.Cotangent.smul_eq_zero_of_mem hFI, Ideal.Cotangent.smul_eq_zero_of_mem h_g_in_i]
  simp only [add_zero, smul_add, smul_smul, mul_comm a, mul_comm b]

end dual_nonsingular_weierstrass

open dual_nonsingular_weierstrass in
theorem smoothness_from_kernel_condition_holds : dual_nonsingular_weierstrass := by
  intro O B _ _ _ W k φ hΔ hφ existence_of_differentiable_determinant_function
  let : Algebra (MvPolynomial (Fin 3) O) B := φ.toRingHom.toAlgebra
  have : IsScalarTower O (MvPolynomial (Fin 3) O) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have additive_surjective_kernel_lattice : RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B) =
      Ideal.span {W.polynomial, X k - 1} := existence_of_differentiable_determinant_function
  have hfp : Algebra.FinitePresentation O B :=
    Algebra.FinitePresentation.of_surjective (f := φ) hφ (by
      change (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)).FG
      rw [additive_surjective_kernel_lattice]
      exact Submodule.fg_span (Set.toFinite _))
  have h1 : (1 : MvPolynomial (Fin 3) O) ∈
      derivation_lift_etale_smooth.cotangent_derivation_ideal O (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)) := by
    rw [additive_surjective_kernel_lattice, ideal_is_top_under_conditions W hΔ k _
      (derivation_lift_etale_smooth.ideal_le_conductor (P := O) _ (Ideal.subset_span (by simp)))
      (derivation_lift_etale_smooth.ideal_le_conductor (P := O) _ (Ideal.subset_span (by simp)))
      (fun j hj ↦ partial_derivatives_in_spanned_ideal _ hj)]
    exact Submodule.mem_top
  exact ⟨derivation_lift_etale_smooth.formally_smooth_transfer_derivation_lift_etale_smooth hφ h1, hfp⟩

end bounded_height_framework_2.gaussian_theta_transformations.Dual
