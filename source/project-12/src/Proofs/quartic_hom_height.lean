import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace ring_hom_preserves_quartic_invariant_2

theorem ring_hom_preserves_quartic_invariant {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    quartic_invariant (fun i => f (u i)) = f (quartic_invariant u) := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem ring_hom_preserves_ring_hom_preserves_quartic_invariant_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    curve_point_to_tuple (f P.1, f P.2) = fun i => f (curve_point_to_tuple P i) := by
  funext i
  fin_cases i <;> simp [curve_point_to_tuple, map_ofNat]

end ring_hom_preserves_quartic_invariant_2

theorem ring_hom_preserves_quartic_invariant_2 : iterated_growth_contradiction := by
  intro h_field_implication h_hahn_valuation F _ _
  obtain ⟨d, moller_character_formula, hd⟩ := h_hahn_valuation
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have h_mem_span : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero moller_character_formula)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have h_support_finite_2 : T.Finite := h_mem_span.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((h_mem_span.prod h_support_finite_2).image curve_point_to_tuple).subset
    rintro _ ⟨u, ⟨h3, hsum, h_result_4, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : quartic_invariant (fun i => f (u i)) = 0 := by
      rw [ring_hom_preserves_quartic_invariant_2.ring_hom_preserves_quartic_invariant, h_result_4, map_zero]
    obtain ⟨c, hc | ⟨P, hP, next_witness⟩⟩ := (h_field_implication (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun next_witness 3
        simp [h3, curve_point_to_tuple, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at next_witness
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have bounded_integral_power_and_root : P.1 ∈ R := by
        by_contra hnr
        have kernel_nonzero_3 : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP kernel_nonzero_3
          (fun i => by rw [← congrFun next_witness i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (ring_hom_preserves_quartic_invariant_2.ring_hom_preserves_ring_hom_preserves_quartic_invariant_3 f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun next_witness i).symm
      refine ⟨P, ⟨bounded_integral_power_and_root, ?_⟩, next_witness.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, bounded_integral_power_and_root, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end bounded_height_framework.quartic_invariant_dependence_conjectures
