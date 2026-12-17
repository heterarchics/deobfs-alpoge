module

public import Proofs.hensel_embedding_extension

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_3.heights_valuations_kahler

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma primitive_poly_divisibility {G H : k[X][X]} {t y : K} (ht : Transcendental k t)
    (hG : Irreducible G) (total_coeff_degree : 0 < G.natDegree)
    (h_g_exists_2 : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0)
    (h_elimination_bound : H.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : G ∣ H := by
  have hinj : Function.Injective (aeval t : k[X] →ₐ[k] K).toRingHom :=
    transcendental_iff_injective.mp ht
  set f : FractionRing k[X] →+* K := IsFractionRing.lift hinj
  have hf : f.comp (algebraMap k[X] (FractionRing k[X])) =
      (aeval t : k[X] →ₐ[k] K).toRingHom := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have hprim := hG.isPrimitive total_coeff_degree.ne'
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing k[X])).mp hG
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing k[X]) ?_
  by_contra product_rule_arg
  obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr product_rule_arg
  have := congrArg (eval₂ f y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_map, eval₂_map, hf, h_g_exists_2, h_elimination_bound, eval₂_one] at this
  simp at this

theorem valuation_subring_existence_quadratic_field_height_bounds_2 : valuation_subring_existence_quadratic_field_height_bounds_3 := by
  intro k K E _ _ _ _ _ _ _ G t y x h infimum_related_value hG hh hdvd
  set ev : k[X][X] →+* E :=
    (algebraMap K E).comp (eval₂RingHom (aeval t : k[X] →ₐ[k] K).toRingHom y) with homogeneous_form_eval_diophantine_approximation_main_2
  have hT : ev (C (X - C x)) = algebraMap K E t - algebraMap k E x := by
    simp [homogeneous_form_eval_diophantine_approximation_main_2, ← IsScalarTower.algebraMap_apply]
  have hH : ev (h.map C) = aeval (algebraMap K E y) h := by
    rw [aeval_algebraMap_apply]
    simp only [homogeneous_form_eval_diophantine_approximation_main_2, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_map,
      aeval_def]
    have hC : (aeval t : k[X] →ₐ[k] K).toRingHom.comp C = algebraMap k K :=
      RingHom.ext fun c => by simp
    rw [hC]
  set A : Subring E := ev.range
  have hI : Ideal.span {(⟨_, C (X - C x), rfl⟩ : A), ⟨_, h.map C, rfl⟩} ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (htop ▸ Submodule.mem_top (x := (1 : A)))
    obtain ⟨P, hP⟩ := a.2
    obtain ⟨Q, hQ⟩ := b.2
    have hD : ev (P * C (X - C x) + Q * h.map C - 1) = 0 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [map_sub, map_add, map_mul, map_mul, hP, hQ, this, map_one, sub_self]
    have h_cast_nonneg_4 : G ∣ P * C (X - C x) + Q * h.map C - 1 :=
      primitive_poly_divisibility infimum_related_value.transcendental hG infimum_related_value.natDegree_pos infimum_related_value.root
        ((map_eq_zero_iff _ (algebraMap K E).injective).mp hD)
    set ψ : k[X][X] →+* AdjoinRoot h :=
      eval₂RingHom ((AdjoinRoot.of h).comp (evalRingHom x)) (AdjoinRoot.root h)
    have h_fixes : ((AdjoinRoot.of h).comp (evalRingHom x)).comp C = AdjoinRoot.of h :=
      RingHom.ext fun c => by simp
    have map_degree : ψ G = 0 := by
      rw [coe_eval₂RingHom, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hdvd
    have h_psi_inclusion : ψ (h.map C) = 0 := by
      rw [coe_eval₂RingHom, eval₂_map, h_fixes, AdjoinRoot.eval₂_root]
    have pow_mem_2 : ψ (C (X - C x)) = 0 := by simp [ψ]
    obtain ⟨R, hR⟩ := h_cast_nonneg_4
    have h_psi1_alg_map := congrArg ψ hR
    rw [map_mul, map_degree, zero_mul, map_sub, map_add, map_mul, map_mul, pow_mem_2, h_psi_inclusion, map_one] at h_psi1_alg_map
    have := AdjoinRoot.nontrivial h (natDegree_pos_iff_degree_pos.mp hh).ne'
    simp at h_psi1_alg_map
  obtain ⟨O, a_in_o, h_image_subset⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hmem : ∀ p : k[X][X], ev p ∈ O := fun p => a_in_o ⟨p, rfl⟩
  refine ⟨O, fun c => ?_, ?_, ?_, ?_⟩
  · simpa [homogeneous_form_eval_diophantine_approximation_main_2, ← IsScalarTower.algebraMap_apply] using hmem (C (C c))
  · simpa [homogeneous_form_eval_diophantine_approximation_main_2] using hmem X
  · rw [← hT, ← ValuationSubring.mem_nonunits_iff]
    exact h_image_subset ⟨_, Ideal.subset_span (Set.mem_insert _ _), rfl⟩
  · rw [← hH, ← ValuationSubring.mem_nonunits_iff]
    exact h_image_subset ⟨_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
