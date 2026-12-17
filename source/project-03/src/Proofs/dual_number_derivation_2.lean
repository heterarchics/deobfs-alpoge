import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

namespace derivation_dual_number_hom

def core_K_indexed {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) :
    K →ₐ[E] DualNumber K where
  toFun x := TrivSqZeroExt.inl x + TrivSqZeroExt.inr (d x)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' c := by
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem derivation_alg_hom_snd {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (core_K_indexed d x).snd = d x := by
  simp [core_K_indexed]

theorem derivation_alg_hom_fst {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K) (x : K) :
    (core_K_indexed d x).fst = x := by
  simp [core_K_indexed]

end derivation_dual_number_hom

theorem dual_number_bundle_instance : derivation_dual_number_hom := by
  intro E K _ _ _ hft h
  have hsub : Subsingleton Ω[K⁄E] := by
    have hz : ∀ ω : Ω[K⁄E], ω = 0 := by
      intro ω
      rw [← Module.forall_dual_apply_eq_zero_iff K ω]
      intro φ
      have hφ : φ = 0 := by
        apply Derivation.liftKaehlerDifferential_unique
        ext x
        have := h (derivation_dual_number_hom.core_K_indexed (φ.compDer (KaehlerDifferential.D E K)))
          (derivation_dual_number_hom.derivation_alg_hom_fst _) x
        rw [derivation_dual_number_hom.derivation_alg_hom_snd] at this
        simpa using this
      simp [hφ]
    exact ⟨fun a b => by rw [hz a, hz b]⟩
  have : Algebra.FormallyUnramified E K := ⟨hsub⟩
  have : Algebra.IsSeparable E K := Algebra.FormallyUnramified.isSeparable (K := E) (L := K)
  infer_instance

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
