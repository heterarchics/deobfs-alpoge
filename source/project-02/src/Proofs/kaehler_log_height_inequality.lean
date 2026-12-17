import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.kaehler_differential_generators

open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem kaehler_differential_span_two_generators (t x : K) {f : K} (hf : f ∈ k⟮t, x⟯) :
    KaehlerDifferential.D k K f ∈
      Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} := by
  induction hf using IntermediateField.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | inv a _ ha => rw [Derivation.leibniz_inv]; exact Submodule.smul_mem _ _ ha
  | mul a b _ _ ha hb =>
    rw [Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.kaehler_differential_generators

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open IntermediateField

theorem master_implies_log_height_inequality : alias_log_height_inequality := by
  intro k K _ _ _ _ t x _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallyUnramified k⟮t, x⟯ K := Algebra.FormallyUnramified.of_isSeparable _ _
  refine eq_top_iff.mpr fun ω _ => ?_
  clear ‹ω ∈ ⊤›
  have hω : ω ∈ LinearMap.range (KaehlerDifferential.mapBaseChange k k⟮t, x⟯ K) := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact Subsingleton.elim _ _
  obtain ⟨z, rfl⟩ := hω
  induction z with
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul a y =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ _ ?_
    have hy : y ∈ Submodule.span k⟮t, x⟯ (Set.range (KaehlerDifferential.D k k⟮t, x⟯)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [KaehlerDifferential.map_D]
      exact kaehler_differential_generators.kaehler_differential_span_two_generators t x f.2
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul c _ _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
