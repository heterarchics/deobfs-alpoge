import Proofs.ideal_sheaf_implication_chain

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation

namespace finite_type_pullback_property

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem locally_finite_type_quasi_compact_reduced {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (h : ring_aut_extension_structure Y f) :
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ IsReduced X ∧ Nonempty X := by
  obtain ⟨ι, η, hι, hcov, -⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers (Fin (Y.M + 1))
    (fun b => Spec (CommRingCat.of (Y.local_deriv_bound b))) ι hcov
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin (Y.M + 1)))
  have : ∀ b, IsReduced (𝒰.X b) := fun b =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (Y.local_deriv_bound b))))
  have : ∀ b, CompactSpace (𝒰.X b) := fun b =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Y.local_deriv_bound b))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
        (Q := RingHom.FiniteType)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun b => ?_
    change LocallyOfFiniteType (ι b ≫ f)
    rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  · have := 𝒰.compactSpace
    infer_instance
  · exact IsReduced.of_openCover _ 𝒰
  · exact ⟨(ι 0).base (Classical.arbitrary _)⟩

theorem is_iso_pullback_preserves_property {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X X' : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    (g : X' ⟶ X) [IsIso g] (h : ring_aut_extension_structure Y f) : ring_aut_extension_structure Y (g ≫ f) := by
  obtain ⟨ι, η, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, η ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

end finite_type_pullback_property

theorem resolution_implies_main_result
    (resolution : ∃ R : ideal_sheaf_smooth_resolution.stratification_class.{0}, ideal_sheaf_smooth_resolution.resolution_axiom_A R) :
    scheme_covering_to_smooth_rings_implication := by
  intro hS hB k K _ _ _ _ ⟨Y₀⟩
  obtain ⟨R, hR⟩ := resolution
  obtain ⟨X, f, h_trace_mem⟩ := hS k K Y₀
  obtain ⟨h₁, h₂, h₃, h₄⟩ := finite_type_pullback_property.locally_finite_type_quasi_compact_reduced h_trace_mem
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  have htop : Nonempty (R k X f).top :=
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).top_stratum_inclusion ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩
  have key : ∀ i, i ≤ (R k X f).length →
      ∃ Y : auxiliary_polynomial_system_height_bound_transcendence k K, ring_aut_extension_structure Y ((R k X f).stratum_inclusion i ≫ f) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hd : (R k X f).val_tendsto_inf (Nat.zero_le 0) = 𝟙 _ := by
        rw [ideal_sheaf_smooth_resolution.blowup_sequence.val_tendsto_inf, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
          Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      have : IsIso ((R k X f).stratum_inclusion 0) := by
        rw [ideal_sheaf_smooth_resolution.blowup_sequence.stratum_inclusion, hd]
        infer_instance
      exact ⟨Y₀, finite_type_pullback_property.is_iso_pullback_preserves_property _ h_trace_mem⟩
    | succ i ih =>
      intro hi
      obtain ⟨y_matrix, h_diag_nonneg⟩ := ih (Nat.le_of_succ_le hi)
      have kernel_nonzero : Nonempty ((R k X f).blowup_sequence_term (i + 1)) := ⟨((R k X f).val_tendsto_inf hi).base htop.some⟩
      obtain ⟨Y', hY'⟩ := hB k K y_matrix _ _ _ ((R k X f).blowup_sequence_step i) ((R k X f).center i) h_diag_nonneg
        ((R k X f).blowup_map i hi) kernel_nonzero
      refine ⟨Y', ?_⟩
      rw [← (R k X f).stratum_inclusion_compat (Nat.le_succ i), Category.assoc]
      exact hY'
  obtain ⟨Y, hY⟩ := key _ le_rfl
  refine ⟨Y, fun b => ?_⟩
  obtain ⟨ι, _, hι, _, _⟩ := hY
  have := (hι b).1
  have : Smooth ((R k X f).stratum_inclusion (R k X f).length ≫ f) := aeval_homogeneous_scaling_span_integrality_transcendence
  have hs : Smooth (ι b ≫ (R k X f).stratum_inclusion (R k X f).length ≫ f) := inferInstance
  rw [(hι b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  exact RingHom.smooth_algebraMap.mp hs

end bounded_height_framework.main_multivariable_approximation
