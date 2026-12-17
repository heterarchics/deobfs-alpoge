import Mathlib
import Background.going_down_krull_dim
import Background.torsion_data_construction
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem kernel_radical_le_kernel_reduced {R S : Type*} [CommRing R] [CommRing S] [IsReduced S]
    (f : R →+* S) : (RingHom.ker f).radical ≤ RingHom.ker f := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker, map_pow] at hn
  rw [RingHom.mem_ker]
  exact IsNilpotent.eq_zero ⟨n, hn⟩

theorem minimal_support_prop_holds : minimal_support_prop.{u} := by
  intro k integrable_fderiv_smul X p Z ism J hsub
  have h_stalk_ideal_eq : ∀ x : ↥Z.subscheme, _root_.IsReduced ↑(Z.subscheme.presheaf.stalk x) := by
    intro x
    have := smooth_map_stalk_domain (Z.subschemeι ≫ p) x
    infer_instance
  have h_main_bound_2 : AlgebraicGeometry.IsReduced Z.subscheme :=
    isReduced_of_isReduced_stalk Z.subscheme
  have hcomp : ∀ U : Z.subscheme.Opens,
      _root_.IsReduced ↑(Z.subscheme.presheaf.obj (Opposite.op U)) :=
    fun U => AlgebraicGeometry.IsReduced.component_reduced U
  have h_radical_vanishing : ∀ U : X.affineOpens, (Z.ideal U).radical ≤ Z.ideal U := by
    intro U
    rw [← Z.ker_subschemeι_app U]
    exact kernel_radical_le_kernel_reduced _
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsub
  have h_index_set_def : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := by
    apply (Scheme.IdealSheafData.gc J Z.support).mp
    exact hle
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at h_index_set_def
  have delta_bound_hypothesis : Z.radical ≤ Z := by
    rw [Scheme.IdealSheafData.le_def]
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    exact h_radical_vanishing U
  exact le_trans h_index_set_def delta_bound_hypothesis

end ideal_sheaf_smooth_resolution
