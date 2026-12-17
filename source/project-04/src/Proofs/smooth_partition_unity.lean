import Proofs.order_weight_cocycle_props
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace bounded_height_framework.height_bound_conjectures_2.Order

theorem convex_partition_smooth : smooth_partition_of_unity_order_weight_and_properties_2 := by
  intro ι O hO
  classical
  let U : Opens ℂ := ⟨⋃ i, O i, isOpen_iUnion hO⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i => (Subtype.val ⁻¹' O i : Set U)) (fun i => (hO i).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show (x : ℂ) ∈ ⋃ i, O i from x.2)
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨fun i t => if h : t ∈ U then f i ⟨t, h⟩ else 0, fun t ht => ?_⟩
  let x : U := ⟨t, ht⟩
  have complex_sign_to_zmod2 : ∀ i (y : U), (fun t => if h : t ∈ U then f i ⟨t, h⟩ else 0) y = f i y := by
    intro i y
    simp [y.2]
  refine ⟨fun i => ?_, f.fintsupport x, fun i hi => ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : U => (fun t => if h : t ∈ U then
        f i ⟨t, h⟩ else 0) (y : ℂ)) x := by
      simp only [complex_sign_to_zmod2]
      exact (f i).contMDiff x
    have h2 := (contMDiffAt_subtype_iff (U := U) (x := x)
      (f := fun t => if h : t ∈ U then f i ⟨t, h⟩ else 0)).mp h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).of_le (by norm_cast)
  · have := hf i ((f.mem_fintsupport_iff x i).mp hi)
    exact this
  · have hx : ∀ᶠ w in 𝓝 t, w ∈ U := U.isOpen.mem_nhds ht
    rw [← map_nhds_subtype_coe_eq_nhds ht hx, eventually_map]
    filter_upwards [f.eventually_finsupport_subset x] with y hy
    simp only [complex_sign_to_zmod2]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← f.sum_eq_one (mem_univ y)]
      refine (finsum_eq_sum_of_support_subset _ fun i hi' => ?_).symm
      exact hy (by simpa [SmoothPartitionOfUnity.finsupport] using hi')
    · by_contra kernel_nonzero
      exact hi (hy (by simpa [SmoothPartitionOfUnity.finsupport] using kernel_nonzero))

end bounded_height_framework.height_bound_conjectures_2.Order
