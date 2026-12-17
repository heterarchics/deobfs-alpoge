import Proofs.gauge_data_framework
import Proofs.homogeneous_integral_adjoin
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B Set

theorem implies_main_result_effective_nullstellensatz_framework : structure_gauge_data → generation_and_divisibility := by
  intro o N n d k R J _ _ _ _ _ _ G x y D fg_implies_finite_span image_preserves_family _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 image_preserves_family.1.1
  have nested_aeval_evaluation_map : ∀ (f : exponential_map_posdef N k) m, homogeneousComponent m f ∈ saturation_2 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => image_preserves_family.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : exponential_map_posdef N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ saturation_2 (gen G) := fun f => (field_torsion_bound.zero_2 f).trans
    ⟨fun q => (congrArg (· ∈ saturation_2 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (nested_aeval_evaluation_map f m).2 (q m)),
      fun q m => (nested_aeval_evaluation_map f m).1 (((o.gen N k J G).2.1 (fun _ => d) fg_implies_finite_span.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G fg_implies_finite_span.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (field_torsion_bound.top image_preserves_family.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (field_torsion_bound.int x0 h)
  refine field_torsion_bound.alg_indep_elim (H := extended_generator_family (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (extended_generator_family (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end ideal_saturation_main_theorems.C
