module
public import Proofs.localization_transfer
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem subring_inclusion {t : K} (ht : t ∈ adjoin_subalgebra A y c) : t ∈ adjoin_subalgebra B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (ratio_in_valuation_ring_graded_localization_algebra y a c)

private abbrev subring_algebra_instance_valuation_ring_division_transfer : Algebra (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) :=
  ((adjoin_subalgebra A y c).val.toRingHom.codRestrict (adjoin_subalgebra B y c)
    fun t => subring_inclusion y c t.2).toAlgebra

attribute [local instance] subring_algebra_instance_valuation_ring_division_transfer

private theorem algebra_map_coeq (t : adjoin_subalgebra A y c) :
    ((algebraMap (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) t : adjoin_subalgebra B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [algebra_map_coeq])

private theorem clear_denominator_in_dependence {z : K} (hz : z ∈ adjoin_subalgebra B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ adjoin_subalgebra A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using ratio_in_valuation_ring_graded_localization_algebra y a c⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x + z) =
        algebraMap A K n * (algebraMap A K m * x) + algebraMap A K m * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ n) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ m) hz)
  | mul x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x * z) = algebraMap A K m * x * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact mul_mem hx hz

private theorem gen_algebra_is_localization :
    IsLocalization (Algebra.algebraMapSubmonoid (adjoin_subalgebra A y c) M) (adjoin_subalgebra B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := clear_denominator_in_dependence M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [algebra_map_coeq, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [algebra_map_coeq, algebra_map_coeq] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem tensor_product_algebra_equiv_instance : tensor_product_algebra_equiv_property := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := gen_algebra_is_localization (B := B) M y c
  have : Algebra.IsPushout A B (adjoin_subalgebra A y c) (adjoin_subalgebra B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, algebra_map_coeq]⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
