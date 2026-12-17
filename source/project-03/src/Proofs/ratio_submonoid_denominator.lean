module
public import Proofs.ideal_flat_base_transfer
public import Mathlib.RingTheory.Localization.BaseChange

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def ratio_submonoid (y : ι → K) (c : ι) : Submonoid (adjoin_subalgebra B y c) :=
  Submonoid.closure (Set.range fun a => (⟨y a / y c, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra B y c))

private theorem clear_denominator_in_dependence {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {z : K}
    (hz : z ∈ normalized_weyl_element B y) : ∃ s ∈ ratio_submonoid (B := B) y c, (s : K) * z ∈ adjoin_subalgebra B y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨⟨y b / y c, ratio_in_valuation_ring_graded_localization_algebra y b c⟩, Submonoid.subset_closure ⟨b, rfl⟩, ?_⟩
    convert ratio_in_valuation_ring_graded_localization_algebra (B := B) y a c using 1
    field_simp [hy b, hy c]
  | algebraMap b =>
    exact ⟨1, one_mem _, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem s'.2 h) (mul_mem s.2 h') using 1
    push_cast
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    push_cast
    ring

private theorem ratio_submonoid_property {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) :
    let := (gen_algebra_inclusion_hom B y c).toAlgebra
    IsLocalization (ratio_submonoid (B := B) y c) (normalized_weyl_element B y) := by
  let := (gen_algebra_inclusion_hom B y c).toAlgebra
  refine ⟨⟨fun s => ?_, fun z => ?_, fun {u v} h => ?_⟩⟩
  · have hle : ratio_submonoid (B := B) y c ≤
        (IsUnit.submonoid (normalized_weyl_element B y)).comap (algebraMap (adjoin_subalgebra B y c) (normalized_weyl_element B y)) := by
      refine Submonoid.closure_le.2 ?_
      rintro _ ⟨a, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨y c / y a, ratio_in_subalgebra B y c a⟩, Subtype.ext ?_⟩
      change y a / y c * (y c / y a) = 1
      field_simp [hy a, hy c]
    exact hle s.2
  · obtain ⟨s, hs, h⟩ := clear_denominator_in_dependence hy c z.2
    refine ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (z : K) * s = s * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem main_result_99 : nonvanishing_implies_property_valuation_ring_division_transfer := by
  intro B K ι T _ _ _ _ _ y hy hr c
  let := (gen_algebra_inclusion_hom B y c).toAlgebra
  have : IsScalarTower B (adjoin_subalgebra B y c) (normalized_weyl_element B y) :=
    .of_algebraMap_eq fun b => ((gen_algebra_inclusion_hom B y c).commutes b).symm
  have := ratio_submonoid_property (B := B) hy c
  let : Algebra (T ⊗[B] adjoin_subalgebra B y c) (T ⊗[B] normalized_weyl_element B y) :=
    (Algebra.TensorProduct.map (AlgHom.id T T) (gen_algebra_inclusion_hom B y c)).toAlgebra
  have : IsScalarTower T (T ⊗[B] adjoin_subalgebra B y c) (T ⊗[B] normalized_weyl_element B y) :=
    .of_algebraMap_eq fun t => by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right B T (ratio_submonoid (B := B) y c)
    (normalized_weyl_element B y) (by ext; simp [RingHom.algebraMap_toAlgebra])
  refine IsLocalization.injective (T ⊗[B] normalized_weyl_element B y) (M := (ratio_submonoid y c).map
    (Algebra.TensorProduct.includeRight (R := B) (A := T))) ?_
  refine Submonoid.map_le_iff_le_comap.2 (Submonoid.closure_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  exact hr a c

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
