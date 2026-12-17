module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private theorem zmultiples_image_eq {A : Type*} [AddCommGroup A] [DecidableEq A] {p : ℕ}
    {T T' : A} (hT : addOrderOf T = p) (hT' : addOrderOf T' = p)
    (h : T' ∈ AddSubgroup.zmultiples T) :
    (Finset.Ico 1 p).image (· • T') = (Finset.Ico 1 p).image (· • T) := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  have hfin : IsOfFinAddOrder T := addOrderOf_pos_iff.mp (hT ▸ hp)
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (hfin.mem_zmultiples_iff_mem_range_addOrderOf.mp h)
  have hinj (S : A) (hS : addOrderOf S = p) : Set.InjOn (· • S) (Finset.Ico 1 p) :=
    (nsmul_injOn_Iio_addOrderOf (x := S)).mono fun k hk => hS ▸ (Finset.mem_Ico.mp hk).2
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨from_membership, hkp⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_image.mpr ⟨k * n % p, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,
      Nat.mod_lt _ hp⟩, ?_⟩
    · intro h0
      have : addOrderOf (n • T) ∣ k := by
        rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_smul, ← mod_addOrderOf_nsmul, hT, h0,
          zero_smul]
      exact absurd (Nat.le_of_dvd from_membership this) (by omega)
    · rw [← hT, mod_addOrderOf_nsmul, smul_smul]
  · rw [Finset.card_image_of_injOn (hinj _ hT), Finset.card_image_of_injOn (hinj _ hT')]

theorem canonical_subgroup_independent_of_generator_valuation_height_bounds_5_2 : canonical_subgroup_independent_of_generator_valuation_height_bounds_5_3 := by
  classical
  intro K _ W p T T' _ hT hT' h
  have hinj (S : W.toAffine.Point) (hS : addOrderOf S = p) :
      Set.InjOn (· • S) (Finset.Ico 1 p) :=
    (nsmul_injOn_Iio_addOrderOf (x := S)).mono fun k hk => hS ▸ (Finset.mem_Ico.mp hk).2
  have H_product_rule (S : W.toAffine.Point) (hS : addOrderOf S = p) :
      ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • S).xRep 0) =
        ∏ x ∈ (Finset.Ico 1 p).image (· • S), weierstrass_cubic_polynomial W (x.xRep 0) :=
    (Finset.prod_image (f := fun x => weierstrass_cubic_polynomial W (x.xRep 0)) (hinj S hS)).symm
  rw [division_polynomial_product, division_polynomial_product, H_product_rule T' hT', H_product_rule T hT, zmultiples_image_eq hT hT' h]

end valuation_height_bounds_4
