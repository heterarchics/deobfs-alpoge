module

public import Proofs.weierstrass_addition_formula_2

public section

namespace valuation_height_bounds_4

private lemma lattice_image_equals_insert_zero_image {L L' : PeriodPair} {s : Finset ℂ} (hs : lattice_coset_representatives L L' s)
    [DecidableEq (ℂ ⧸ L.lattice.toAddSubgroup)] :
    ((L'.lattice.toAddSubgroup.map (QuotientAddGroup.mk' L.lattice.toAddSubgroup) :
      AddSubgroup _) : Set (ℂ ⧸ L.lattice.toAddSubgroup)) =
      ((insert 0 s).image (QuotientAddGroup.mk' L.lattice.toAddSubgroup) : Finset _) := by
  obtain ⟨hle, hmem, -, hcov⟩ := hs
  ext y
  simp only [AddSubgroup.coe_map, Set.mem_image, SetLike.mem_coe, Submodule.mem_toAddSubgroup,
    Finset.coe_image, Finset.coe_insert, Set.mem_insert_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hcov z hz with z_not_in_lattice | ⟨t, ht, hzt⟩
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [map_zero, QuotientAddGroup.mk'_apply, eq_comm, QuotientAddGroup.eq_zero_iff]
      exact z_not_in_lattice
    · refine ⟨t, Or.inr ht, ?_⟩
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      rwa [neg_add_eq_sub]
  · rintro ⟨a, ha | ha, rfl⟩
    · exact ⟨0, L'.lattice.zero_mem, by rw [ha]⟩
    · exact ⟨a, (hmem a ha).1, rfl⟩

private lemma quotient_map_injective_on_insert_zero {L L' : PeriodPair} {s : Finset ℂ} (hs : lattice_coset_representatives L L' s) :
    Set.InjOn (QuotientAddGroup.mk' L.lattice.toAddSubgroup) (insert 0 (s : Set ℂ)) := by
  obtain ⟨-, hmem, hinj, -⟩ := hs
  intro a ha b hb hab
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
    Submodule.mem_toAddSubgroup, neg_add_eq_sub] at hab
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact absurd (by simpa using hab) (hmem b hb).2
  · exact absurd (by simpa using L.lattice.neg_mem hab) (hmem a ha).2
  · exact (hinj b hb a ha hab).symm

theorem lattice_index_multiplication_holds : lattice_index_multiplication := by
  classical
  intro L L' s hs x hx
  set N := L.lattice.toAddSubgroup
  set H := L'.lattice.toAddSubgroup.map (QuotientAddGroup.mk' N)
  have h0 : (0 : ℂ) ∉ s := fun h => (hs.2.1 0 h).2 L.lattice.zero_mem
  have hcard : Nat.card H = s.card + 1 := by
    rw [← SetLike.coe_sort_coe, lattice_image_equals_insert_zero_image hs, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injOn (by simpa using quotient_map_injective_on_insert_zero hs),
      Finset.card_insert_of_notMem h0]
  have key := card_nsmul_eq_zero' (G := H) (x := ⟨QuotientAddGroup.mk' N x, x, hx, rfl⟩)
  rw [hcard] at key
  have F_a_relation : (s.card + 1) • x ∈ N := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    simpa only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, QuotientAddGroup.mk'_apply] using
      congrArg Subtype.val key
  simpa [N, nsmul_eq_mul] using F_a_relation

end valuation_height_bounds_4
