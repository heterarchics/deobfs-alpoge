module

public import Proofs.orbit_sum_fixed_points
public import Proofs.divisor_multiset_classification

@[expose] public section

namespace valuation_height_bounds_3

private theorem orbit_stabilizer_cardinality {H X : Type*} [Group H] [MulAction H X] (x : X) :
    Nat.card (MulAction.orbit H x) * Nat.card (MulAction.stabilizer H x) = Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H x)

private theorem orbit_card_divides_group {H X : Type*} [Group H] [MulAction H X]
    (ω : MulAction.orbitRel.Quotient H X) : Nat.card ω.orbit ∣ Nat.card H := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective ω
  rw [MulAction.orbitRel.Quotient.orbit_mk]
  exact Dvd.intro _ (orbit_stabilizer_cardinality x)

private theorem trivial_orbit_implies_fixed_point {H X : Type*} [Group H] [MulAction H X] {x : X}
    (hx : Nat.card (MulAction.orbit H x) = 1) (h : H) : h • x = x := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one] at hx
  obtain ⟨z, hz⟩ := hx
  have h1 : h • x ∈ MulAction.orbit H x := MulAction.mem_orbit x h
  have h2 : x ∈ MulAction.orbit H x := MulAction.mem_orbit_self x
  rw [hz, Set.mem_singleton_iff] at h1 h2
  exact h1.trans h2.symm

private theorem two_element_orbit_structure {H X : Type*} [Group H] [MulAction H X] {a b : X} (hab : a ≠ b)
    (hO : MulAction.orbit H a = {a, b}) (h : H) :
    h • a = a ∧ h • b = b ∨ h • a = b ∧ h • b = a := by
  have ha : h • a ∈ MulAction.orbit H a := MulAction.mem_orbit a h
  have hb : h • b ∈ MulAction.orbit H a :=
    MulAction.mem_orbit_of_mem_orbit h (by rw [hO]; exact Or.inr rfl)
  have kernel_nonzero : h • a ≠ h • b := fun e => hab (smul_left_cancel h e)
  rw [hO] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) kernel_nonzero
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) kernel_nonzero

private theorem nontrivial_subgroup_has_nonidentity {H : Type*} [Group H] [Finite H] {K : Subgroup H}
    (hK : 1 < Nat.card K) : ∃ h ∈ K, h ≠ 1 := by
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hK
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  exact ⟨k, k.2, fun e => hk (Subtype.ext e)⟩

theorem fixed_point_two_group_classification {H X : Type*} [Group H] [Finite H] [MulAction H X]
    [Finite X] (h2 : ∀ h : H, h ≠ 1 → {x : X | h • x = x}.ncard = 2) :
    Nat.card H = 1 ∨
    (∃ x y : X, x ≠ y ∧ (∀ h : H, h • x = x ∧ h • y = y ∨ h • x = y ∧ h • y = x) ∧
      ∃ h : H, h ≠ 1 ∧ h • x = x ∧ h • y = y) ∨
    (Nat.card H ∈ ({12, 24, 60} : Finset ℕ) ∧ ∀ h : H, ∃ e ∈ Finset.Icc 1 5, h ^ e = 1) := by
  classical
  have hn : 0 < Nat.card H := Nat.card_pos
  have : Finite (MulAction.orbitRel.Quotient H X) := Quotient.finite _
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  let f : MulAction.orbitRel.Quotient H X → ℕ := fun ω => Nat.card ω.orbit
  have hf : ∀ x : X, f (Quotient.mk'' x) = Nat.card (MulAction.orbit H x) := fun x => by
    simp only [f, MulAction.orbitRel.Quotient.orbit_mk]
  let T := Finset.univ.filter (fun ω => f ω < Nat.card H)
  have hs : ∀ d ∈ T.val.map f, d ∣ Nat.card H ∧ d < Nat.card H := by
    intro d hd
    obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨orbit_card_divides_group ω, (Finset.mem_filter.mp hω).2⟩
  have hsum : ((T.val.map f).map (Nat.card H - ·)).sum = 2 * (Nat.card H - 1) := by
    rw [← orbit_sum_equals_two_times_h_minus_one h2, finsum_eq_sum_of_fintype, Multiset.map_map]
    change ∑ ω ∈ T, (Nat.card H - f ω) = _
    exact Finset.sum_filter_of_ne (fun ω _ h => by omega)
  rcases multiset_complement_sum_classification hn hs hsum with h1 | hd_one_one | h2s | ⟨hmem, h5⟩
  · exact Or.inl h1
  · by_cases hn1 : Nat.card H = 1
    · exact Or.inl hn1
    have hT : T.card = 2 := by simpa using congrArg Multiset.card hd_one_one
    obtain ⟨a, b, hab, h_card_two⟩ := Finset.card_eq_two.mp hT
    have house_one_le_one_house_function_and_theta_polynomials : ∀ ω ∈ T, f ω = 1 := fun ω hω => by
      have hm : f ω ∈ T.val.map f := Multiset.mem_map_of_mem f hω
      rw [hd_one_one] at hm
      simpa using hm
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective b
    have fx := trivial_orbit_implies_fixed_point (H := H)
      ((hf x).symm.trans (house_one_le_one_house_function_and_theta_polynomials _ (by rw [h_card_two]; simp)))
    have successor_x := trivial_orbit_implies_fixed_point (H := H)
      ((hf y).symm.trans (house_one_le_one_house_function_and_theta_polynomials _ (by rw [h_card_two]; simp)))
    have hxy : x ≠ y := fun e => hab (e ▸ rfl)
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    exact Or.inr (Or.inl ⟨x, y, hxy, fun g => Or.inl ⟨fx g, successor_x g⟩, h, hh, fx h, successor_x h⟩)
  · obtain ⟨ω, hω, h_mem_map⟩ := Multiset.mem_map.mp h2s
    have hlt := (Finset.mem_filter.mp hω).2
    obtain ⟨x0, rfl⟩ := Quotient.mk''_surjective ω
    rw [hf] at h_mem_map hlt
    obtain ⟨a, b, hab, hO⟩ := Set.ncard_eq_two.mp ((Nat.card_coe_set_eq _).symm.trans h_mem_map)
    have ha : a ∈ MulAction.orbit H x0 := by rw [hO]; exact Or.inl rfl
    have rationals_in_val_subring : MulAction.orbit H a = {a, b} := (MulAction.orbit_eq_iff.mpr ha).trans hO
    have hcard := orbit_stabilizer_cardinality (H := H) a
    rw [MulAction.orbit_eq_iff.mpr ha, h_mem_map] at hcard
    obtain ⟨h, hst, hh⟩ := nontrivial_subgroup_has_nonidentity (K := MulAction.stabilizer H a)
      (by omega)
    have bilinear_form_add_left_pointwise_product_bilinear_shift : h • a = a := hst
    have hfb : h • b = b := by
      rcases two_element_orbit_structure hab rationals_in_val_subring h with bilinear_form_sub_left | bilinear_form_sub_left
      · exact bilinear_form_sub_left.2
      · exact absurd (bilinear_form_add_left_pointwise_product_bilinear_shift.symm.trans bilinear_form_sub_left.1) hab
    exact Or.inr (Or.inl ⟨a, b, hab, two_element_orbit_structure hab rationals_in_val_subring, h, hh, bilinear_form_add_left_pointwise_product_bilinear_shift, hfb⟩)
  · refine Or.inr (Or.inr ⟨hmem, fun h => ?_⟩)
    by_cases hh : h = 1
    · exact ⟨1, by simp, by simp [hh]⟩
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := {x : X | h • x = x})
      (by rw [h2 h hh]; norm_num)
    have hst : h ∈ MulAction.stabilizer H x := hx
    have hcard := orbit_stabilizer_cardinality (H := H) x
    have h_iterate_stabilized : 1 < Nat.card (MulAction.stabilizer H x) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨h, hst⟩, 1, fun e => hh (congrArg Subtype.val e)⟩⟩
    have co_intertwining : 0 < Nat.card (MulAction.orbit H x) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, inferInstance⟩
    have hlt : Nat.card (MulAction.orbit H x) < Nat.card H := by nlinarith
    have h_algebra_map_in_e : Nat.card (MulAction.orbit H x) ∈ T.val.map f := by
      rw [← hf]
      exact Multiset.mem_map_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hf]⟩)
    have hle := h5 _ h_algebra_map_in_e
    have h_stabilizer_card : Nat.card (MulAction.stabilizer H x) ≤ 5 := by nlinarith
    refine ⟨Nat.card (MulAction.stabilizer H x), Finset.mem_Icc.mpr ⟨by omega, h_stabilizer_card⟩, ?_⟩
    have house_pow_le_pow_house := pow_card_eq_one' (G := MulAction.stabilizer H x) (x := ⟨h, hst⟩)
    exact congrArg Subtype.val house_pow_le_pow_house

end valuation_height_bounds_3
