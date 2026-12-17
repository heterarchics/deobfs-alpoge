module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def lattice_quotient_projection
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def lattice_special_set (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma lattice_countable_valuation_height_bounds_5_4 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma lattice_special_set_countable (L : PeriodPair) (z : ℂ) :
    (lattice_special_set L z).Countable :=
  (lattice_countable_valuation_height_bounds_5_4 L).union (((lattice_countable_valuation_height_bounds_5_4 L).preimage (add_right_injective z)).union
    ((lattice_countable_valuation_height_bounds_5_4 L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z))

private lemma projection_lattice_points_zero {z : ℂ} (hz : z ∈ L.lattice) : lattice_quotient_projection hW z = 0 := by
  simp [lattice_quotient_projection, hz]

private lemma projection_lattice_periodic (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    lattice_quotient_projection hW (z + l) = lattice_quotient_projection hW z := by
  have hX : weierstrass_x_coord_valuation_height_bounds_5_2 W L (z + l) = weierstrass_x_coord_valuation_height_bounds_5_2 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : weierstrass_y_coord_valuation_height_bounds_5_2 W L (z + l) = weierstrass_y_coord_valuation_height_bounds_5_2 W L z := by
    unfold weierstrass_y_coord_valuation_height_bounds_5_2
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * weierstrass_x_coord_valuation_height_bounds_5_2 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [projection_lattice_points_zero hW hz, projection_lattice_points_zero hW (add_mem hz hl)]
  · have h_eval_vanishes : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [lattice_quotient_projection, hz, h_eval_vanishes, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma projection_additive_outside_special_set (hF : weierstrass_p_surjectivity_and_fiber_structure) (h_module_ext : weierstrass_addition_formula_valuation_height_bounds_5_3) (z : ℂ) {t : ℂ}
    (ht : t ∉ lattice_special_set L z) :
    lattice_quotient_projection hW (z + t) = lattice_quotient_projection hW z + lattice_quotient_projection hW t := by
  simp only [lattice_special_set, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, projection_lattice_periodic hW t hz, projection_lattice_points_zero hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : weierstrass_x_coord_valuation_height_bounds_5_2 W L z ≠ weierstrass_x_coord_valuation_height_bounds_5_2 W L t := fun h ↦ hP (by simpa [weierstrass_x_coord_valuation_height_bounds_5_2] using h)
  obtain ⟨hx, hy⟩ := h_module_ext W L z t hz ht hP
  simp only [lattice_quotient_projection, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma projection_additive (hF : weierstrass_p_surjectivity_and_fiber_structure) (h_module_ext : weierstrass_addition_formula_valuation_height_bounds_5_3) (z w : ℂ) :
    lattice_quotient_projection hW (z + w) = lattice_quotient_projection hW z + lattice_quotient_projection hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (lattice_special_set L (z + w) ∪ lattice_special_set L w ∪
      (w + ·) ⁻¹' lattice_special_set L z)ᶜ :=
    ((((lattice_special_set_countable L _).union (lattice_special_set_countable L w)).union
      ((lattice_special_set_countable L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := projection_additive_outside_special_set hW hF h_module_ext z ht.2
  rw [← add_assoc, projection_additive_outside_special_set hW hF h_module_ext _ ht.1.1, projection_additive_outside_special_set hW hF h_module_ext w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem weierstrass_homomorphism_surjectivity_fiber : weierstrass_homomorphism_from_prereqs := by
  intro hF hC h_module_ext W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (lattice_quotient_projection hW) (projection_additive hW hF h_module_ext), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, projection_lattice_points_zero hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, lattice_quotient_projection, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [projection_lattice_points_zero hW hz, hz]
    · simp [lattice_quotient_projection, hz, Point.some_ne_zero]
  · intro z hz
    simp [lattice_quotient_projection, hz, Point.xRep_some, weierstrass_x_coord_valuation_height_bounds_5_2]

end valuation_height_bounds_4
