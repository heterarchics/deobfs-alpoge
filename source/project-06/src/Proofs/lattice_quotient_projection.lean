module
public import Proofs.weierstrass_point_map
public import Proofs.weierstrass_p_identities
public import Proofs.weierstrass_p_discriminant
public import Proofs.weierstrass_addition
public import Proofs.weierstrass_addition_formula
public import Proofs.weierstrass_derivative_add
public import Proofs.weierstrass_p_derivatives_2
public import Proofs.weierstrass_laurent_limits

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma lattice_countable_valuation_height_bounds_5_4 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def lattice_special_set (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma lattice_special_set_countable (L : PeriodPair) (z : ℂ) :
    (lattice_special_set L z).Countable :=
  (lattice_countable_valuation_height_bounds_5_4 L).union (((lattice_countable_valuation_height_bounds_5_4 L).preimage (add_right_injective z)).union
    ((lattice_countable_valuation_height_bounds_5_4 L).preimage sub_right_injective))

private lemma implies_valuation_height_bounds_5_2 (hF : weierstrass_p_surjectivity_and_fiber_structure) : weierstrass_addition_formula_valuation_height_bounds_5_3 :=
  weierstrass_addition_formula_from_prerequisites (weierstrass_addition_formula_result hF weierstrassP_main weierstrass_laar_limits_result)
    (weierstrass_parametrization_main_valuation_height_bounds_5_3 weierstrassP_main
      (weierstrass_addition_formula_result hF weierstrassP_main weierstrass_laar_limits_result))

private lemma map_vanishes_on_lattice {z : ℂ} (hz : z ∈ L.lattice) : weierstrass_point_map W L z = 0 := by
  simp [weierstrass_point_map, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z))
include hW

private lemma map_nonzero_off_lattice {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrass_point_map W L z = .some _ _ (hW z hz) := by
  simp [weierstrass_point_map, hz, hW z hz]

private lemma map_periodic_mod_lattice (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    weierstrass_point_map W L (z + l) = weierstrass_point_map W L z := by
  have hX : weierstrass_x_coord_valuation_height_bounds_5_2 W L (z + l) = weierstrass_x_coord_valuation_height_bounds_5_2 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : weierstrass_y_coord_valuation_height_bounds_5_2 W L (z + l) = weierstrass_y_coord_valuation_height_bounds_5_2 W L z := by
    unfold weierstrass_y_coord_valuation_height_bounds_5_2
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * weierstrass_x_coord_valuation_height_bounds_5_2 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [map_vanishes_on_lattice hz, map_vanishes_on_lattice (add_mem hz hl)]
  · have h_eval_vanishes : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [map_nonzero_off_lattice hW hz, map_nonzero_off_lattice hW h_eval_vanishes]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma map_additive_off_exceptional (hF : weierstrass_p_surjectivity_and_fiber_structure) (z : ℂ) {t : ℂ}
    (ht : t ∉ lattice_special_set L z) :
    weierstrass_point_map W L (z + t) = weierstrass_point_map W L z + weierstrass_point_map W L t := by
  simp only [lattice_special_set, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, map_periodic_mod_lattice hW t hz, map_vanishes_on_lattice hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : weierstrass_x_coord_valuation_height_bounds_5_2 W L z ≠ weierstrass_x_coord_valuation_height_bounds_5_2 W L t := fun h ↦ hP (by simpa [weierstrass_x_coord_valuation_height_bounds_5_2] using h)
  obtain ⟨hx, hy⟩ := implies_valuation_height_bounds_5_2 hF W L z t hz ht hP
  rw [map_nonzero_off_lattice hW hs, map_nonzero_off_lattice hW hz, map_nonzero_off_lattice hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma map_fully_additive (hF : weierstrass_p_surjectivity_and_fiber_structure) (z w : ℂ) :
    weierstrass_point_map W L (z + w) = weierstrass_point_map W L z + weierstrass_point_map W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (lattice_special_set L (z + w) ∪ lattice_special_set L w ∪
      (w + ·) ⁻¹' lattice_special_set L z)ᶜ :=
    ((((lattice_special_set_countable L _).union (lattice_special_set_countable L w)).union
      ((lattice_special_set_countable L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := map_additive_off_exceptional hW hF z ht.2
  rw [← add_assoc, map_additive_off_exceptional hW hF _ ht.1.1,
    map_additive_off_exceptional hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma nonsingular_off_lattice (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL : period_pair_matches_invariants W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z) :=
  (weierstrass_bijection_from_prereqs_valuation_height_bounds_5_2 hF (discriminant_zeros_main_result hF) W L hL).1

theorem kernel_equals_lattice (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL : period_pair_matches_invariants W L) (z : ℂ) :
    weierstrass_point_map W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, map_vanishes_on_lattice⟩
  by_contra hz
  rw [map_nonzero_off_lattice (nonsingular_off_lattice hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem nonzero_image_off_lattice (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL : period_pair_matches_invariants W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z),
      weierstrass_point_map W L z = .some _ _ h :=
  ⟨_, map_nonzero_off_lattice (nonsingular_off_lattice hF hL) hz⟩

theorem additivity_main_theorem (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL : period_pair_matches_invariants W L) (z w : ℂ) :
    weierstrass_point_map W L (z + w) = weierstrass_point_map W L z + weierstrass_point_map W L w :=
  map_fully_additive (nonsingular_off_lattice hF hL) hF z w

theorem surjective_affine_map (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL : period_pair_matches_invariants W L) :
    Function.Surjective (weierstrass_point_map W L) := by
  obtain ⟨hW, hsurj⟩ := weierstrass_bijection_from_prereqs_valuation_height_bounds_5_2 hF (discriminant_zeros_main_result hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, map_vanishes_on_lattice L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [map_nonzero_off_lattice hW hz]
    subst hx hy
    rfl

noncomputable def add_monoid_hom_to_points (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL : period_pair_matches_invariants W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (weierstrass_point_map W L) (additivity_main_theorem hF hL)

end valuation_height_bounds_3
