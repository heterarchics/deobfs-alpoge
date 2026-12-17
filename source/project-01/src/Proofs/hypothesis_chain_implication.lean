import Proofs.equiv_polynomial_axioms

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace ideal_saturation_main_theorems.E

theorem chain_of_four_hypotheses_implies_conclusion_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → span_characterization_ideal_saturation_main_theorems → nonvanishing_determinant_existence_main_implication_chain_5 → valuation_subring_transfer_main_implication_chain_5 := by
  rintro full_closure_structure_instance - substitution_hom ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 holds_commutation_under_algebra_map => ⟨(st σ).1, fun O theta_term_vanishing_ideal_cone_geometry ⟨pr, ex_mem_degree_sum⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq theta_term_vanishing_ideal_cone_geometry
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (witt_ideal d (map O.subtype F₀)).comap (map O.subtype) = saturation_2 (gen (logHeight_sum_bound d F₀)) := Ideal.ext fun f => by
    rw [ex_mem_degree_sum.cut, show {g | g ∈ (witt_ideal d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (logHeight_sum_bound d F₀)) : Set (exponential_map_posdef N O)) from Set.ext fun g => (substitution_hom s N n d a b L O F₀ holds_commutation_under_algebra_map pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (logHeight_sum_bound d F₀)) : Set (exponential_map_posdef N O)) = gen (logHeight_sum_bound d F₀) from
        Submodule.span_span_of_tower O (exponential_map_posdef N O) _]
    rfl
  rw [e] at ex_mem_degree_sum
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (full_closure_structure_instance.matrix_substitution_polynomial s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := ex_mem_degree_sum.canonical
    obtain ⟨w, c, period_matrix_col0, period_matrix_col1, -⟩ := (((full_closure_structure_instance.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((full_closure_structure_instance.gen N O _ _).1 k φ x).2 o).2 n w ⟨period_matrix_col0, period_matrix_col1⟩).2.1
  · have e2 : saturation_2 ((saturation_2 (gen (logHeight_sum_bound d F₀))).map (map (residue O))) = witt_ideal d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (full_closure_structure_instance.logHeight_sum_bound s N d).1
      rw [witt_ideal, show logHeight_sum_bound d (map (residue O) F₀) = span_2 (residue O) (logHeight_sum_bound d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, span_2, coeff_map, coeff_map, ht], ((full_closure_structure_instance.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((full_closure_structure_instance.sat N _ _).2.2.1 _ ((full_closure_structure_instance.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (full_closure_structure_instance.sat N _ _).2.1.le)
        ((full_closure_structure_instance.sat N _ _).2.2.1 _ (Ideal.map_mono (full_closure_structure_instance.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans theta_term_vanishing_ideal_cone_geometry)) a0 holds_commutation_under_algebra_map.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans holds_commutation_under_algebra_map.additive_map_vanishes_on_closure)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((full_closure_structure_instance.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b ex_mem_degree_sum)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end ideal_saturation_main_theorems.E
