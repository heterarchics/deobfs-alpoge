import Proofs.valuation_subring_membership_6
import Proofs.stalk_fraction_field

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve proper_morphism_affine_chart_localization

namespace valuation_subring_membership

theorem mem_projective_line {F : Type} [Field F] [CharZero F] (M : proper_integral_group_object_etale_derivations_galois_spectrum F) (y : M.X) (q : ℚ) : (q : F) ∈ M.computable_with_exp_bound y := by
  obtain ⟨h1, h2, -⟩ := generic_point_regular_function_valuation ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (section_ring_hom M.b)) q⟩

theorem valuation_subring_comap_preservation {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : proper_integral_group_object_etale_derivations_galois_spectrum F} {M' : proper_integral_group_object_etale_derivations_galois_spectrum F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, proper_morphism_affine_chart_localization.center_subring M' y (π.stalkMap y a) = i (proper_morphism_affine_chart_localization.center_subring M (π y) a)) {W : ValuationSubring F'}
    (hW : val_subring_condition M' W y) : val_subring_condition M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (one_relation_implies_mem M).1 hx
  · exact hW.1 ((one_relation_implies_mem M').2 ⟨_, h a⟩)
  · have h2 := valuation_unit_preserved_under_ring_hom W i h1
    obtain ⟨a', ha'⟩ := (one_relation_implies_mem M').1 (hW.2 _ ((one_relation_implies_mem M').2 ⟨_, h a⟩) h2)
    have h0 : i (proper_morphism_affine_chart_localization.center_subring M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (stalk_to_fraction_field_injective M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (one_relation_implies_mem M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end valuation_subring_membership
open valuation_subring_membership

theorem trivial_implication_smooth_projective (h : smooth_projective_structure) : nonempty_structure_exists := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, sieve_bound, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ sieve_bound).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (mv_polynomial_var_image A) (Function.ne_iff.2 ⟨_, elem_map_nonzero A sieve_bound false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.good_parametrization_structure (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (witt_bilinear_form A.ρ j) b) := fun j hj b =>
    valuation_of_elem_map A hj b ▸ hU _ (elem_map_nonzero A hj b)
  choose W hW using degree_sublattice_existence X
  have block_to_move_alt (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (witt_bilinear_form A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (mem_projective_line X y q)
    exact ⟨j, hj, ring_b_le_R (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := block_to_move_alt y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).mem_3 (hU j hj b) le) (algebra_map_mem_gen ha)
  have dom (y : X.X) := valuation_subring_comap_preservation (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).mem_3 (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (algebra_map_mem_gen ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := ring_b_le_R (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).mem_3 (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := degree_sublattice_existence T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (mem_projective_line T t q)
    exact ⟨j, hj, hW'.mem_3 (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := block_to_move_alt y
    obtain ⟨c, hc, le'⟩ := subalgebra_inclusion (A.good j hj) _ le
    obtain ⟨O, hO, h_comap_bound⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (val_in_ring (A.good j hj) hc)
      ((A.good j hj).local_deriv_bound b c hc).2.1.ne
    rw [ring_closure_eq_ring (A.good j hj) hc] at h_comap_bound
    exact ⟨j, hj, b, c, hc, O, (hW y).mem_3 h_comap_bound le', hO, h_comap_bound⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
