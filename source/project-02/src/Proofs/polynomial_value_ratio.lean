import Proofs.pushforward_finsupp

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem poly_value_ratio_id.polynomial_value_ratio_identity (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) (la : has_derivative_axioms) (lo : has_compatible_deriv_val_axioms) {k F : Type} [Field k]
    [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F) {P : valuation_subring_data_reduced_basis_valuation k F} {z z' f : F} (hz : P.to_fin_conversion z = 1)
    (hz' : P.to_fin_conversion z' = 1) (hf : P.upper_tail_sup 1 (f * X.D z)) : P.val (f * X.D z' / z') = P.basis_enum z 1 (f * X.D z) := by
  have z0 : z ≠ 0 := fun h => by simp [h, P.valuation_alt_zero_maps_to_zero] at hz
  have h_z'_nonzero : z' ≠ 0 := fun h => by simp [h, P.valuation_alt_zero_maps_to_zero] at hz'
  obtain ⟨u, rfl⟩ : ∃ u, z' = z * u := ⟨z⁻¹ * z', by field_simp⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul h_z'_nonzero
  have hu : P.to_fin_conversion u = 0 := by
    have := cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P z u z0 u0
    omega
  have h1 := (((lo k F X 0 _ ((la k F X).2.1 f).1).2 P z hz).1 0 (by simpa using hf) 1 _
    (P.val_reduction_step cl (Or.inr hu.ge))).1
  have h2 : P.upper_tail_sup 1 (f * X.D u * u⁻¹) := by simpa using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h1 (P.integral_inv_of_unit_residue cl u0 hu)
  have h3 : P.upper_tail_sup 0 (z ^ (-1 : ℤ) * (f * X.D z)) := by
    simpa using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (n := -1) (a := z⁻¹) (Or.inr (by rw [P.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio z0, hz])) hf
  have h4 : f * X.D (z * u) / (z * u) = z ^ (-1 : ℤ) * (f * X.D z) + f * X.D u * u⁻¹ := by
    simp only [Derivation.leibniz, smul_eq_mul, zpow_neg_one]
    field_simp
    ring
  rw [h4, P.val_add_height_bound_valuation_framework cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx h3 (P.val_mono_valuation_algebraic_properties_3 zero_le_one h2),
    (P.val_eq_zero_iff_nonunit cl (P.val_mono_valuation_algebraic_properties_3 zero_le_one h2)).2 h2, add_zero, (co k F X P z hz).2.2.2.2.2.2.1 _ h3,
    (co k F X P z hz).2.2.1]
  rfl

theorem lattice_reduction_axioms_implication_chain : prop_n_lattice_reduction_core := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr co la lo _ rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM D hD
  refine ⟨2 + ∑ i, 2 * (S.d i).natAbs, fun N hN f hf hr => ?_⟩
  have hz : ∀ x ∈ D, x.to_fin_conversion (reduced_coordinate M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  have hE : ∀ x, (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) x ≠ 0 → M.sp x ∉ S.count_in_N := fun x hx => by
    rw [evaluation_of_finite_sum_of_singles] at hx
    exact hD.2.1 x (by by_contra h; exact hx (if_neg h))
  have h3 : ∀ i, 0 < (-1 - 1) * S.d i + (M.push (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) i).degree_2 := fun i => by
    obtain ⟨x, hx, hi⟩ := hD.2.2 i
    have e1 := Finset.single_le_sum (f := fun x => if (M.sp x).1 = i then (N : ℤ) - 1 else 0)
      (fun _ _ => by split_ifs <;> omega) hx
    have e2 := Finset.single_le_sum (f := fun i => 2 * (S.d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [push_component_sum, finsupp_sum_filter D _ fun x => (M.sp x).1 = i]
    simp only [if_pos hi] at e1
    omega
  have h4 := Finset.sum_pos (fun i _ => h3 i) (Finset.univ_nonempty_iff.2 S.pos)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, push_total_sum_eq, convolution_shift_identity_witt_vector_measure.degree L Ω F t ht X b S M hM.pre] at h4
  obtain ⟨w, hw, frame_derivative_formula, hrf⟩ := (push_rank_formula cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr ht hg hM (-1) _ ∅ hE (by simp) (by simp) (fun i _ => h3 i) h4).2 f
    (Submodule.subset_span ⟨fun i => (frame_R_characterization cl).2 fun P => by
      have h := (valuation_shift_by_K co (hf ⟨i, P⟩).1 _ _).2 (hf ⟨i, P⟩).2
      refine P.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) h
      rw [Finsupp.add_apply, push_sum_singles_eval M hD.1 _ ⟨i, P⟩, Finsupp.smul_apply, (convolution_shift_identity_witt_vector_measure.skel L S).2.1]
      split_ifs with c1 c2 c2
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c2
        exact absurd c1 (e ▸ hD.2.1 x hx)
      all_goals simp, fun β hβ => by
      have key : ∀ γ ∈ S.count_in_N, γ.2.val (f γ.1 * S.gen γ ^ (-1 : ℤ)) = degree_limsup_at_epsilon S f (reduction_map_lattice_reduction_core M) γ := fun γ hγ => by
        have h := (hf γ).2
        rw [if_neg fun c => by
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c
          exact hD.2.1 x hx (e ▸ hγ), if_pos hγ] at h
        rw [galois_frame_structure.gen, if_pos hγ, zpow_neg_one, inv_div, ← mul_div_assoc]
        exact poly_value_ratio_id.polynomial_value_ratio_identity cl co la lo _ (hf γ).1 (γ.2.valuation_uniformizer_val cl.h_val_surjective) h
      rw [key β hβ, key _ (S.action_membership_equiv.2 hβ), eq_neg_of_add_eq_zero_left (hr β hβ)]
      simp⟩)
  refine ⟨w, (iff_region_membership cl co hz w).2 hw, fun i => by simpa [reduction_problem_data.minimal_bound_implies_main] using frame_derivative_formula i, ?_⟩
  rw [← hrf]
  funext i
  simp [lifted_derivation_action_lattice_reduction_core_3, reduction_problem_data.scaled_reduction]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
