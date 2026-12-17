import Proofs.equiv_adjoint_intertwining

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic

theorem main_implication_chain_3_holds_equivalence_block_matrix_properties : main_implication_chain_3_transfer_structure_congruence := by
  intro field_descent_valuation_3 m0 k span_of_algebra_map_image trace_divisibility_and_approximation sp hx pc to_onnf_abbrev specialized_chart_implication rc D D' C C' σ α y y' y'' u v h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  obtain ⟨a, a', -, wronskian_growth_bound, -⟩ := C.wf _ _ _ _ m
  obtain ⟨b, b', -⟩ := C'.wf _ _ _ _ m'
  have ho := fun x => specialized_chart_implication D' (transfer_from_class C') σ _ _ v x (pc D' D' C' C') m'
  obtain ⟨β, log_house, -, li, action_preserves_C, z, r⟩ := index_type_constructor (T := transfer_from_class C) (T' := transfer_from_class C') m0 trace_divisibility_and_approximation hx to_onnf_abbrev (pc D D' C C') h m m' c c' t fun x p =>
    (ho _ (equiv_preserves_membership_equivalence_block_matrix_properties h.1 ((c' x).1 p y a))).imp fun _ => And.right
  obtain ⟨v', w, -⟩ := (m0 D' (transfer_from_class C') σ _ _ v m').1
  have d := ((field_descent_valuation_3 D U y).2 (t y a).1).2.1
  have im : ∀ (γ : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ), ∀ x ∈ D.X, map_to_real_x γ *ᵥ x ∈ real_span_lie (U.map γ.mulVecLin) := fun γ x p => by
    rw [span_map_eq_map_span]; exact ⟨x, (t x p).2.1, rfl⟩
  have c1 : perm_agreeing_below v (U.map α.mulVecLin) (U.map β.mulVecLin) := equiv_of_gen_map w.c (by
    rintro _ ⟨x, p, rfl⟩
    rw [mulVecLin_apply, ← rat_matrix_mul_vec_embedding, mulVec_mulVec, (equiv_iff_rational_matrix_eq wronskian_growth_bound w.c).1 li, ← mulVec_mulVec]
    exact scalar_mul_maps_span (fun z q => Submodule.mem_map_of_mem q) ((equiv_iff_span_map wronskian_growth_bound).1 action_preserves_C _ (dual_submodule_rational_iff.2 p)))
  let W := LinearMap.ker (toBilin' (transpose_relation D'.L ℝ) y'')
  have c2 := (span_of_algebra_map_image D' v v' w).2.1 (D'.exists_commute (U.map α.mulVecLin)) ((W.restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℝ).compLeft _)) fun x p => by
    have q : spectral_sl2_analytic D' (map_to_real_x α *ᵥ y) x := mem_span_iff_ad_zero.1 (coe_mem_real_span p) _ (im α y a)
    obtain ⟨x', -, l⟩ := ho x q
    have := rc D' C' σ (map_to_real_x α *ᵥ y) _ v x x' m' q l
    rw [((sp D').2 _ b).2.2 _ (equiv_preserves_invariant_subspace h.1 d) _ (im α y a) _ (coe_mem_real_span p), Complex.ofReal_zero, mul_zero, map_zero] at this
    exact ⟨x', (toBilin'_apply' _ _ _).trans (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      Complex.I_ne_zero)), l⟩
  have abs_le_one_cases : real_span_lie (D'.exists_commute (U.map β.mulVecLin)) ≤ W := real_span_le_iff.2 fun x p => by
    have := (equiv_iff_span_map w.c).1 c2 _ ((equiv_iff_span_map w.symm.c).1 (k D' v v' w _ _ c1).2.2.2.1 _ (dual_submodule_rational_iff.2 p))
    rwa [w.inv_apply_2, dual_submodule_rational_iff] at this
  have zc : y'' - map_to_real_x β *ᵥ y' ∈ real_span_lie (D'.exists_commute (U.map β.mulVecLin)) := mem_span_iff_ad_zero.2 fun x p => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact ad_real_span_closure (W := ⊥) (by rintro _ ⟨x, p, rfl⟩; exact z x p) x p
  have e : y'' = map_to_real_x β *ᵥ y' := sub_eq_zero.1 (((sp D').2 _ b').2.1 _ (by
    have := ad_self_zero (L := D'.L) (y'' - map_to_real_x β *ᵥ y')
    rwa [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mem_span_iff_ad_zero.1 zc _ (im β y' a'), sub_zero] at this) (by
    rw [fixed_subfield_def, sub_dotProduct, ← toBilin'_apply', abs_le_one_cases zc]
    exact (sub_eq_zero.2 (((sp D').2 _ b).2.2 _ (equiv_preserves_invariant_subspace log_house d) _ (im β y' a') _ zc).symm).ge))
  exact ⟨β, (r e).1, li, e⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
