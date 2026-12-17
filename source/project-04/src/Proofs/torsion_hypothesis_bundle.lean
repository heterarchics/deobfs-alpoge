module
public import Proofs.eisenstein_weierstrass_rho
public import Proofs.weierstrass_eigenvalue_bound
public import Proofs.elliptic_isogeny_lift
public import Proofs.weierstrass_j_invariant
public import Proofs.j_invariant_base_change
public import Proofs.gl2_subgroup_trichotomy
public import Proofs.gl2_subgroup_covering
public import Proofs.weierstrass_torsion_criterion

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

theorem main_hypothesis_bundle_j_invariant_torsion_2 : main_hypothesis_bundle_j_invariant_torsion_3 := by
  intro h_equivariant_perm h_module rank_bound_inequality mul_ineq B hB F _ _ W p hΔ h_span_insert hp p_ge_five h_derivation_kernel d_pow_d_pos h_det_norm_lower_bound
  have : Fact p.Prime := ⟨hp⟩
  have sieve_bound := weierstrass_invariant_j_nonzero hΔ h_span_insert
  have hj₁ := weierstrass_invariant_j_ne_1728 hΔ h_span_insert
  have h_prime_ideal_spec := base_changed_curve_nonsingular sieve_bound hj₁
  obtain ⟨eval_at_point_derivation_wronskian_galois_invariance, h_intro_65, -⟩ := h_equivariant_perm (j_invariant_adjoin_field W) (curve_over_j_field W) p h_prime_ideal_spec (by omega)
  obtain ⟨h_finset_exists, euler_eval_in_span_2, ρ, hrel, bounded_dep_constant⟩ :=
    isogeny_lift_with_galois_action h_module h_prime_ideal_spec hΔ (j_invariant_maps_back sieve_bound hj₁) sieve_bound hj₁ h_intro_65
  have exp_upper_bound : finrank (j_invariant_adjoin_field W) F ≤ finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ (j_invariant_adjoin_field W) F]
    exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  refine ⟨j_invariant_adjoin_field W, inferInstance, inferInstance, curve_over_j_field W, j_field_finite_rank_bound W, h_prime_ideal_spec,
    j_invariant_base_change_preserves_property h_prime_ideal_spec hΔ (j_invariant_maps_back sieve_bound hj₁) h_span_insert, j_invariant_generates_adjoin sieve_bound hj₁, ?_⟩
  have hG : ((galois_to_gl_hom_j_invariant_torsion h_intro_65).comp ρ).range ≤ (galois_to_gl_hom_j_invariant_torsion h_intro_65).range := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, rfl⟩
  rcases gl2_subgroup_trichotomy_j_invariant_torsion rank_bound_inequality mul_ineq p_ge_five (galois_to_gl_hom_j_invariant_torsion h_intro_65).range with sl_condition | ⟨J, h_witness_105, left_kernel_of_one_minus_eps, h_j_le_span⟩ | ⟨H, v, fatou_component, hHG, aeval_vanishes⟩
  · refine absurd (sl2_covered_implies_mod_p euler_eval_in_span_2 (sl2_covering_implies_containment rank_bound_inequality p_ge_five fun g => ?_)) h_det_norm_lower_bound
    have sl_range_le : (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range ≤
        (galois_to_gl_hom_j_invariant_torsion h_intro_65).range := by
      rintro _ ⟨g, rfl⟩
      exact sl_condition g
    have hlt : ((galois_to_gl_hom_j_invariant_torsion h_intro_65).comp ρ).range.relIndex
        (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p :=
      lt_of_le_of_lt (Subgroup.relIndex_le_of_le_right sl_range_le Subgroup.index_ne_zero_of_finite) (by omega)
    obtain ⟨σ, hσ⟩ := subgroup_containing_SL2_is_full rank_bound_inequality p_ge_five _ hlt g
    rw [MonoidHom.comp_apply] at hσ
    rcases bounded_dep_constant σ with h | h
    · exact Or.inl ⟨σ, h ▸ hσ⟩
    · exact Or.inr ⟨σ, by rw [← hσ, h, neg_neg]⟩
  · exact weierstrass_curve_extra_torsion_criterion h_intro_65 h_witness_105 left_kernel_of_one_minus_eps h_j_le_span
  · exfalso
    have le_of_kernel : ∀ g ∈ H ⊔ Subgroup.zpowers (-1), ∃ c : ZMod p,
        (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v := by
      intro g hg
      rcases gl2_sup_zpowers_neg_one_membership.mp hg with hg | hg
      · exact aeval_vanishes g hg
      · obtain ⟨c, hc⟩ := aeval_vanishes _ hg
        refine ⟨-c, ?_⟩
        rw [Units.val_neg, Matrix.neg_mulVec] at hc
        rw [neg_smul, ← hc, neg_neg]
    have hS : H.comap ((galois_to_gl_hom_j_invariant_torsion h_intro_65).comp ρ) ≤ (H ⊔ Subgroup.zpowers (-1)).comap (galois_to_gl_hom_j_invariant_torsion euler_eval_in_span_2) := by
      intro σ hσ
      rw [Subgroup.mem_comap, MonoidHom.comp_apply] at hσ
      rw [Subgroup.mem_comap, gl2_sup_zpowers_neg_one_membership]
      rcases bounded_dep_constant σ with h | h
      · exact Or.inl (h ▸ hσ)
      · rw [h] at hσ
        exact Or.inr hσ
    have hidx : ((H ⊔ Subgroup.zpowers (-1)).comap (galois_to_gl_hom_j_invariant_torsion euler_eval_in_span_2)).index ≤ 60 := by
      refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) (Subgroup.index_dvd_of_le hS)) ?_
      · rw [Subgroup.index_comap]
        exact Subgroup.index_ne_zero_of_finite
      · rw [Subgroup.index_comap]
        exact le_trans (Subgroup.relIndex_le_of_le_right hG Subgroup.index_ne_zero_of_finite) hHG
    have hm : finrank ℚ F * ((H ⊔ Subgroup.zpowers (-1)).comap (galois_to_gl_hom_j_invariant_torsion euler_eval_in_span_2)).index ≤
        60 * finrank ℚ F ^ 2 := by
      have h1 : 1 ≤ finrank ℚ F := Module.finrank_pos
      calc _ ≤ finrank ℚ F * 60 := Nat.mul_le_mul_left _ hidx
        _ ≤ 60 * finrank ℚ F ^ 2 := by nlinarith
    have := eigenvalue_bound_on_weierstrass_curve hB hΔ h_span_insert euler_eval_in_span_2 _ fatou_component le_of_kernel hm
    omega

end valuation_height_bounds_4.entropy_structure
