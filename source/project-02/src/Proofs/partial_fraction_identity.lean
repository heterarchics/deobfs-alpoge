import Proofs.nonarch_valuation_approx

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open target_witness_existence (ideal_sheaf_data_infimum)

private theorem residue_field_morphism {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem alias_lift_main_theorem : lift_from_setup_hypotheses := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.def_X
  have m_condition_existence_2 := (o.valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB E.X b S M hM).1
  have g_at_base : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using m_condition_existence_2.1.ne β
  have x0 := separates_points_by_algebra_maps.nonzero_valuation_approximation_existence (P := P) hM
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := separates_points_by_algebra_maps.prod_mk_2 (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (ideal_sheaf_data_infimum M P ε) fun _ => rfl
    obtain ⟨m1, -, double_poly_map⟩ := ((o.valuation_extension_property_via_adjoin.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ m_condition_existence_2.1
    rw [show (fun β => G β / M.gen E.X β * ideal_sheaf_data_infimum M P ε β ^ k β) =
      (fun β => G β * ideal_sheaf_data_infimum M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (double_poly_map i).2.1
    have := (m_condition_existence_2.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, solution_point_data M P β V → (W, σ) - σ • (lam β, 1) ∈ span_scaled_image V (G β * par_or_unit M P β ^ k β)
      (insert ((par_or_unit M P β ^ 2)⁻¹ • up F (prime_subgroup P io (1 : Fin ρ → Ω) β)) (submodule_of_sub F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := aeval_ring_hom_transcendence_composite_result σ hσ
    have theta_term_vanishing_ideal_cone_geometry := separates_points_by_algebra_maps.valuation_of_equals_one_valuation_approximation_existence_2 hM hP.sub hε
    have q0 : ∀ β, ideal_sheaf_data_infimum M P ε β ≠ 0 := fun β h => by simpa [h] using theta_term_vanishing_ideal_cone_geometry β
    have ite : ∀ β j, algebraMap Ω F (prime_subgroup P io 1 β j) = if (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.H_dominates_image β ∈ P <;> by_cases h' : j = io β <;> simp [prime_subgroup, h, h']
    choose W hW using fun j => separates_points_by_algebra_maps.approximation_existence_with_valuation_bound o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (par_or_unit M P β * ideal_sheaf_data_infimum M P ε β) * algebraMap Ω F (prime_subgroup P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.iterated_99_composition, ite, ite, hA.H_dominates_image]
        simp only [local_ideal_axiom.conj_membership_equiv]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.H_dominates_image β)
          have a3 := q0 β
          rw [(o.k.loc.cond_reduced_basis_2 L Ω F t hB E.X b S M hM β (local_ideal_axiom.closed_under_conj hP.sub h.1)).1]
          simp only [par_or_unit, ideal_sheaf_data_infimum, S.involution_is_identity, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact residue_field_morphism hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := g_at_base β
        have a3 := hR.1.ne β
        have a_le_t_minus_invR_times_J_with_Q := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (par_or_unit M P β * ideal_sheaf_data_infimum M P ε β) * algebraMap Ω F (prime_subgroup P io 1 β j) -
            σ * f j = G β * (ideal_sheaf_data_infimum M P ε β ^ k β * (σ / (G β / M.gen E.X β * ideal_sheaf_data_infimum M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (par_or_unit M P β * ideal_sheaf_data_infimum M P ε β) * algebraMap Ω F (prime_subgroup P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, theta_term_vanishing_ideal_cone_geometry, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.of_target β j) ?_))
        rw [ite]
        split_ifs <;> simp [theta_term_vanishing_ideal_cone_geometry, separates_points_by_algebra_maps.valuation_of_equals_one_valuation_approximation_existence_3 hM, local_ideal_axiom.valuation_one_or_neg_one_eq_one _ hε])
      (((S.count_in_N.finite_toSet.biUnion fun β _ => separates_points_by_algebra_maps.norm_bound_term o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (par_or_unit M P β * ideal_sheaf_data_infimum M P ε β) * algebraMap Ω F (prime_subgroup P io 1 β j))).union ((separates_points_by_algebra_maps.norm_bound_term o.k σ).union
        ((separates_points_by_algebra_maps.norm_bound_term o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.count_in_N
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.valuation_ring_char Ω F] at c hx
        have a1 := (hC.valuation_ring_char Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.valuation_ring_char Ω F x _).2 (.inr (((o.k.loc.eval_term L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.place_product_bound x.R j ∈ x.R := by
          unfold Ext.place_product_bound
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have a_le_t_minus_invR_times_J_with_Q := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (g_at_base _), sub_sub_cancel] at a_le_t_minus_invR_times_J_with_Q
        rw [ite, if_neg fun h => hn (local_ideal_axiom.closed_under_conj hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 a_le_t_minus_invR_times_J_with_Q))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (span_scaled_image V (G β * par_or_unit M P β ^ k β) (insert ((par_or_unit M P β ^ 2)⁻¹ • up F (prime_subgroup P io (1 : Fin ρ → Ω) β))
      (submodule_of_sub F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => scaled_span_contains_rescaled a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have double_poly_map : σ * ε * M.gen E.X β / (par_or_unit M P β * ideal_sheaf_data_infimum M P ε β) * par_or_unit M P β ^ 2 / (G β * par_or_unit M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (local_ideal_axiom.one_or_neg_one_in_M M β hε))) (pow_mem (separates_points_by_algebra_maps.ratio_in_subspace hM hε hV) n)
      have a1 := x0 β
      have a2 := g_at_base β
      have a3 := hR.1.ne β
      have a_le_t_minus_invR_times_J_with_Q := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (scaled_span_contains_rescaled a0 double_poly_map (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← j_cusp_form_discriminant_decay β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
