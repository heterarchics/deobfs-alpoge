module
public import Proofs.weighted_homogeneous_substitution

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype

namespace fourth_implication

theorem bounded_algebraic_dependence_degree_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem nonvanishing_implies_component_nonzero {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : hilbert_irreducibility_data s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem main_result_internal (hC : degree_bound_algebra) (hS : auxiliary_statement) (hE : germ_transfer_statement)
    (hH : height_inequality_statement_admissible_structure_main_existence) : fourth_implication := by
  intro formally_smooth_3 G G' hL hT hSB h_one_le_prod E s ρ b ι α β γ _ _ _ _ _ w θ u v T bounded_submodule_family hcard hy h1 hu boolean_component_weight h_4 F _ _ x total_coeff_degree hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := h_one_le_prod E s ρ ι α β γ w θ u v T bounded_submodule_family (by omega) hy h1 hu boolean_component_weight
  have h_intro_8 := formally_smooth_3 ι α β γ E.K s (G s) ρ b n w θ u v π h1 h_4
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine bounded_algebraic_dependence_degree_monotone (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 bounded_submodule_family hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.le_iterate_self 1 s) le_rfl
    exact ((hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 3 h2).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, pair_weight_measure_pos, hnum⟩ := π.surjective_cover F x hx hoff
  obtain ⟨i₀, j₀, existence_special_eigenvector⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, h_linear_map_3, -⟩ := existence_special_eigenvector F t y (Units.mk0 _ hΔ) rfl pair_weight_measure_pos
  simp only [hx', Option.elim, one_mul] at hunit h_linear_map_3
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have cons_le_sum_pairs : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have homogeneous_poly_deriv_at_zero : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, pair_weight_measure_pos, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have height_of_finite_family_nonneg : t ≠ 0 := nonvanishing_implies_component_nonzero π hΔ pair_weight_measure_pos (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have nat_degree_bound_6 : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h_witness_15 := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm h_intro_8
  have h_intro_76 := hC ι α β γ E.K (G s) ρ n (s + 1)
    (bound_exponent_admissible_structure_main_existence (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have sum_nonneg_2 := hSB _ 1 (s + 1) _ _ _ h_intro_76 one_pos (by omega) (by omega) (by omega) h_witness_15 s ρ (by omega)
  have h_nonneg_3 : (π.span_set (s + 1)).cone_combined_map t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.span_set (s + 1)).I, aeval ((π.span_set (s + 1)).cone_combined_map t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [h_nonneg_3]
    erw [map_mul, substitute_eval_commutes, pair_weight_measure_pos, mul_zero]
  have h_witness_51 : ∃ c, aeval ((π.span_set (s + 1)).cone_combined_map t fun _ => y) ((π.span_set (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [h_nonneg_3]
    show aeval _ (rename Sum.inl π.Δ * substitute_var_to_new_variable (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, substitute_eval_commutes, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ homogeneous_poly_deriv_at_zero
  have hW : (fun f => aeval ((π.span_set (s + 1)).cone_combined_map t fun _ => y) ((π.span_set (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [h_nonneg_3]
    show aeval _ ((substitute_var_to_new_variable (π.num (some (v f.1))) * substitute_var_to_new_variable (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, substitute_eval_commutes, substitute_eval_commutes, hnum, hnum]
    rfl
  have hB := sum_nonneg_2 F F total_coeff_degree t (fun _ => y) hrel h_witness_51 height_of_finite_family_nonneg
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (bound_exponent_admissible_structure_main_existence (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => cons_le_sum_pairs (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [h_linear_map_3 j]; simp [weighted_product_term]) hB
  have s1 : s ≤ G^[1] s := hG.le_iterate_self 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.g_lower_bound_linear s)
  have degree_formula_local_embedding_approximation : 1000 ≤ G^[2] s := hG.thousand_le_double_iterate s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have hd_one_one : G (bound_exponent_admissible_structure_main_existence (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.two_pow_le_next_iterate g1
    have e2 : s + 1 ≤ G^[2] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings s1 (le_trans (by norm_num) c1)
    have eval_rename_sum_inr_eq_aeval_map : b * (s + 1) ≤ G^[3] s := hG.dual_scalar_mul_le (U (le_trans (by omega) s1) (by norm_num)) e2
    have bounded_rational_projection_from_linear_map : π.F.natDegree * π.wt ≤ G^[2] s := hG.dual_scalar_mul_le (nat_degree_bound_6.trans g1) (hwt.trans g1)
    have bounded_height_and_index_main_implication : s + 2 ^ G s ≤ G^[3] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (U s1 (by norm_num)) e1
    have nonzero_weight_existence_main_implication_chains_2 : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings bounded_height_and_index_main_implication eval_rename_sum_inr_eq_aeval_map
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings nonzero_weight_existence_main_implication_chains_2 (U bounded_rational_projection_from_linear_map (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.dual_scalar_mul_le (le_trans (by norm_num) degree_formula_local_embedding_approximation) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings f1 (U (le_trans (by norm_num) degree_formula_local_embedding_approximation) (by norm_num))
    have parametric_hypotheses_imply_cardinality_bound : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.two_pow_q_le_C f2 (U (le_trans (by norm_num) degree_formula_local_embedding_approximation) (by norm_num))
    have pair_four_eq_and : s + 1 + 1 ≤ G^[3] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings e2 (le_trans (by norm_num) degree_formula_local_embedding_approximation)
    have pair_five_eq_ex : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.dual_scalar_mul_le (U pair_four_eq_and (by norm_num)) (U parametric_hypotheses_imply_cardinality_bound (by norm_num))
    have G_property_6 : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.two_pow_le_next_iterate pair_five_eq_ex
    have G_property_7 : card γ * card α ≤ G^[2] s := hG.dual_scalar_mul_le (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : bound_exponent_admissible_structure_main_existence (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (U G_property_7 (by norm_num)) G_property_6
    have hN := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hcone (U hp0 (by norm_num))
    have h_sub_ne_zero := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hN (U s1 (by norm_num))
    have eval_sum_result := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_sub_ne_zero (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.apply_G_le_next_iterate eval_sum_result
  generalize G (bound_exponent_admissible_structure_main_existence (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK hd_one_one
  have logHeight_nat_bound : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have ceiling_quotient_formula : s * (s * s) ≤ G^[3] s := hG.dual_scalar_mul_le (U s1 (by norm_num)) (hG.dual_scalar_mul_le s1 s1)
    have action_intertwines_real : 2 * (s * (s * s)) ≤ G^[4] s := hG.dual_scalar_mul_le (le_trans (by norm_num) (U degree_formula_local_embedding_approximation (by norm_num))) ceiling_quotient_formula
    have unit_shift_lemma : 2 * (G s + 1) ≤ G^[3] s :=
      hG.dual_scalar_mul_le (le_trans (by norm_num) degree_formula_local_embedding_approximation) (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings g1 (le_trans (by norm_num) c1))
    have pair_four_eq_neg_2 : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hd_one_one (U action_intertwines_real (by norm_num))
    have pair_five_eq_inv : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings pair_four_eq_neg_2 (U unit_shift_lemma (by norm_num))
    have bounded_isotropic_set_cardinality := hG.dual_scalar_mul_le (U s1 (by norm_num)) pair_five_eq_inv
    exact (bounded_isotropic_set_cardinality.trans (hG.lift_iterate_monotone (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have h_antidiag_card_bound : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast h_antidiag_card_bound)
  have q_times_H1_times_exp_le_H1_pi : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have relative_measure_of_cell_submodule : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have H1_pi_plus_terms_le_exp_T : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast total_coeff_degree) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast logHeight_nat_bound

end fourth_implication

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
