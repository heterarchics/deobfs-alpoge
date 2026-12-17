module

public import Proofs.valuation_approximation_property_2

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting_2.ramification_data_hahn_series_order_ramification
open main_implication_framework cone_color_count

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : ramification_data_hahn_series_order_ramification P Z Ω)

theorem extension_exists : ∃ ψ : poly_functional ℚ (P ⊕ Z) → ℝ, multiplicative_submultiplicative ψ ∧ (∀ W : poly_functional ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : valuation_data_entropy_decomposition_determinant_3 P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (pairwise_sup_bound (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : poly_functional ℚ (P ⊕ Z), subexponential_approximation D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : poly_functional ℚ (P ⊕ Z), entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence U.f (1 * U).f := fun U =>
    entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : poly_functional ℚ (P ⊕ Z), entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence (1 * U).f U.f := fun U =>
    entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (nu_is_monotone_order_dual_approximation (D := D)).span_scaled_image nu_one_eq_one
    {r | (∃ W : poly_functional ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : valuation_data_entropy_decomposition_determinant_3 P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, pairwise_sup_bound (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : poly_functional ℚ (P ⊕ Z), subexponential_approximation D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact nu_mul_le (D.u_eq_exp_of_nonzero hW ▸ Real.exp_pos _) fun r hr => (hr.residue_map_abbrev (drop U)).comp_smul_2 W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.phi_positivity _)]
        exact nu_mul_le (inv_pos.2 (D.phi_positivity _)) fun r hr =>
          ((hr.residue_map_abbrev (move.add_params (entropy_decomposition_determinant.approximation_data_structure_inner_product_convergence.id_2 U.f))).inv_phi_mul (push_nonzero hx _)).residue_map_abbrev (pad U)
      · exact le_nu_of_lower_bound fun r hr => nu_le_dim (def_approximation_property_valuation_approximation_2.equivalence_preserves_valuation_approximation_2 h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem extension_dominates_weighted_entropy : ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.cell_lifting_data D.O ∧ G.reindex_T Sum.inl = D.F ∧ ∀ x, G.val x ≤ step_mean D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, infimum_related_value⟩ := D.extension_exists
  obtain ⟨G, hG⟩ := valuation_class_entropy_decomposition_determinant_2.log_from_psd hψ
  have hpos : ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), x.T ≠ 0 → 0 < ψ (pairwise_sup_bound (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero hx x.y)
    one_pos.trans_le (hψ.lam_ge_1 _ t ht)
  have h_min_spec : ∀ {Q : Type} (H : valuation_class_entropy_decomposition_determinant_2 Q) (x : valuation_data_entropy_decomposition_determinant_3 Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (mk_valuation_data_entropy_decomposition_determinant T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.loc_scale _ D.G_positivity.le).val x ≤ step_mean D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (h_min_spec _ x hx).trans_le (weighted_entropy_sum_nonneg_weighted_entropy_extension _ _ D.nonneg x)
    rw [valuation_class_entropy_decomposition_determinant_2.scaling_val, hG, ← le_div_iff₀' D.G_positivity, ← weighted_entropy_sum_invariance, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (push_nonzero hx _)).trans_eq (D.u_eq_exp_of_nonzero (push_nonzero hx _))
  refine ⟨G.loc_scale _ D.G_positivity.le, valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.loc_scale (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    valuation_class_entropy_decomposition_determinant_2.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.F_eval_eq_val x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main S y fun v => isEmptyElim v, G.main_conclusion_from_eleven_hypotheses_integral_section_main T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (mk_valuation_data_entropy_decomposition_determinant S y) hS) (infimum_related_value _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (h_min_spec _ x hx).trans_le (valuation_class_entropy_decomposition_determinant_2.nonneg_order_subring _ x)
    show _ ≤ D.G * G.val (mk_valuation_data_entropy_decomposition_determinant x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.G_positivity, Real.le_log_iff_exp_le (hpos (mk_valuation_data_entropy_decomposition_determinant x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end entropy_decomposition_determinant.weighted_sum_splitting_2.ramification_data_hahn_series_order_ramification
