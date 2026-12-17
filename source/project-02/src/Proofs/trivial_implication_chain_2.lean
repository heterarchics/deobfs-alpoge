import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem implication_chain_trivial : setup_skeleton_separation_implies_chart_sum_formula := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have hV := hM.tocompatible_valuation_axioms
  have hW := hc.verts
  have injective_power_product_identity := (K.valuation_implication L Ω F t hB X b).2
  have g1 := fun i => (injective_power_product_identity S M.tovaluation_reduction_data_reduced_basis_valuation hV i).2.1
  have g2 := (injective_power_product_identity _ _ hW ()).2.1
  obtain ⟨coeff_in_ring_if_nonzero, nat_cast_le_X_pow, h_nat_cast_le, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨thue_siegel_alternative_with_bad_reduction, thue_siegel_alternative_with_valuation_exponents, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.max_distance.2 hβ
  have h_c0_ne_zero : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at h_nat_cast_le
  obtain ⟨h_x_ne_zero, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, c0_nonneg, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.H_dominates_image β)).2.2.1
  have hy0 : M.par (S.H_dominates_image β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : valuation_subring_condition_Frame b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : valuation_subring_data_reduced_basis_valuation L (C.extend_system.K ()) := C.pt l
  let φ : F → ℤ := fun a => root_set_of_polynomial (fun x => M.Over x β ∧ C.τ x = l) a - (C.to_fiber_data.o Ω () P a +
    (if l = none then M.tovaluation_reduction_data_reduced_basis_valuation.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.tovaluation_reduction_data_reduced_basis_valuation.o Ω (S.H_dominates_image β).1 (S.H_dominates_image β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.to_fiber_data.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.b_algebraMap_le_one r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have eval_one_neg_three_sum_twelve : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.red_sub (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.unit_determinant.le ((hz.val_eq_b_on_algebra_map _).le.trans hb)
      have h2 := hW.red_algebraMap_omega (i := ()) (b.b_algebraMap_le_one r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have eval_one_plus_three_sum_twelve := hW.order_unfold hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at eval_one_plus_three_sum_twelve
    have eval_zero_neg_poly_eq_t_minus_three_sq : C.to_fiber_data.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).to_fin_conversion (C.X.x - algebraMap L C.K r) :=
      eval_one_plus_three_sum_twelve.trans (congrArg _ eval_one_neg_three_sum_twelve)
    rw [eval_zero_neg_poly_eq_t_minus_three_sq]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := valuation_vanishes_on_polynomial_expression φ ?_ he0 hx0 hu.map_ne_zero_2 k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.order_unfold hC hR _ he₁, ← hV.order_unfold hC hR _ he₂]
    have := hW.order_unfold hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, finitely_supported_sum_multiplicative hC _ ha ha', hV.order_multiplicative_valuation_order_reduction hC hR (g1 _) _ ha ha', hW.order_multiplicative_valuation_order_reduction hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.order_algebra_map_zero hC hR _ he0, hW.order_algebra_map_zero hC hR P he0,
      finitely_supported_sum_vanishes fun x _ => hC.trivial_on_base _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.order_multiplicative_valuation_order_reduction hC hR (g1 _) (S.H_dominates_image β).2 hx0 hy0
    rw [hxy, hV.order_algebra_map_zero hC hR _ c0_nonneg, hV.order_unit_valuation hC hR _ hy1, (hM.par (S.H_dominates_image β)).2.1] at h2
    have derivation_pair_in_closure := finitely_supported_sum_vanishes (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => thue_siegel_alternative_with_valuation_exponents hβ x hx.1
    simp only [φ, h1, hV.order_unit_valuation hC hR _ h_nat_cast_le, hx1, derivation_pair_in_closure]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have primrec_snd_unpair := hu.2 (S.H_dominates_image β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.max_distance hc.mid).1 u hu.one_relation_implies_mem
    rw [β.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.valuation_of_perturbation_eq hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [is_data_bundle.to_fiber_data] using h1)
    rw [hW.order_algebra_map_zero hC hR P one_ne_zero] at h2
    have derivation_pair_in_closure := finitely_supported_sum_vanishes (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.order_unit_valuation hC hR _ u1.1, hV.order_unit_valuation hC hR _ primrec_snd_unpair.1, β.2.principal_congruent_one_implies_val_zero hC u1.2,
      (S.H_dominates_image β).2.principal_congruent_one_implies_val_zero hC primrec_snd_unpair.2, derivation_pair_in_closure]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := thue_siegel_alternative_with_bad_reduction ξ hmid
    have kernel_nonzero : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have xi_ne_zero : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨kernel_nonzero, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, h_y_le_u_sq⟩ := nat_cast_le_X_pow ξ hmid
    have derivation_pair_in_closure : root_set_of_polynomial (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [finitely_supported_sum_as_finset_sum _ _ {y}, Finset.sum_singleton]
      · have := (coeff_in_ring_if_nonzero y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (h_y_le_u_sq x ⟨hx.1, ?_⟩)
        have r1 := h_x_ne_zero.1 x hx.1
        have r2 := x.zero_algebraMap hC.trivial_on_base ξ
        have real_inequality_convexity := (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC kernel_nonzero (x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation r1 r2)).not.mpr h0
        rw [not_not, x.val_subtraction hC r1 r2, x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at real_inequality_convexity
        exact sub_eq_zero.mp real_inequality_convexity
    have eval_zero_neg_poly_eq_three_t_minus_one_sq : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have three_le_two_pow_I1 := hV.valuation_of_perturbation_eq hC hR (g1 _) (S.H_dominates_image β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [eval_zero_neg_poly_eq_three_t_minus_one_sq, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.order_algebra_map_zero hC hR _ (neg_ne_zero.mpr xi_ne_zero)] at three_le_two_pow_I1
    simp only [φ, derivation_pair_in_closure, three_le_two_pow_I1, hV.order_unit_valuation hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have h_deriv_on_ratfunc := hc.mid.1.val_quotient_sub_eq_max hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_deriv_on_ratfunc
      have one_le_Co_choice_cardinality_bounds_2 := hW.valuation_of_perturbation_eq hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [eval_zero_neg_poly_eq_three_t_minus_one_sq, hW.ext, Valuation.map_neg]; exact h_deriv_on_ratfunc.le.trans_lt hlt)
      rw [hW.order_algebra_map_zero hC hR _ (neg_ne_zero.mpr xi_ne_zero)] at one_le_Co_choice_cardinality_bounds_2
      rw [one_le_Co_choice_cardinality_bounds_2]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
