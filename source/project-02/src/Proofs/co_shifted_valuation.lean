import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : galois_frame_structure L} {V : valuation_reduction_data_reduced_basis_valuation F S} {β : S.dependent_pair_type} {x : F}

private def co (x : F) (e c : Ω) : F := (x - algebraMap Ω F e) / algebraMap Ω F c

private theorem eq_co_shift (e a a' : Ω) : affine_ratio_map x e (e + a' - a) = co x e (a' - a) := by
  have : e + a' - a - e = a' - a := by ring
  rw [affine_ratio_map, this, co]

private theorem co_base_change (e e' c : Ω) : co x e c - algebraMap Ω F ((e' - e) / c) = co x e' c := by
  simp only [co, map_div₀, map_sub]
  ring

private theorem co_eq_smul_sub (e c : Ω) : co x e c = c⁻¹ • (x - algebraMap Ω F e) := by
  rw [co, Algebra.smul_def, map_inv₀, div_eq_inv_mul]

private theorem valuation_co_eq_div (hV : compatible_valuation_axioms b V) (i : S.ι) (e c : Ω) :
    V.v i (co x e c) = V.v i (x - algebraMap Ω F e) / b c := by rw [co, map_div₀, hV.ext]

private theorem size {w : Valuation F ℝ≥0} {a c : Ω} (hc : 0 < b c) (h : valuation_subring_condition_Frame b w (co x a c)) (e : Ω) :
    w (x - algebraMap Ω F e) = max (b c) (b (e - a)) := by
  have h1 := (h ((e - a) / c)).2
  rw [co_base_change, co, map_div₀, (h c).1, div_eq_iff hc.ne', max_mul, one_mul, map_div₀, div_mul_cancel₀ _ hc.ne'] at h1
  exact h1

private theorem mem_diff_equiv (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {e c : Ω} (hc : 0 < b c)
    (h : V.divisibility_at_point β (co x e c)) (e' : Ω) : V.divisibility_at_point β (co x e' c) ↔ b (e' - e) < b c := by
  rw [← div_lt_one₀ hc, ← map_div₀, ← algebra_map_integral_iff (β := β) hC hb hV, ← co_base_change e e']
  exact ⟨fun h2 => by simpa using integral_point_sub hC hV h h2, fun h2 => integral_point_sub hC hV h h2⟩

private theorem co_membership_sufficient (hV : compatible_valuation_axioms b V) {e c : Ω} (h : V.v β.1 (x - algebraMap Ω F e) < b c) :
    V.divisibility_at_point β (co x e c) :=
  integral_lt_one_implies_integral_point hV (by rw [valuation_co_eq_div hV]; exact (div_lt_one₀ (zero_le.trans_lt h)).2 h)

private theorem co_boundary_nonzero (hV : compatible_valuation_axioms b V) (k : V.main_prop_structure b) {e c : Ω} (hc : 0 < b c) (h : V.divisibility_at_point β (co x e c))
    (h1 : V.v β.1 (x - algebraMap Ω F e) = b c) : V.lift_to_pair_construction Ω β (x - algebraMap Ω F e) ≠ 0 := by
  have h2 : V.v β.1 (co x e c) = 1 := by rw [valuation_co_eq_div hV, h1, div_self hc.ne']
  have h3 := (β.2.iff_le_valuation ((hV.red_ne_zero_iff_val_eq_one h2.le).1 h2)).1 h.2
  rw [co_eq_smul_sub] at h2 h3
  rw [k.eq_adjoined_ideal_of_homogeneous_agreement β _ _ h2]
  omega

private theorem co_contradiction (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {a e c c' : Ω} (hc : 0 < b c)
    (hx : x - algebraMap Ω F a ≠ 0) (h : V.divisibility_at_point β (co x a c)⁻¹) (he : b (e - a) ≤ b c) (hc' : b c' = b c)
    (hr : V.v β.1 (co x e c') ≤ 1 ∧ V.is_wth_power_form (co x e c') β) : False := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc1 : c' ≠ 0 := by rintro rfl; simp [← hc'] at hc
  have h1 := germ_approx_add hC hV (size_bound_mul hC hV hr (algebra_map_integral_point_conditions (c := c' / c) hC hb hV (by simp [hc', hc.ne'])))
    (algebra_map_integral_point_conditions (c := (e - a) / c) hC hb hV (by rw [map_div₀]; exact (div_le_one₀ hc).2 he))
  have e1 : co x e c' * algebraMap Ω F (c' / c) + algebraMap Ω F ((e - a) / c) = co x a c := by
    have : algebraMap Ω F c' ≠ 0 := by simpa using hc1
    simp only [co, map_div₀, map_sub]
    field_simp
    ring
  rw [e1] at h1
  have h2 := integral_point_mul hC hV h h1.1 h1.2
  rw [inv_mul_cancel₀ (show co x a c ≠ 0 from div_ne_zero hx (by simpa using hc0))] at h2
  exact not_valuation_gt_one hC hb hV h2

private theorem co_valuation_bound (hC : conjecture_bundle_reduced_basis_valuation) (hb : rank_one_valuation_extension L b) (hV : compatible_valuation_axioms b V) {a a₂ c₂ : Ω}
    (hx : x - algebraMap Ω F a₂ ≠ 0) (h : V.divisibility_at_point β (co x a₂ c₂)⁻¹)
    (h1 : V.v β.1 (x - algebraMap Ω F a) < b (a₂ - a)) : b c₂ < b (a₂ - a) := by
  have h0 : 0 < b (a₂ - a) := zero_le.trans_lt h1
  have h2 := co_membership_sufficient hV h1
  have h3 := germ_approx_add hC hV ⟨h2.1, integral_point_implies_bounded h2⟩ (algebra_map_integral_point_conditions (c := -((a₂ - a) / (a₂ - a))) hC hb hV (by simp [h0.ne']))
  rw [map_neg, ← sub_eq_add_neg, co_base_change] at h3
  have h4 := integral_point_mul hC hV h h3.1 h3.2
  have e1 : (co x a₂ c₂)⁻¹ * co x a₂ (a₂ - a) = algebraMap Ω F (c₂ / (a₂ - a)) := by
    simp only [co, map_div₀, inv_div]
    rw [div_mul_div_cancel₀ hx]
  rwa [e1, algebra_map_integral_iff hC hb hV, map_div₀, div_lt_one₀ h0] at h4

end

theorem unique_root_existence_from_main_hypotheses : unique_root_existence_conditional := by
  intro hC hG hK h_module_ext h_symplectic_invariance L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have ch := h_module_ext L Ω F b S V hb hV f hT.full
  have k := hK L Ω F b S V hb hV
  have tr := h_symplectic_invariance L Ω F b S V hb hV X B f hT
  simp only [eq_co_shift] at tr
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  choose π hπ hz using hT.vert
  have pos : ∀ ρ ∈ B.offDiag, 0 < b (ρ.2 - ρ.1) := fun ρ hρ => by
    simpa [pos_iff_ne_zero] using sub_ne_zero.2 (Finset.mem_offDiag.1 hρ).2.2.symm
  have hg : ∀ i, valuation_subring_condition_Frame b (V.v i) (co X.x (π i).1 ((π i).2 - (π i).1)) := fun i => by
    have := k.valuation_subring_condition i
    rwa [hz i] at this
  have sz := fun i => size (pos _ (hπ i)) (hg i)
  have mem : ∀ i, (π i).1 ∈ B := fun i => (Finset.mem_offDiag.1 (hπ i)).1
  have pair : ∀ a ∈ B, ∀ a' ∈ B, 0 < b (a' - a) → (a, a') ∈ B.offDiag := fun a ha a' ha' h =>
    Finset.mem_offDiag.2 ⟨ha, ha', by rintro (rfl : a = a'); simp at h⟩
  have cone_dichotomy_for_element : ∀ γ : S.dependent_pair_type, ¬V.divisibility_at_point γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹ → ∃ e,
      b (e - (π γ.1).1) ≤ b ((π γ.1).2 - (π γ.1).1) ∧ V.divisibility_at_point γ (co X.x e ((π γ.1).2 - (π γ.1).1)) := fun γ h => by
    have h1 := ((hG L Ω F b hb _ _).2 (hg γ.1)).1
    have h2 := approximation_by_eval hC hb hV ⟨h1.le, by_contra fun hh => h (valuation_eq_one_implies_gt hC hV h1 hh)⟩
    have h0 : (π γ.1).2 - (π γ.1).1 ≠ 0 := by simpa [pos_iff_ne_zero] using pos _ (hπ γ.1)
    generalize V.ev γ _ = l at h2
    refine ⟨(π γ.1).1 + algebraMap L Ω l * ((π γ.1).2 - (π γ.1).1), ?_, ?_⟩
    · rw [add_sub_cancel_left, map_mul]
      exact mul_le_of_le_one_left zero_le (hb.sum_log_terms_bounded l)
    · rwa [← co_base_change (π γ.1).1, add_sub_cancel_left, mul_div_cancel_right₀ _ h0]
  by_cases h1 : ∃ y, V.height_function_structure_valuation_module_main_theorems b f β y ∧ y.upper_tail_sup 0 X.x ∧ y.val X.x ∈ B
  · obtain ⟨y, hy, hyx, h_choose_7⟩ := h1
    refine ⟨y.val X.x, fun γ hγ => ?_, fun y' hy' hyx' h_y_in_b => by_contra fun kernel_nonzero => ?_⟩
    · have hy2 := (ch.transition_invariant_iff β γ y hy).2 hγ
      rcases le_or_gt (b (y.val X.x - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · exact co_boundary_nonzero hV k (pos _ (hπ _)) ((tr _ (hπ _) γ).2 y _ hy2 hyx rfl h_choose_7 h) (by rw [sz, max_eq_left h])
      · have h0 := zero_le.trans_lt h
        have h2 := (tr _ (pair _ (mem _) _ h_choose_7 h0) γ).2 y _ hy2 hyx rfl h_choose_7 le_rfl
        exact absurd ((mem_diff_equiv hC hb hV h0 (co_membership_sufficient hV (by simpa [sz] using h)) _).1 h2) (lt_irrefl _)
    · have h0 : 0 < b (y'.val X.x - y.val X.x) := by simpa [pos_iff_ne_zero] using sub_ne_zero.2 kernel_nonzero
      have h2 := (tr _ (pair _ h_choose_7 _ h_y_in_b h0) β).2
      exact absurd ((mem_diff_equiv hC hb hV h0 (h2 y _ hy hyx rfl h_choose_7 (by simp)) _).1 (h2 y' _ hy' hyx' rfl h_y_in_b le_rfl))
        (lt_irrefl _)
  suffices ∃ a : Ω, ∀ γ, V.affine_line_cover_data Ω f β γ → V.lift_to_pair_construction Ω γ (X.x - algebraMap Ω F a) ≠ 0 from
    this.imp fun a h => ⟨h, fun y h2 h3 h4 => absurd ⟨y, h2, h3, h4⟩ h1⟩
  by_cases h2 : ∃ g, V.affine_line_cover_data Ω f β g ∧ V.divisibility_at_point g (co X.x (π g.1).1 ((π g.1).2 - (π g.1).1))⁻¹
  · obtain ⟨g, hg1, hg2⟩ := h2
    refine ⟨(π g.1).1, fun γ hγ => ?_⟩
    have product_gaussian_measure := germ_transitive (germ_symmetric hγ) hg1
    have p1 := pos _ (hπ γ.1)
    by_cases h3 : V.divisibility_at_point γ (co X.x (π γ.1).1 ((π γ.1).2 - (π γ.1).1))⁻¹
    · rcases le_or_gt (b ((π g.1).1 - (π γ.1).1)) (b ((π γ.1).2 - (π γ.1).1)) with h | h
      · have h4 : V.v γ.1 (co X.x (π g.1).1 ((π γ.1).2 - (π γ.1).1)) = 1 := by
          rw [valuation_co_eq_div hV, sz, max_eq_left h, div_self p1.ne']
        intro h5
        refine co_contradiction hC hb hV p1 (hx _) h3 h rfl ⟨h4.le, Or.inr ?_⟩
        rw [co_eq_smul_sub] at h4 ⊢
        rw [← k.eq_adjoined_ideal_of_homogeneous_agreement γ _ _ h4, h5]
      · have h0 := zero_le.trans_lt h
        have h4 : V.v γ.1 (X.x - algebraMap Ω F (π γ.1).1) < b ((π g.1).1 - (π γ.1).1) := by simpa [sz] using h
        have h5 := co_valuation_bound hC hb hV (hx _) (((tr _ (hπ g.1) g).1 γ (germ_symmetric product_gaussian_measure)).1 hg2) h4
        have reduction_coordinate_height_dichotomy := ((tr _ (pair _ (mem _) _ (mem _) h0) γ).1 g product_gaussian_measure).2 _ (by simp) (co_membership_sufficient hV h4)
        exact absurd ((mem_diff_equiv hC hb hV h0 reduction_coordinate_height_dichotomy _).1 (co_membership_sufficient hV (by simpa [sz] using h5))) (lt_irrefl _)
    · obtain ⟨e, he, frame_derivative_formula⟩ := cone_dichotomy_for_element γ h3
      have h4 := ((tr _ (hπ γ.1) γ).1 g product_gaussian_measure).2 e he frame_derivative_formula
      have h5 := h4.1
      rw [valuation_co_eq_div hV, div_le_one₀ p1, sz, max_le_iff] at h5
      have reduction_coordinate_height_dichotomy : b ((π g.1).1 - e) < b ((π γ.1).2 - (π γ.1).1) := by
        rcases h5.1.lt_or_eq with h | h
        · exact (mem_diff_equiv hC hb hV p1 h4 _).1 (co_membership_sufficient hV (by simpa [sz] using h))
        · exact (co_contradiction hC hb hV (pos _ (hπ g.1)) (hx _) hg2 (h ▸ h5.2) h.symm ⟨h4.1, integral_point_implies_bounded h4⟩).elim
      refine co_boundary_nonzero hV k p1 ((mem_diff_equiv hC hb hV p1 frame_derivative_formula _).2 reduction_coordinate_height_dichotomy) ?_
      rw [sz, max_eq_left]
      simpa using b.map_add_le reduction_coordinate_height_dichotomy.le he
  · obtain ⟨e, he, frame_derivative_formula⟩ := cone_dichotomy_for_element β fun h => h2 ⟨β, germ_reflexive V hβ, h⟩
    refine ⟨e, fun γ hγ => ?_⟩
    obtain ⟨e', coroot_commutes_with_other_e, hv'⟩ := cone_dichotomy_for_element γ fun h => h2 ⟨γ, hγ, h⟩
    have h3 := ((tr _ (hπ β.1) β).1 γ hγ).2 e he frame_derivative_formula
    have h4 := (((tr _ (hπ γ.1) γ).1 β (germ_symmetric hγ)).2 e' coroot_commutes_with_other_e hv').1
    have h5 := h3.1
    rw [valuation_co_eq_div hV, div_le_one₀ (pos _ (hπ _))] at h4 h5
    refine co_boundary_nonzero hV k (pos _ (hπ _)) h3 (le_antisymm h5 ?_)
    rw [sz] at h4 ⊢
    exact ((le_max_left _ _).trans h4).trans (le_max_left _ _)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
