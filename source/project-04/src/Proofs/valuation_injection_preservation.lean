import Proofs.poly_embedding_extension

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

namespace polynomial_embedding_extension

theorem lip_condition_preserved_under_injection {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (complex_vector_main_multivariable_approximation m)} {S : Set (complex_vector_main_multivariable_approximation M)} (hS : ∀ y ∈ S', lift_to_QD ι y ∈ S) {L : ℝ}
    {p q : complex_vector_main_multivariable_approximation m} (h : chain_of_boxes S' L p q) :
    chain_of_boxes S L (lift_to_QD ι p) (lift_to_QD ι q) := by
  induction h with
  | refl p c hc =>
    rw [weighted_eval_smul hι]
    exact chain_of_boxes.refl _ c hc
  | step L p X a c hX h_step_cond ha hc _ ih =>
    rw [weighted_eval_smul hι]
    refine chain_of_boxes.step L (lift_to_QD ι p) (fun z => lift_to_QD ι (X z)) a c ?_
      (fun z hz => hS _ (h_step_cond z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [extend_agrees_on_range hι]
      exact differentiableOn_pi.1 hX j
    · simp only [extend_vanishes_outside_range _ hi]
      exact differentiableOn_const 0

theorem separation_preserved_under_injection {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (complex_vector_main_multivariable_approximation m)} {S Δ : Set (complex_vector_main_multivariable_approximation M)} (hS : ∀ y ∈ S', lift_to_QD ι y ∈ S)
    (hΔ : ∀ y ∈ S', lift_to_QD ι y ∈ Δ → y ∈ Δ') (h : separated_set_condition S Δ) :
    separated_set_condition S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, lip_condition_preserved_under_injection hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨h_coeff_degree, h_chain_mono⟩
  · exact Or.inl ⟨c, extend_injective_polynomial_embedding_extension hι (hc.trans (weighted_eval_smul hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp h_coeff_degree, hΔ q hq h_chain_mono⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem valuation_condition_scalar_multiple {Y : presentation_data_descent_data_frobenius_lifting k K} {y : Fin (Y.M + 1) → L} (hy : schneider_transcendence_height.specialization_property_schneider_transcendence_height Y y)
    {a : L} (ha : a ≠ 0) : schneider_transcendence_height.specialization_property_schneider_transcendence_height Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG scaled_denominator_result => ?_⟩
  rw [vanishing_ideal_projective.homogeneous_eval_scaling_formally_smooth_jacobian hG, hy.2 G e hG scaled_denominator_result, mul_zero]

theorem homogeneous_valuation_scalar_invariance {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : bounded_evaluation_condition_cone_bound_implication_chain g d y O)
    {a : L} (ha : a ≠ 0) : bounded_evaluation_condition_cone_bound_implication_chain g d (a • y) O := by
  intro b hb log_height_rational_bound
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := log_height_rational_bound i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [vanishing_ideal_projective.homogeneous_eval_scaling_formally_smooth_jacobian (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem valuation_restriction_via_injection {F : Type} [Field F] [Algebra k F] (V : projective_scheme_data F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.is_cone_point x)
    {O : ValuationSubring F} (h : bounded_evaluation_condition_cone_bound_implication_chain g d x O) :
    bounded_evaluation_condition_cone_bound_implication_chain (fun l => restrict_mv_polynomial_polynomial_embedding_extension ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb log_height_rational_bound
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact log_height_rational_bound j
    · rw [coordinates_zero_outside_embedding V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [aeval_restrict_commutes hι, extend_restrict_identity V hS hι hx, aeval_map_algebraMap]

end polynomial_embedding_extension

open polynomial_embedding_extension in
theorem finite_projective_set_with_constraints_cone_bound_implication_chain_4 : finite_projective_set_implication := by
  intro h_lv_zero hC m_le_g k _ _ _ N s d G H g hk hGH hg h_intro_var3 F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, pred_trace, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [vanishing_and_rename.rename_cast_id] at h
  have term_kwcipx : ∀ x ∈ Q, V.is_cone_point x.rep := fun x hx =>
    vanishes_on_ideal_implies_in_variety V x.rep_nonzero fun P e hP prime_lift => (key P e hP).2 prime_lift x hx
  obtain ⟨m, ι, hι, hS⟩ : ∃ (m : ℕ) (ι : Fin (m + 1) → Fin (V.M + 1)),
      Function.Injective ι ∧ ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι := by
    classical
    obtain ⟨b, hb⟩ := V.relevant
    set S := Finset.univ.filter fun i : Fin (V.M + 1) => X i ∉ V.ideal
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b, by simp [S, hb]⟩)
    refine ⟨m, S.orderEmbOfFin hm, (S.orderEmbOfFin hm).injective, fun i => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have g_not_in_ideal : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_third_5⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have h_not_in_ideal_2 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_third_5 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  obtain ⟨l₀, hl₀⟩ : ∃ l, map (algebraMap k F) (g l) ∉ V.ideal := by
    obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact x₀.rep_nonzero (funext hcon)
    obtain ⟨l, hl⟩ := (hQP hx₀).2.2 ⊤ (fun c _ => ValuationSubring.mem_top c) b hb
      fun i => ValuationSubring.mem_top _
    refine ⟨l, fun hm => ?_⟩
    have h0 : aeval x₀.rep (g l) = 0 := by
      rw [← aeval_map_algebraMap F]
      exact (key _ d ((hg l).map _)).2 hm x₀ hx₀
    rw [h0, zero_div, map_zero] at hl
    simp at hl
  let Y := make_instance V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    restrict_mv_polynomial_polynomial_embedding_extension ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := restrict_mv_polynomial_polynomial_embedding_extension ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => rename_preserves_homogeneity hι ((hg l).map _)
  have h_exists_subgroup : G'.IsHomogeneous e := rename_preserves_homogeneity hι (he.map _)
  have h_hg_at_zero : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((aeval_rename_vanishes_iff_ideal V hS hι ((hg l₀).map _)).1 h0)⟩
  have h_pow_nonneg_2 : aeval Y.x G' ≠ 0 := fun h0 =>
    h_not_in_ideal_2 ((aeval_rename_vanishes_iff_ideal V hS hι (he.map _)).1 h0)
  have infimum_related_value : separated_set_condition
      {y : complex_vector_main_multivariable_approximation (Y.M + 1) | schneider_transcendence_height.specialization_property_schneider_transcendence_height Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine separation_preserved_under_injection hι ?_ ?_ h_intro_var3
    · rintro y ⟨hy, l, hl⟩
      have hP := restrict_preserves_variety_membership V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (g_not_in_ideal f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [aeval_restrict_commutes hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [aeval_restrict_commutes hι, aeval_map_algebraMap]
      exact hΔ h hH
  have subordinate_pair_2 := m_le_g F V.function_field_adjoin Y n s d e g' G' hn pred_trace hg' h_hg_at_zero h_exists_subgroup h_pow_nonneg_2 infimum_related_value
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    finite_gen_preservation.finite_gen_over_Q_preserved k F hk
  obtain ⟨G'', e'', h_degree_bound_41, h_degree_bound_23, hfin⟩ := h_lv_zero F V.function_field_adjoin Y n s d g' hn hF hg' h_hg_at_zero subordinate_pair_2
  have h_frobenius := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have h_support_finite_3 : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ h_frobenius
    · rintro x ⟨hx, hx0⟩
      have hxp := restrict_to_smaller_variety V hS hι (term_kwcipx x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨valuation_condition_scalar_multiple hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [vanishing_ideal_projective.homogeneous_eval_scaling_formally_smooth_jacobian h_degree_bound_41]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact homogeneous_valuation_scalar_invariance hg'
          (valuation_restriction_via_injection V hι hS g (term_kwcipx x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := restrict_to_smaller_variety V hS hι (term_kwcipx x hx)
      have hp' := restrict_to_smaller_variety V hS hι (term_kwcipx x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • lift_to_QD ι (x'.rep ∘ ι) := by
            rw [extend_restrict_identity V hS hι (term_kwcipx x' hx')]
        _ = lift_to_QD ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, weighted_eval_smul hι]
        _ = lift_to_QD ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := extend_restrict_identity V hS hι (term_kwcipx x hx)
  have inf_zero_set : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union h_support_finite_3).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have cubic_diophantine_bound_for_helper_fn := (hQ (rename ι G'') e'' h_degree_bound_41.rename_isHomogeneous).2.1 inf_zero_set
  have h_aeval_eq_10 := (key _ e'' h_degree_bound_41.rename_isHomogeneous).1 cubic_diophantine_bound_for_helper_fn
  exact h_degree_bound_23 ((aeval_vanishes_iff_rename_in_ideal V hS hι h_degree_bound_41).2 h_aeval_eq_10)

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
