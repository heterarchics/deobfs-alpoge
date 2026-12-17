import Proofs.homogeneous_poly_finiteness_2
import Proofs.vanishing_ideal_membership

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation

namespace finite_gen_preservation

theorem finite_gen_over_Q_preserved (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem chain_of_boxes.mono {N : ℕ} {S T : Set (complex_vector_main_multivariable_approximation N)} (hST : S ⊆ T) {L : ℝ} {p q : complex_vector_main_multivariable_approximation N}
    (h : chain_of_boxes S L p q) : chain_of_boxes T L p q := by
  induction h with
  | refl p c hc => exact chain_of_boxes.refl p c hc
  | step L p X a c hX h_step_cond ha hc _ ih =>
    exact chain_of_boxes.step L p X a c hX (fun z hz => hST (h_step_cond z hz)) ha hc ih

end finite_gen_preservation

open vanishing_and_rename finite_gen_preservation

theorem main_implication_finite_projective_instance : main_implication_finite_projective_zero_set := by
  intro h_alg_indep_basis hC hHG k _ _ _ N G hk h_extra_prop_2 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, pred_trace, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_cast_id] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have g_not_in_ideal : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_extra_prop_2 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have cone_hypothesis : commutative_image_property {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} := by
    intro f hf h_f_property
    refine hG f hf fun z => ⟨(h_f_property z).1, fun g hg => ?_⟩
    have h := (h_f_property z).2 _ (g_not_in_ideal g hg)
    rwa [aeval_map_algebraMap] at h
  have subordinate_pair_2 := hHG F V n hn pred_trace cone_hypothesis
  have hF : (⊤ : IntermediateField ℚ F).FG := finite_gen_over_Q_preserved k F hk
  obtain ⟨G', e, h_exists_subgroup, h_surj_4, hfin⟩ := h_alg_indep_basis F V n hn hF subordinate_pair_2
  have h_frobenius_2 := hfin F (IntermediateField.fg_top F F)
  have house_zero_eq_zero_house_function_and_theta_polynomials : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_exists_subgroup).2.2 ((hfz.union h_frobenius_2).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨vanishes_on_ideal_implies_in_variety V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_surj_4 ((key G' e h_exists_subgroup).1 ((hQ G' e h_exists_subgroup).2.1 house_zero_eq_zero_house_function_and_theta_polynomials))

theorem main_implication_locally_closed_finite_instance : main_implication_locally_closed_finite := by
  intro h_alg_indep_basis hC m_le_g k _ _ _ N G H hk h_extra_prop_2 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, pred_trace, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_cast_id] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have g_not_in_ideal : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_extra_prop_2 g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_third_7⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := h_extra_prop_2 h (Or.inr hH)
  have h_not_in_ideal_2 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_third_7 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (g_not_in_ideal g hg)
    rwa [aeval_map_algebraMap] at h
  have infimum_related_value : separated_set_condition {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, finite_gen_preservation.chain_of_boxes.mono hsub hL.2⟩ with hc | ⟨h_coeff_degree, h_chain_mono⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_coeff_degree h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_chain_mono h hH
  have subordinate_pair_2 := m_le_g F V n e _ hn pred_trace (he.map _) h_not_in_ideal_2 infimum_related_value
  have hF : (⊤ : IntermediateField ℚ F).FG := finite_gen_over_Q_preserved k F hk
  obtain ⟨G', e, h_exists_subgroup, h_surj_4, hfin⟩ := h_alg_indep_basis F V n hn hF subordinate_pair_2
  have h_frobenius_2 := hfin F (IntermediateField.fg_top F F)
  have house_zero_eq_zero_house_function_and_theta_polynomials : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_exists_subgroup).2.2 ((hfz.union h_frobenius_2).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨vanishes_on_ideal_implies_in_variety V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_surj_4 ((key G' e h_exists_subgroup).1 ((hQ G' e h_exists_subgroup).2.1 house_zero_eq_zero_house_function_and_theta_polynomials))

end bounded_height_framework_2.main_multivariable_approximation
