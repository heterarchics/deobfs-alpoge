import Proofs.ideal_sheaf_implication_chain

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation

namespace vanishing_and_rename

theorem vanishes_on_ideal_implies_in_variety {F : Type} [Field F] (V : projective_scheme_data F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.frame_structure_ideal_saturation_main_theorems x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem rename_cast_id {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end vanishing_and_rename

open vanishing_and_rename in
theorem implication_chain_e_propositions : four_prop_implication_chain_main_multivariable_approximation := by
  intro h_alg_indep_basis hC hHG k _ _ _ N G h_extra_prop_2 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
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
  obtain ⟨h_trace_eq_rank, m, ω, hω, hreg⟩ := hHG F V n hn pred_trace cone_hypothesis
  have subordinate_pair_2 : satisfies_global_condition F V.function_field_adjoin n := ⟨h_trace_eq_rank, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, h_exists_subgroup, h_surj_4, subgroup_exists⟩ := h_alg_indep_basis F V n hn subordinate_pair_2 F
  refine h_surj_4 ((key G' e h_exists_subgroup).1 fun x hx => subgroup_exists x.rep ?_)
  exact vanishes_on_ideal_implies_in_variety V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end bounded_height_framework_2.main_multivariable_approximation
