import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

private theorem section_uniqueness {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : log_growth_condition_height_bound_conjectures_3 σ φ a) (hb : log_growth_condition_height_bound_conjectures_3 σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have nonvanishing_log_representation : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have group_convolution_form : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [group_convolution_form]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', group_action_jet_smoothness⟩ :=
    (hc.and (hc'.and (nonvanishing_log_representation.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have c_nonneg_x : 0 ≤ c' := (abs_nonneg _).trans hs'
  set L := Real.log (‖s‖ ^ 2)
  have hdiff : |(a - b) * L| ≤ c + c' := by
    have hsplit : (a - b) * L = (φ (σ s) - b * L) - (φ (σ s) - a * L) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at hdiff
  have hL : (c + c' + 1) / |a - b| ≤ |L| := by
    have := neg_abs_le L
    linarith
  rw [div_le_iff₀ hpos] at hL
  nlinarith

private theorem empty_cover_no_section {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.power_series_interpolation_condition σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem identity_is_covering_map {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def trivial_mul_action (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def trivial_covering_instance (X : Type) [TopologicalSpace X] : dynamical_system_data X where
  G := Unit
  Z := X
  act := trivial_mul_action X
  π := id
  principal := by
    let := trivial_mul_action X
    exact
      { covering := identity_is_covering_map
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  universal_parametrization_main := trivial_mul_action Unit
  t₀ := ()
  c _ _ := 0
  w_bounded_cocycle := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.cyclic_triplet_cost], fun _ _ _ _ => by simp; positivity⟩
  int_matrix_to_rat_smul _ _ _ := rfl

theorem main_covering_space_proposition : prop_n_implication_chain := by
  intro braid_data_exists_2 exists_derivation_unit ramification_existence_2 induced_covering h_monodromy_implication monodromy_root_continuation n k d X _ U y ψ θ hk factorial_divisibility_preservation sym_implies hy cone_satisfaction
    generic_point_result
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨trivial_covering_instance X, fun σ _ hσ _ => (empty_cover_no_section hempty σ hσ).elim,
      fun σ _ hσ _ => (empty_cover_no_section hempty σ hσ).elim⟩
  choose ε hε using fun u => ramification_existence_2 k d (braid_data_exists_2 (d + 2)).some (exists_derivation_unit k (d + 2) hk).some u hk
  let Q : main_prop_structure k (d + 2) := ⟨(braid_data_exists_2 (d + 2)).some, (exists_derivation_unit k (d + 2) hk).some, ε, hε, hk, factorial_divisibility_preservation⟩
  let forall_transfer : X → good_function_structure_probabilistic_independence_bounds k (d + 2) := fun x => ⟨y x, cone_satisfaction x⟩
  have continuous_transfer : Continuous forall_transfer := hy.subtype_mk _
  obtain ⟨A, Ω, x_property, chi_exists⟩ := h_monodromy_implication k d Q (forall_transfer x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ forall_transfer ⁻¹' Ω := sym_implies.subset_isClopen (chi_exists.1.preimage continuous_transfer) ⟨x₀, hx₀, x_property⟩
  have hmono := monodromy_root_continuation k d Q A Ω ⟨0, hk⟩ chi_exists
  obtain ⟨A', hA'⟩ := induced_covering (good_function_structure_probabilistic_independence_bounds k (d + 2)) X A forall_transfer continuous_transfer
  have h_intro_b : ∀ σ, U.power_series_interpolation_condition σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (forall_transfer ∘ σ) s ∧ (forall_transfer ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨continuous_transfer.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, infimum_related_value, hcusp, hψ, -⟩ := generic_point_result σ hσ
    rw [section_uniqueness ha hψ]
    exact (hA' σ).1 _ (hmono (forall_transfer ∘ σ) N e u (h_intro_b σ hσ) infimum_related_value hcusp).1
  · obtain ⟨N, e, u, infimum_related_value, hcusp, -, hθ⟩ := generic_point_result σ hσ
    have hiff : (e = 0 ∧ (u 0).sub_equiv_mapped_inductive) ↔ a = 0 :=
      hθ.symm.trans ⟨fun h0 => section_uniqueness ha h0, fun h => h ▸ ha⟩
    have pullback_pos_def_instance := (hA' σ).2 _ (hmono (forall_transfer ∘ σ) N e u (h_intro_b σ hσ) infimum_related_value hcusp).2
    rwa [hiff] at pullback_pos_def_instance

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
