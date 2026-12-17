import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent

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

private theorem empty_cover_no_section {X : Type} [TopologicalSpace X] {m : ℕ} {U : structure_with_polynomial_data X m}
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

theorem opaque_prop_chain_d : prop_d_root_continuity_and_factorization := by
  intro forall_transfer composite_frame_existence h_cond_a_f_g_h_implies_i root_continuity_prop m k d n X _ U y ψ θ hk factorial_divisibility_preservation sym_implies hy cone_satisfaction generic_point_result
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨trivial_covering_instance X, fun σ _ hσ _ => (empty_cover_no_section hempty σ hσ).elim,
      fun σ _ hσ _ => (empty_cover_no_section hempty σ hσ).elim⟩
  let Q : extended_frame_structure k d n := (composite_frame_existence k d n hk factorial_divisibility_preservation).some
  let submodule_family_from_aux : X → approximation_conditions_one_point_action_gl_transform k (d + 2) n := fun x => ⟨y x, cone_satisfaction x⟩
  have h_move_eq_2 : Continuous submodule_family_from_aux := hy.subtype_mk _
  obtain ⟨A, Ω, x_property, chi_exists⟩ := h_cond_a_f_g_h_implies_i k d n Q (submodule_family_from_aux x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ submodule_family_from_aux ⁻¹' Ω := sym_implies.subset_isClopen (chi_exists.1.preimage h_move_eq_2) ⟨x₀, hx₀, x_property⟩
  have hmono := root_continuity_prop k d n Q A Ω ⟨0, hk⟩ chi_exists
  obtain ⟨A', hA'⟩ := forall_transfer.induced_covering (approximation_conditions_one_point_action_gl_transform k (d + 2) n) X A submodule_family_from_aux h_move_eq_2
  have h_intro_b : ∀ σ, U.power_series_interpolation_condition σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (submodule_family_from_aux ∘ σ) s ∧ (submodule_family_from_aux ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨h_move_eq_2.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, infimum_related_value, hψ, -⟩ := (generic_point_result σ hσ).1
    rw [section_uniqueness ha hψ]
    exact (hA' σ).1 _ (hmono (submodule_family_from_aux ∘ σ) N e u (h_intro_b σ hσ) infimum_related_value).1
  · refine (hA' σ).2 (a = 0) ?_
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨N, u, infimum_related_value, hnormal⟩ := (generic_point_result σ hσ).2 ha
      have hiff : ((0 : ℤ) = 0 ∧ (u 0).sub_equiv_mapped_inductive) = ((0 : ℝ) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hnormal⟩⟩
      have hbase := (hmono (submodule_family_from_aux ∘ σ) N 0 u (h_intro_b σ hσ) infimum_related_value).2
      rwa [hiff] at hbase
    · obtain ⟨N, e, u, infimum_related_value, -, hθ⟩ := (generic_point_result σ hσ).1
      have hiff : (e = 0 ∧ (u 0).sub_equiv_mapped_inductive) = (a = 0) :=
        propext ⟨fun h => section_uniqueness ha (hθ h.1 h.2), fun h => (ha0 h).elim⟩
      have hbase := (hmono (submodule_family_from_aux ∘ σ) N e u (h_intro_b σ hσ) infimum_related_value).2
      rwa [hiff] at hbase

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
