import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.group_action_height_bounds

variable {g : ℕ}

private theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := by
  simpa [omega_is_good] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem group_action_identity_group_action_lie_algebra_3 (hL2 : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(hL2 g).1, show omega_is_good ((1 : multiplicative_submultiplicative g) : matrix_over g ℤ) = 1 by simp [omega_is_good]]
  exact ((hL2 g).2.2.1 τ).1

private theorem group_action_preserves_subset (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).1

private theorem group_action_mul_compat_group_action_lie_algebra (hL2 : symplectic_action_axiom) (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (δ * γ).1 τ = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 τ) := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, int_to_rat_mul]
  exact ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ (exists_integer_valued_element_sharing_kernel δ).1

private theorem group_action_neg_invariant_group_action_lie_algebra (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (-γ.1) τ = multiplicative_action_instance γ.1 τ := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, h1, hα⟩ := hL2 g
  have hm : (-1 : matrix_over g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : omega_is_good (-γ.1) = -1 * omega_is_good γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem orbit_closure_under_level (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (hl : filtration_pair g M 𝒯)
    {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) {D : Set (triplet_structure g)} (hD : D ⊆ symm_implies g) :
    jet_universe_contains_special_set Γ (jet_universe_contains_special_set (lift_matrix_invariance g M) D) = jet_universe_contains_special_set Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.gamma_component_divisibility s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (group_action_mul_compat_group_action_lie_algebra hL2 γ s (hD hτ')).symm
    · let t : multiplicative_submultiplicative g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [group_action_mul_compat_group_action_lie_algebra hL2 γ t (hD hτ')]
      exact congrArg (multiplicative_action_instance γ.1) (group_action_neg_invariant_group_action_lie_algebra hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (lift_matrix_invariance g M).one_mem, τ', hτ', (group_action_identity_group_action_lie_algebra_3 hL2 τ').symm⟩, rfl⟩

private theorem finite_index_orbit_finiteness (hL2 : symplectic_action_axiom) {M : ℕ} (hst : (lift_matrix_invariance g M).FiniteIndex)
    (hinv : ∀ W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → jet_universe_contains_special_set (lift_matrix_invariance g M) W = W) (Γ : Subgroup (multiplicative_submultiplicative g))
    {W : Set (triplet_structure g)} (hW : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => multiplicative_action_instance γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ lift_matrix_invariance g M, (fun τ => multiplicative_action_instance s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ lift_matrix_invariance g M, (fun τ => multiplicative_action_instance s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨multiplicative_action_instance (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show multiplicative_action_instance s.1 (multiplicative_action_instance (s⁻¹).1 τ) = τ
    rw [← group_action_mul_compat_group_action_lie_algebra hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, group_action_identity_group_action_lie_algebra_3 hL2]
  have := hst
  refine (Set.finite_range fun q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M => (fun τ => multiplicative_action_instance q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (lift_matrix_invariance g M) γ
  refine ⟨(γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => group_action_mul_compat_group_action_lie_algebra hL2 γ s (hWs hτ)

private theorem orbit_equiv_characterization (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) (S' : Set (triplet_structure g)) :
    schneider_transcendence_height Γ S' ↔ ∃ S, schneider_transcendence_height (lift_matrix_invariance g M) S ∧ S' = F.theta_image_set (fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, h_omega_set 𝔥 ⊆ symm_implies g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, kernel_nonzero, rfl⟩
    exact ⟨jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥), ⟨𝔥, kernel_nonzero, rfl⟩, (orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, kernel_nonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, kernel_nonzero, orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)⟩

end matrix_quadratic_form_bounds.group_action_height_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_composition_theorem_2 : matrix_quadratic_form_bounds.inverse_sq_list → matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.m_property → matrix_quadratic_form_bounds.primality_on_support → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.range_el_three_inr → matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.spec_condition_b → matrix_quadratic_form_bounds.analytic_class_characterization → matrix_quadratic_form_bounds.main_conclusion_prop_matrix_quadratic_form_bounds := by
  intro complexification_tensor_lift_2 hL2 lie_decomp hA2 exists_reduction_family_2 h_bound_93 k_div_r_nonneg hN1 hN2 hQ f_3 analytic_class_char g M 𝒯 hl Γ hΓ hS0 h_intro_param_5
  obtain ⟨-, -, hfin, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have h_integrality_4 : F.filter_structure_irreducible_component_dimension_3 (symm_implies g) (unrestricted_homogeneous_eval_set M : Set (triplet_structure g → ℂ)) :=
    (k_div_r_nonneg _ _ _ _ _ (exists_reduction_family_2 g M 𝒯 hl)).1
  obtain ⟨h_decomposition_7, hsub, h_mem_7, h_eq_2, h_last_component_6⟩ :=
    hQ (triplet_structure g) (multiplicative_submultiplicative g) (fun γ τ => multiplicative_action_instance γ.1 τ) Γ (symm_implies g) (unrestricted_homogeneous_eval_set M) (eval_family_on_support Γ)
      (schneider_transcendence_height (lift_matrix_invariance g M)) (schneider_transcendence_height Γ) h_integrality_4
      (fun τ hτ => ⟨group_action_identity_group_action_lie_algebra_3 hL2 τ, fun γ _ => ⟨group_action_preserves_subset hL2 γ hτ, fun δ _ => group_action_mul_compat_group_action_lie_algebra hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨finite_index_orbit_finiteness hL2 hfin hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ W hW⟩)
      (fun W => analytic_class_char g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (f_3 g M 𝒯 hl).2.1 S hS γ)
      (orbit_equiv_characterization hL2 hl hΓ) hS0
  have hl_first := (h_bound_93 g M 𝒯 hl).1
  refine ⟨⟨?_, h_eq_2.1, ?_, h_eq_2.2⟩, h_last_component_6 h_intro_param_5,
    hN2 (triplet_structure g) (symm_implies g) (eval_family_on_support Γ) (schneider_transcendence_height Γ) h_decomposition_7 h_eq_2 (h_last_component_6 h_intro_param_5)⟩
  · intro τ hτ
    obtain ⟨h_dom, hws, -⟩ := (lie_decomp g τ).2.2.2 hτ
    have h := hsub _ (hl_first ⊥ τ h_dom).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = multiplicative_action_instance γ.1 τ} = jet_universe_contains_special_set Γ (jet_universe_contains_special_set (lift_matrix_invariance g M) {τ}) := by
      rw [orbit_closure_under_level hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [jet_universe_contains_special_set]
    rw [e]
    exact h
  · obtain ⟨τ₀, h_tau0_nonneg⟩ := (complexification_tensor_lift_2 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, h_half_dim⟩ := (lie_decomp g τ₀).2.2.2 h_tau0_nonneg
    obtain ⟨h_dom, h_admissible_2, -⟩ := (lie_decomp g τ₀).2.1 𝔰 hadm
    obtain ⟨integrality_under_hasse_derivative_property, hdim⟩ := hl_first 𝔰 τ₀ h_dom
    have cubic_diophantine_bound_for_helper_fn : jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔰 τ₀) = symm_implies g := by
      rw [← h_admissible_2, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact group_action_preserves_subset hL2 γ hτ'
      · intro hτ
        exact ⟨1, (lift_matrix_invariance g M).one_mem, τ, hτ, (group_action_identity_group_action_lie_algebra_3 hL2 τ).symm⟩
    rw [cubic_diophantine_bound_for_helper_fn] at integrality_under_hasse_derivative_property hdim
    have dim_formula : F.dim (symm_implies g) (unrestricted_homogeneous_eval_set M) (symm_implies g) = g * (g + 1) / 2 := hdim.trans h_half_dim
    have hg := ((hN1 _ _ _ h_integrality_4).2.2.2.2 _ integrality_under_hasse_derivative_property).1
    rw [dim_formula] at hg
    show IsGreatest (F.irreducible_chain_indices (symm_implies g) (eval_family_on_support Γ) (symm_implies g)) _
    rw [h_mem_7]
    exact hg
