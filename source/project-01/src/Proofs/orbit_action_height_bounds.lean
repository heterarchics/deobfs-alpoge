import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.group_action_height_bounds

variable {g : ℕ}

private theorem int_to_rat_mul (A B : real_matrix g ℤ) : int_to_rat_matrix (A * B) = int_to_rat_matrix A * int_to_rat_matrix B := by
  simpa [int_to_rat_matrix] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem matrix_linear_map_one (hL2 : inductive_hypothesis) (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(hL2 g).1, show int_to_rat_matrix ((1 : multiplicative_submultiplicative g) : real_matrix g ℤ) = 1 by simp [int_to_rat_matrix]]
  exact ((hL2 g).2.2.1 τ).1

private theorem action_closure (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ.1 τ ∈ symm_implies g := by
  obtain ⟨hq, homogeneous_submodule_as_span, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).1

private theorem matrix_linear_map_comp (hL2 : inductive_hypothesis) (δ γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (δ * γ).1 τ = H_det_one δ.1 (H_det_one γ.1 τ) := by
  obtain ⟨hq, homogeneous_submodule_as_span, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, int_to_rat_mul]
  exact ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).2.2 _ (homogeneous_submodule_as_span δ).1

private theorem matrix_toLin_neg (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (-γ.1) τ = H_det_one γ.1 τ := by
  obtain ⟨hq, homogeneous_submodule_as_span, h1, hα⟩ := hL2 g
  have hm : (-1 : real_matrix g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : int_to_rat_matrix (-γ.1) = -1 * int_to_rat_matrix γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem orbit_closure_under_level (hL2 : inductive_hypothesis) {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (hl : filtration_pair g M 𝒯)
    {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) {D : Set (valuation_ring_structure g)} (hD : D ⊆ symm_implies g) :
    orbit_action Γ (orbit_action (stab_u g M) D) = orbit_action Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.poly_congruent_mod_uniformizer_implies_divisibility s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (matrix_linear_map_comp hL2 γ s (hD hτ')).symm
    · let t : multiplicative_submultiplicative g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [matrix_linear_map_comp hL2 γ t (hD hτ')]
      exact congrArg (H_det_one γ.1) (matrix_toLin_neg hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (stab_u g M).one_mem, τ', hτ', (matrix_linear_map_one hL2 τ').symm⟩, rfl⟩

private theorem finite_orbit_under_subgroup (hL2 : inductive_hypothesis) {M : ℕ} (hst : (stab_u g M).FiniteIndex)
    (hinv : ∀ W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → orbit_action (stab_u g M) W = W) (Γ : Subgroup (multiplicative_submultiplicative g))
    {W : Set (valuation_ring_structure g)} (hW : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => H_det_one γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ stab_u g M, (fun τ => H_det_one s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ stab_u g M, (fun τ => H_det_one s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨H_det_one (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show H_det_one s.1 (H_det_one (s⁻¹).1 τ) = τ
    rw [← matrix_linear_map_comp hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, matrix_linear_map_one hL2]
  have := hst
  refine (Set.finite_range fun q : multiplicative_submultiplicative g ⧸ stab_u g M => (fun τ => H_det_one q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stab_u g M) γ
  refine ⟨(γ : multiplicative_submultiplicative g ⧸ stab_u g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => matrix_linear_map_comp hL2 γ s (hWs hτ)

private theorem orbit_equiv_characterization (hL2 : inductive_hypothesis) {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) (S' : Set (valuation_ring_structure g)) :
    schneider_transcendence_height Γ S' ↔ ∃ S, schneider_transcendence_height (stab_u g M) S ∧ S' = F.saturation_2 (fun (γ : multiplicative_submultiplicative g) τ => H_det_one γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, h_omega_set 𝔥 ⊆ symm_implies g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, kernel_nonzero, rfl⟩
    exact ⟨orbit_action (stab_u g M) (h_omega_set 𝔥), ⟨𝔥, kernel_nonzero, rfl⟩, (orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, kernel_nonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, kernel_nonzero, orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)⟩

end matrix_quadratic_form_bounds.group_action_height_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_composition_theorem_2 : matrix_quadratic_form_bounds.inverse_sq_list → matrix_quadratic_form_bounds.inductive_hypothesis → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.index_type_option → matrix_quadratic_form_bounds.exists_reduction_family → matrix_quadratic_form_bounds.primality_on_support → matrix_quadratic_form_bounds.F.dimension_equals_height → matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.axiomatization_bundle → matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.spec_condition_b → matrix_quadratic_form_bounds.analytic_class_characterization → matrix_quadratic_form_bounds.main_conclusion_prop_matrix_quadratic_form_bounds := by
  intro complexification_tensor_lift_2 hL2 lie_decomp hA2 exists_reduction_family_2 h_bound_103 k_div_r_nonneg hN1 hN2 hQ f_3 analytic_class_char g M 𝒯 hl Γ hΓ hS0 h_intro_param_5
  obtain ⟨-, -, hfin, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have h_integrality_7 : F.filter_structure_irreducible_component_dimension_3 (symm_implies g) (unrestricted_homogeneous_eval_set M : Set (valuation_ring_structure g → ℂ)) :=
    (k_div_r_nonneg _ _ _ _ _ (exists_reduction_family_2 g M 𝒯 hl)).1
  obtain ⟨h_decomposition_8, hsub, h_mem_9, h_eq_5, h_last_component_8⟩ :=
    hQ (valuation_ring_structure g) (multiplicative_submultiplicative g) (fun γ τ => H_det_one γ.1 τ) Γ (symm_implies g) (unrestricted_homogeneous_eval_set M) (triple_from_pair Γ)
      (schneider_transcendence_height (stab_u g M)) (schneider_transcendence_height Γ) h_integrality_7
      (fun τ hτ => ⟨matrix_linear_map_one hL2 τ, fun γ _ => ⟨action_closure hL2 γ hτ, fun δ _ => matrix_linear_map_comp hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨finite_orbit_under_subgroup hL2 hfin hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat γ W hW⟩)
      (fun W => analytic_class_char g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (f_3 g M 𝒯 hl).2.1 S hS γ)
      (orbit_equiv_characterization hL2 hl hΓ) hS0
  have hl_first := (h_bound_103 g M 𝒯 hl).1
  refine ⟨⟨?_, h_eq_5.1, ?_, h_eq_5.2⟩, h_last_component_8 h_intro_param_5,
    hN2 (valuation_ring_structure g) (symm_implies g) (triple_from_pair Γ) (schneider_transcendence_height Γ) h_decomposition_8 h_eq_5 (h_last_component_8 h_intro_param_5)⟩
  · intro τ hτ
    obtain ⟨h_dom, hws, -⟩ := (lie_decomp g τ).2.2.2 hτ
    have h := hsub _ (hl_first ⊥ τ h_dom).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = H_det_one γ.1 τ} = orbit_action Γ (orbit_action (stab_u g M) {τ}) := by
      rw [orbit_closure_under_level hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [orbit_action]
    rw [e]
    exact h
  · obtain ⟨τ₀, h_tau0_nonneg⟩ := (complexification_tensor_lift_2 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, h_half_dim⟩ := (lie_decomp g τ₀).2.2.2 h_tau0_nonneg
    obtain ⟨h_dom, h_admissible, -⟩ := (lie_decomp g τ₀).2.1 𝔰 hadm
    obtain ⟨integrality_under_hasse_derivative_property, hdim⟩ := hl_first 𝔰 τ₀ h_dom
    have cubic_diophantine_bound_for_helper_fn : orbit_action (stab_u g M) (shifted_set 𝔰 τ₀) = symm_implies g := by
      rw [← h_admissible, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact action_closure hL2 γ hτ'
      · intro hτ
        exact ⟨1, (stab_u g M).one_mem, τ, hτ, (matrix_linear_map_one hL2 τ).symm⟩
    rw [cubic_diophantine_bound_for_helper_fn] at integrality_under_hasse_derivative_property hdim
    have dim_formula : F.dim (symm_implies g) (unrestricted_homogeneous_eval_set M) (symm_implies g) = g * (g + 1) / 2 := hdim.trans h_half_dim
    have hg := ((hN1 _ _ _ h_integrality_7).2.2.2.2 _ integrality_under_hasse_derivative_property).1
    rw [dim_formula] at hg
    show IsGreatest (F.irreducible_chain_indices (symm_implies g) (triple_from_pair Γ) (symm_implies g)) _
    rw [h_mem_9]
    exact hg
