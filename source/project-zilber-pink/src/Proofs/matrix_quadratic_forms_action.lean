import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.group_action_height_bounds

variable {g : ℕ}

private theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem group_action_preserves_subset (hL : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance δ.1 τ ∈ symm_implies g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem witt_matrix_action_mul (hL : symplectic_action_axiom) (δ ε : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance ε.1 (multiplicative_action_instance δ.1 τ) = multiplicative_action_instance (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => mobius_transform_matrix_quadratic_form_bounds α τ) (int_to_rat_mul ε.1 δ.1).symm

private theorem action_inverse_cancels_orbit_closure_filter (hL : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance δ⁻¹.1 (multiplicative_action_instance δ.1 τ) = τ := by
  rw [witt_matrix_action_mul hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : omega_is_good ((1 : multiplicative_submultiplicative g).1) = 1 :=
    show (1 : matrix_over g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem group_action_left_inv (hL : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance δ.1 (multiplicative_action_instance δ⁻¹.1 τ) = τ := by
  simpa using action_inverse_cancels_orbit_closure_filter hL δ⁻¹ hτ

private theorem action_image_subset_group_action_height_bounds (hL : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {S : Set (triplet_structure g)} (hS : S ⊆ symm_implies g) :
    multiplicative_action_instance δ.1 '' S ⊆ symm_implies g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact group_action_preserves_subset hL δ (hS hσ)

private theorem action_inverse_image_right (hL : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {S : Set (triplet_structure g)} (hS : S ⊆ symm_implies g) :
    multiplicative_action_instance δ⁻¹.1 '' (multiplicative_action_instance δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [action_inverse_cancels_orbit_closure_filter hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, action_inverse_cancels_orbit_closure_filter hL δ (hS hτ)⟩

private theorem action_inverse_image_forward_image_eq (hL : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {S : Set (triplet_structure g)} (hS : S ⊆ symm_implies g) :
    multiplicative_action_instance δ.1 '' (multiplicative_action_instance δ⁻¹.1 '' S) = S := by
  simpa using action_inverse_image_right hL δ⁻¹ hS

private theorem filter_set_subset_of_base {𝓕 : Set (triplet_structure g → ℂ)} {W : Set (triplet_structure g)} (h : ring_like_structure_on_relation 𝓕 W) :
    W ⊆ symm_implies g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem fundamental_domain_subset_group_action_height_bounds (hL : symplectic_action_axiom) {Γ : Subgroup (multiplicative_submultiplicative g)} {S : Set (triplet_structure g)} (h : schneider_transcendence_height Γ S) :
    S ⊆ symm_implies g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact group_action_preserves_subset hL γ hτ.1

section
variable {M : ℕ} (hL : symplectic_action_axiom)
  (hA : ∀ (γ : multiplicative_submultiplicative g) W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance γ.1 '' W))
include hL hA

private theorem filter_image_preservation (δ : multiplicative_submultiplicative g) {W : Set (triplet_structure g)} (hW : is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W) :
    is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance δ.1 '' W) := by
  obtain ⟨hc, kernel_nonzero, hirr⟩ := hW
  refine ⟨hA δ W hc, kernel_nonzero.image _, fun A B h_chart_def hBc hsub => ?_⟩
  have hWs := filter_set_subset_of_base hc
  have hcov : W ⊆ multiplicative_action_instance δ⁻¹.1 '' A ∪ multiplicative_action_instance δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, action_inverse_cancels_orbit_closure_filter hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, action_inverse_cancels_orbit_closure_filter hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ h_chart_def) (hA _ _ hBc) hcov with h | h
  · left
    calc multiplicative_action_instance δ.1 '' W ⊆ multiplicative_action_instance δ.1 '' (multiplicative_action_instance δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := action_inverse_image_forward_image_eq hL δ (filter_set_subset_of_base h_chart_def)
  · right
    calc multiplicative_action_instance δ.1 '' W ⊆ multiplicative_action_instance δ.1 '' (multiplicative_action_instance δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := action_inverse_image_forward_image_eq hL δ (filter_set_subset_of_base hBc)

private theorem hull_monotone_under_group_action (δ : multiplicative_submultiplicative g) {W : Set (triplet_structure g)} (hW : W ⊆ symm_implies g) :
    irreducible_chain_indices (unrestricted_homogeneous_eval_set M) W ⊆ irreducible_chain_indices (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => multiplicative_action_instance δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨filter_image_preservation hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ symm_implies g := fun k => (hsub k).2.trans hW
  show multiplicative_action_instance δ.1 '' c i < multiplicative_action_instance δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← action_inverse_image_right hL δ (hs i), heq, action_inverse_image_right hL δ (hs j)]

private theorem group_action_preserves_dimension (δ : multiplicative_submultiplicative g) {W : Set (triplet_structure g)} (hW : W ⊆ symm_implies g) :
    dim (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance δ.1 '' W) = dim (unrestricted_homogeneous_eval_set M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (hull_monotone_under_group_action hL hA δ hW)
  calc irreducible_chain_indices (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance δ.1 '' W)
      ⊆ irreducible_chain_indices (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance δ⁻¹.1 '' (multiplicative_action_instance δ.1 '' W)) :=
        hull_monotone_under_group_action hL hA δ⁻¹ (action_image_subset_group_action_height_bounds hL δ hW)
    _ = irreducible_chain_indices (unrestricted_homogeneous_eval_set M) W := by rw [action_inverse_image_right hL δ hW]

private theorem dim_invariant_under_group_action
    (hs : ∀ S, schneider_transcendence_height (lift_matrix_invariance g M) S → ∀ γ : multiplicative_submultiplicative g, schneider_transcendence_height (lift_matrix_invariance g M) (multiplicative_action_instance γ.1 '' S))
    (hl : ∀ p ∈ symm_implies g, IsLeast {S | schneider_transcendence_height (lift_matrix_invariance g M) S ∧ p ∈ S} (neighborhood_set_construction M p))
    (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M (multiplicative_action_instance γ.1 τ)) = dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (group_action_preserves_subset hL γ hτ)
  have heq : neighborhood_set_construction M (multiplicative_action_instance γ.1 τ) = multiplicative_action_instance γ.1 '' neighborhood_set_construction M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : neighborhood_set_construction M τ ⊆ multiplicative_action_instance γ⁻¹.1 '' neighborhood_set_construction M (multiplicative_action_instance γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, action_inverse_cancels_orbit_closure_filter hL γ hτ⟩
    calc multiplicative_action_instance γ.1 '' neighborhood_set_construction M τ ⊆ multiplicative_action_instance γ.1 '' (multiplicative_action_instance γ⁻¹.1 '' neighborhood_set_construction M (multiplicative_action_instance γ.1 τ)) := Set.image_mono hsub
      _ = neighborhood_set_construction M (multiplicative_action_instance γ.1 τ) := action_inverse_image_forward_image_eq hL γ (fundamental_domain_subset_group_action_height_bounds hL h2.1.1)
  rw [heq, group_action_preserves_dimension hL hA γ (fundamental_domain_subset_group_action_height_bounds hL h1.1.1)]

end

end matrix_quadratic_form_bounds.group_action_height_bounds

open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.group_action_height_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_composition_theorem_chain : matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.axiom_equivariance → matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.F.lie_algebra_padic_definitions → matrix_quadratic_form_bounds.spec_condition_b → matrix_quadratic_form_bounds.irreducible_triple_structure := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, exists_integer_valued_element_sharing_kernel⟩ := hT g M 𝒯 hl
  have h_cover_4 := fun q hq => (exists_integer_valued_element_sharing_kernel q hq).1
  obtain ⟨W', hW', h_subspace_3, h_witness_31, hdim, h_level_relation⟩ := left_kernel_of_one_minus_eps
  have w_subset_symm : W' ⊆ symm_implies g := filter_set_subset_of_base hW'.1
  have teich_dim_eq : dim (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance γ⁻¹.1 '' W') = dim (unrestricted_homogeneous_eval_set M) W' := group_action_preserves_dimension hL nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ⁻¹ w_subset_symm
  refine ⟨multiplicative_action_instance γ⁻¹.1 '' W', filter_image_preservation hL nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ⁻¹ hW', ⟨_, h_subspace_3, action_inverse_cancels_orbit_closure_filter hL γ hp⟩, ?_,
    hdim.trans_eq teich_dim_eq.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, boolean_component_weight, rfl⟩ := h_witness_31 hτ'
    rwa [action_inverse_cancels_orbit_closure_filter hL γ (hV boolean_component_weight)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := group_action_preserves_subset hL γ⁻¹ (w_subset_symm hτ')
    calc dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M (multiplicative_action_instance γ⁻¹.1 τ')) = dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M τ') := by
          rw [← dim_invariant_under_group_action hL nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hs h_cover_4 γ hτ, group_action_left_inv hL γ (w_subset_symm hτ')]
      _ ≤ dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M (multiplicative_action_instance γ.1 p)) + dim (unrestricted_homogeneous_eval_set M) W' := h_level_relation τ' hτ'
      _ = dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M p) + dim (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance γ⁻¹.1 '' W') := by
          rw [dim_invariant_under_group_action hL nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hs h_cover_4 γ hp, teich_dim_eq]
