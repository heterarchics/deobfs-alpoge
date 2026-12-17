import Mathlib
import Proofs.quadratic_form_bounds_7
import Proofs.symplectic_mobius_action
import Proofs.lie_cone_orbit_closure
import Proofs.lie_ideal_conjugation
import Proofs.symplectic_quadratic_bounds
import Proofs.group_action_orbit_finiteness_3

set_option autoImplicit false
namespace matrix_quadratic_form_bounds

variable {g : ℕ}

private lemma int_to_rat_mul (a b : matrix_over g ℤ) : omega_is_good (a * b) = omega_is_good a * omega_is_good b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma action_composition_group_action_height_bounds_2 (hL2 : symplectic_action_axiom) (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) = multiplicative_action_instance (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : multiplicative_submultiplicative g) : matrix_over g ℤ) = γ.1 * δ.1 from rfl, int_to_rat_mul]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma group_action_one_matrix_quadratic_form_bounds (hL2 : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : multiplicative_submultiplicative g) : matrix_over g ℤ) = 1 from rfl, ring_hom_one_matrix_quadratic_form_bounds_2]
  exact (h3 τ).1

private lemma action_inverse_cancels_orbit_closure_filter (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (γ⁻¹).1 (multiplicative_action_instance γ.1 τ) = τ := by
  rw [action_composition_group_action_height_bounds_2 hL2 _ _ hτ, inv_mul_cancel, group_action_one_matrix_quadratic_form_bounds hL2]

private lemma group_action_left_inv (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 (multiplicative_action_instance (γ⁻¹).1 τ) = τ := by
  rw [action_composition_group_action_height_bounds_2 hL2 _ _ hτ, mul_inv_cancel, group_action_one_matrix_quadratic_form_bounds hL2]

theorem axiom_open_intersection_smooth_matrix_quadratic_form_bounds : local_orbit_stability := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, h_fiber_extension, tau_one_witness⟩
  have hL2 := helper_lemma
  obtain ⟨h_slice_2, h_slice, -, hsub, -⟩ := slice_set_lattice_properties_result g 𝔩 τ₀ hN
  have h_valuation_filtration_2 : ∀ γ : multiplicative_submultiplicative g, ∃ coset_elem τ', compatible_tau_lie coset_elem τ' ∧ multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = shifted_set coset_elem τ' ∧
      product_height coset_elem τ' = product_height 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := symplectic_group_preserves_slices g _ (h2 γ).1
    obtain ⟨coset_elem, h_witness_55⟩ := hcj 𝔩
    obtain ⟨-, -, h_prod_bound⟩ := hcon 𝔩 coset_elem h_witness_55
    obtain ⟨h_dom, -, -, h_zero_locus_prop, h_half_dim⟩ := h_prod_bound τ₀ hN.1
    refine ⟨coset_elem, _, h_dom hN, ?_, h_half_dim⟩
    rw [← h_zero_locus_prop]
    exact Set.image_congr fun τ _ => h1 _ _
  have coset_invariance : ∀ γ : multiplicative_submultiplicative g, shifted_set 𝔩 τ₀ ⊆ multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ → multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = shifted_set 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨coset_elem, τ', hN', one_point_weighted_sum_probabilistic_independence_bounds, h_half_dim⟩ := h_valuation_filtration_2 γ
    rw [one_point_weighted_sum_probabilistic_independence_bounds] at hXZ ⊢
    obtain ⟨-, h_slice_prop, -, -, -⟩ := slice_set_lattice_properties_result g coset_elem τ' hN'
    obtain ⟨h_triple, h_coset_eq, h_tau_last⟩ := h_slice_prop τ₀ (hXZ h_slice_2)
    rw [← h_coset_eq] at hXZ ⊢
    exact (((hsub coset_elem h_triple).2 hXZ).2 (by rw [h_tau_last, h_half_dim])).symm
  obtain ⟨O₁, K, h_gaussian, h_coordinate_dependence, hK, hKs, h_coord_bound⟩ := (main_finiteness_implies_coordinate_dependence_bound g).2.2.2.2 τ₁ tau_one_witness.1
  have hfin : (orbit_intersect_set (shifted_set 𝔩 τ₀) K).Finite := (center_loci_compact_finiteness_and_factorization g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (triplet_structure g)) := {Z ∈ orbit_intersect_set (shifted_set 𝔩 τ₀) K | Z ≠ shifted_set 𝔩 τ₀}
  have finite_subset : 𝒳.Finite := hfin.subset fun Z one_point_weighted_sum_probabilistic_independence_bounds => one_point_weighted_sum_probabilistic_independence_bounds.1
  have coset_decomposition : ∀ Z ∈ 𝒳, ∃ coset_elem τ', compatible_tau_lie coset_elem τ' ∧ Z = shifted_set coset_elem τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨coset_elem, τ', hN', one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := h_valuation_filtration_2 γ
    exact ⟨coset_elem, τ', hN', one_point_weighted_sum_probabilistic_independence_bounds⟩
  obtain ⟨hN₁, h_exists_22, -⟩ := h_slice τ₁ tau_one_witness
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ shifted_set 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := slice_set_lattice_properties_result g 𝔩 τ₁ hN₁
    obtain ⟨Z, h_cover_exists_3, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter h_gaussian) ⟨h_fiber_extension, h_coordinate_dependence⟩ finite_subset coset_decomposition
      (by rw [h_exists_22]; exact hcon)
    rw [h_exists_22] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, kernel_nonzero⟩ := h_cover_exists_3
    exact kernel_nonzero (coset_invariance γ hXZ)
  obtain ⟨τ₂, ⟨⟨first_component, tau2_inner_pair⟩, tau2_property⟩, tau2_result⟩ := hτ₂
  have hclosed : ∀ τ ∈ symm_implies g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ h_tendsto_12 h_scaling_factor
    rw [finite_subset.closure_sUnion, Set.mem_iUnion₂] at h_scaling_factor
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, obtained_fourth⟩ := h_scaling_factor
    obtain ⟨coset_elem, τ', hN', rfl⟩ := coset_decomposition Z one_point_weighted_sum_probabilistic_independence_bounds
    exact ⟨_, one_point_weighted_sum_probabilistic_independence_bounds, (slice_set_lattice_properties_result g coset_elem τ' hN').2.2.1 τ h_tendsto_12 obtained_fourth⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter h_gaussian).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨first_component, tau2_inner_pair⟩, fun hc => tau2_result (hclosed τ₂ tau2_property.1 hc)⟩, tau2_property⟩, ?_⟩
  rintro τ ⟨⟨⟨-, h_component_2⟩, h_scaling_factor⟩, h_mem_pair_2⟩ γ hden_2
  have h_tendsto_12 : τ ∈ symm_implies g := h_mem_pair_2.1
  have hinv : multiplicative_action_instance (γ⁻¹).1 '' shifted_set 𝔩 τ₀ = shifted_set 𝔩 τ₀ := by
    by_contra kernel_nonzero
    have obtained_fourth : τ ∈ multiplicative_action_instance (γ⁻¹).1 '' shifted_set 𝔩 τ₀ := ⟨_, hden_2, action_inverse_cancels_orbit_closure_filter hL2 γ h_tendsto_12⟩
    exact h_scaling_factor (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, obtained_fourth, h_coord_bound ⟨h_component_2, h_tendsto_12⟩⟩, kernel_nonzero⟩, obtained_fourth⟩)
  calc multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = multiplicative_action_instance γ.1 '' (multiplicative_action_instance (γ⁻¹).1 '' shifted_set 𝔩 τ₀) := by rw [hinv]
    _ = shifted_set 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => group_action_left_inv hL2 γ hx.1).trans                           (Set.image_id _)

end matrix_quadratic_form_bounds
