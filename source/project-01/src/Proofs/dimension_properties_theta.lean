import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.homogeneous_norm_relation
import Proofs.matrix_differentiability_2
import Proofs.holomorphic_convex_vanishing
import Proofs.quadratic_form_group_action
import Proofs.uniform_covering_bound
import Proofs.symmetric_perturbation_chain

set_option autoImplicit false

namespace matrix_quadratic_form_bounds
open Matrix Complex Filter Topology

variable {g : ℕ}

private lemma scalar_multiple_product_scaling {M : ℕ} {τ τ' : valuation_ring_structure g} {t : ℂ} (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))
    (h : rational_theta_series M τ' = t • rational_theta_series M τ) : chi_extended M T τ' = t ^ T.card * chi_extended M T τ := by
  simp only [chi_extended, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma product_norm_bound_matrix_quadratic_form_bounds {M : ℕ} (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) (τ : valuation_ring_structure g) :
    ‖chi_extended M T τ‖ ≤ ‖rational_theta_series M τ‖ ^ T.card := by
  rw [chi_extended, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (rational_theta_series M τ) i

private lemma finite_set_preserves_property {M : ℕ} (hθ : ∀ i, differentiable_on_matrix_subset fun τ : valuation_ring_structure g => rational_theta_series M τ i)
    (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : differentiable_on_matrix_subset (chi_extended M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [differentiable_on_matrix_subset, chi_extended, differentiableOn_const]
  | insert i T hi ih =>
    simp only [differentiable_on_matrix_subset, chi_extended, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

private theorem dimension_properties_from_six_hypotheses (h2 : index_type_option) (h3 : coeff_map_ideal_image) (h4 : rational_or_closure_prop) (h5 : etale_subring_valuation) (reduction_coordinate_height_dichotomy : height_bound_thue_siegel) (z_sub_x_ne_zero : non_splitting_chain) : dimension_properties := by
  classical
  intro g M 𝒯 hL 𝔩 τ₀ hN
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have h_tau0_nonneg : τ₀ ∈ symm_implies g := hN.1
  have hws : shifted_set 𝔩 τ₀ ⊆ symm_implies g := fun τ hτ => hτ.1
  obtain ⟨T, hT, type_nonempty⟩ := hB.chi_extended τ₀ h_tau0_nonneg
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, h_k_exists, hKc, hK⟩ := h5 g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, h_psi_2, h_inverse_2⟩ := hΦ.inv
  have phi_in_coset : ∀ x ∈ D, Φ x ∈ shifted_set 𝔩 τ₀ := fun x hx => hΦ.mapped_sub ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have first_component_3 := (z_sub_x_ne_zero g M 𝒯 hL (shifted_set 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, differentiable_on_matrix_subset fun τ : valuation_ring_structure g => rational_theta_series M τ i := hB.c_prime_is_valid
  have hwc : ContinuousOn (fun x => ‖rational_theta_series M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (first_component_3 _ (hθ i)).continuousOn).norm
  have h_ne_zero_7 : ∀ x ∈ D, 0 < ‖rational_theta_series M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (phi_in_coset x hx)))
  have h_image_subset_2 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.mapped_sub]; exact h_k_exists hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [h_inverse_2 x hx]
    exact hx
  have h_image_compact : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (h_psi_2.mono (h_k_exists.trans hws))
  obtain ⟨C₆, h_coord_height_2⟩ := reduction_coordinate_height_dichotomy _ D (Ψ '' K) _ hΦ.op h_image_compact h_image_subset_2 hwc h_ne_zero_7
  refine ⟨C₆ * (4 ^ g + 1) ^ ex_mem_degree_sum 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, energy_bound_2, h_bound_18, h_disjoint_surj_2⟩ := h_coord_height_2 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact phi_in_coset x (energy_bound_2 hx)
  · refine Finset.card_image_le.trans (h_bound_18.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := first_component_3 _ ((finite_set_preserves_property hθ T).pow (k + 1))
  have hf2 := first_component_3 _ hu.c_prime_is_valid
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x ∈ E₀, chi_extended M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have lemma_cardinality_bound : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ shifted_set 𝔩 τ₀,
      ‖chi_extended M T τ ^ (k + 1) * u τ‖ ≤ s * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ shifted_set 𝔩 τ₀, ‖chi_extended M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have h_in_image : τ' ∈ Φ '' D := by rw [hΦ.mapped_sub]; exact h_k_exists hτ'
      obtain ⟨x, hx, rfl⟩ := h_in_image
      have hxs : Φ x ∈ symm_implies g := hws (phi_in_coset x hx)
      have key : ‖chi_extended M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖rational_theta_series M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        h_disjoint_surj_2 (fun y => chi_extended M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) house_zero_eq_zero_house_function_and_theta_polynomials
          (fun y hy => hPs (Φ y) (phi_in_coset y hy)) x ⟨Φ x, hτ', h_inverse_2 x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  hγ (Φ x) hxs
      have e1 : chi_extended M T (H_det_one γ.1 (Φ x)) ^ (k + 1) * u (H_det_one γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (chi_extended M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [scalar_multiple_product_scaling T ht,               hu.inv _ hxs _ (hws hτ) t ht, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖chi_extended M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖rational_theta_series M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨jacobian_rank_deficient, h_unit_cofactor⟩ := hu.bdd
  have hP0 : ∀ τ ∈ shifted_set 𝔩 τ₀,
      ‖chi_extended M T τ ^ (k + 1) * u τ‖ ≤ max jacobian_rank_deficient 0 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖chi_extended M T τ‖ ≤ ‖rational_theta_series M τ‖ ^ (4 ^ g) := hcard ▸ product_norm_bound_matrix_quadratic_form_bounds T τ
    rw [norm_mul, norm_pow]
    calc ‖chi_extended M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖rational_theta_series M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max jacobian_rank_deficient 0 * ‖rational_theta_series M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((h_unit_cofactor τ (hws hτ)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max jacobian_rank_deficient 0 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have h_coset_prop : ∀ j : ℕ, ∀ τ ∈ shifted_set 𝔩 τ₀,
      ‖chi_extended M T τ ^ (k + 1) * u τ‖ ≤ max jacobian_rank_deficient 0 / 2 ^ j * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := lemma_cardinality_bound _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ shifted_set 𝔩 τ₀, chi_extended M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max jacobian_rank_deficient 0 / 2 ^ j * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max jacobian_rank_deficient 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => h_coset_prop j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.mapped_sub]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (phi_in_coset y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ type_nonempty)
  · exact h x hx

theorem dimension_properties_unconditional : dimension_properties :=
  dimension_properties_from_six_hypotheses index_type_option_holds main_result_14 main_module_assembly approximation_transfer_to_covering_holds uniform_covering_bound_finite_family_holds non_splitting_chain_holds

end matrix_quadratic_form_bounds
