import Mathlib
import Proofs.norm_decay_estimate
import Proofs.homogeneous_norm_relation
import Proofs.matrix_differentiability_2
import Proofs.holomorphic_convex_vanishing
import Proofs.uniform_covering_bound
import Proofs.symmetric_perturbation_chain

set_option autoImplicit false

namespace automorphic_forms.is_regular_zero
open Matrix Complex Filter Topology matrix_quadratic_form_bounds

variable {g : ℕ} {Δ : Subgroup (multiplicative_submultiplicative g)}

private lemma scalar_multiple_product_scaling {M : ℕ} {τ τ' : triplet_structure g} {t : ℂ} (T : Finset (separating_model_data g M))
    (h : rational_theta_series M τ' = t • rational_theta_series M τ) : Z_F_family M T τ' = t ^ T.card * Z_F_family M T τ := by
  simp only [Z_F_family, h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]

private lemma product_norm_bound_matrix_quadratic_form_bounds {M : ℕ} (T : Finset (separating_model_data g M)) (τ : triplet_structure g) :
    ‖Z_F_family M T τ‖ ≤ ‖rational_theta_series M τ‖ ^ T.card := by
  rw [Z_F_family, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (rational_theta_series M τ) i

private lemma finite_set_preserves_property {M : ℕ} (hθ : ∀ i, differentiable_on_matrix_subset fun τ : triplet_structure g => rational_theta_series M τ i)
    (T : Finset (separating_model_data g M)) : differentiable_on_matrix_subset (Z_F_family M T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [differentiable_on_matrix_subset, Z_F_family, differentiableOn_const]
  | insert i T hi ih =>
    simp only [differentiable_on_matrix_subset, Z_F_family, Finset.prod_insert hi] at ih ⊢
    exact (hθ i).mul ih

theorem is_lift_unique {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (hL : filtration_pair g M 𝒯) {𝔩 : Lie g} {τ₀ : triplet_structure g} (hN : compatible_tau_lie 𝔩 τ₀)
    (hΔ : admissible_subgroup_condition M (shifted_set 𝔩 τ₀) Δ) : ∃ C : ℕ, ∀ k : ℕ, ∃ E : Finset (triplet_structure g), ↑E ⊆ shifted_set 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ product_height 𝔩 τ₀ ∧
      ∀ u, growth_condition_period_domain_smoothness_and_growth (shifted_set 𝔩 τ₀) Δ M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ shifted_set 𝔩 τ₀, u τ = 0 := by
  classical
  have h2 := index_type_option_holds
  have h3 := main_result_10
  have h4 := main_module_assembly
  have reduction_coordinate_height_dichotomy := uniform_covering_bound_finite_family_holds
  have z_sub_x_ne_zero := non_splitting_chain_holds
  obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := id hL
  have h_tau0_nonneg : τ₀ ∈ symm_implies g := hN.1
  have hws : shifted_set 𝔩 τ₀ ⊆ symm_implies g := fun τ hτ => hτ.1
  obtain ⟨T, hT, type_nonempty⟩ := hB.Z_F_family τ₀ h_tau0_nonneg
  have hcard : T.card = 4 ^ g := hB.card T hT
  obtain ⟨K, h_k_exists, hKc, hK⟩ := construct_lattice_data hL hN hΔ hT
  obtain ⟨D, Φ, hΦ⟩ := h3 g 𝔩 τ₀ hN
  obtain ⟨Ψ, h_psi_2, h_inverse_3⟩ := hΦ.inv
  have phi_in_coset : ∀ x ∈ D, Φ x ∈ shifted_set 𝔩 τ₀ := fun x hx => hΦ.g_S_bound ▸ Set.mem_image_of_mem Φ hx
  obtain ⟨hstab, -, -, hnz, -⟩ := h2 g M 𝒯 hL
  have first_component_5 := (z_sub_x_ne_zero g M 𝒯 hL (shifted_set 𝔩 τ₀) τ₀ _ D Φ hws hΦ).1
  have hθ : ∀ i, differentiable_on_matrix_subset fun τ : triplet_structure g => rational_theta_series M τ i := hB.jet_implies
  have hwc : ContinuousOn (fun x => ‖rational_theta_series M (Φ x)‖) D :=
    (continuousOn_pi.2 fun i => (first_component_5 _ (hθ i)).continuousOn).norm
  have h_ne_zero_5 : ∀ x ∈ D, 0 < ‖rational_theta_series M (Φ x)‖ := fun x hx =>
    norm_pos_iff.2 (hnz _ (hws (phi_in_coset x hx)))
  have h_image_subset_2 : Ψ '' K ⊆ D := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ' : τ ∈ Φ '' D := by rw [hΦ.g_S_bound]; exact h_k_exists hτ
    obtain ⟨x, hx, rfl⟩ := hτ'
    rw [h_inverse_3 x hx]
    exact hx
  have h_image_compact : IsCompact (Ψ '' K) := hKc.image_of_continuousOn (h_psi_2.mono (h_k_exists.trans hws))
  obtain ⟨C₆, h_coord_height_2⟩ := reduction_coordinate_height_dichotomy _ D (Ψ '' K) _ hΦ.op h_image_compact h_image_subset_2 hwc h_ne_zero_5
  refine ⟨C₆ * (4 ^ g + 1) ^ product_height 𝔩 τ₀, fun k => ?_⟩
  obtain ⟨E₀, energy_bound_2, h_bound_19, h_disjoint_surj_3⟩ := h_coord_height_2 (4 ^ g * (k + 1) + k)
  refine ⟨E₀.image Φ, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact phi_in_coset x (energy_bound_2 hx)
  · refine Finset.card_image_le.trans (h_bound_19.trans (le_of_eq ?_))
    rw [show 4 ^ g * (k + 1) + k + 1 = (4 ^ g + 1) * (k + 1) by ring, mul_pow, mul_assoc]
  intro u hu hE
  have hf1 := first_component_5 _ ((finite_set_preserves_property hθ T).pow (k + 1))
  have hf2 := differentiable_composition hΦ hu.jet_implies
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x ∈ E₀, Z_F_family M T (Φ x) ^ (k + 1) * u (Φ x) = 0 := fun x hx => by
    rw [hE (Φ x) (Finset.mem_image_of_mem Φ hx), mul_zero]
  have bounded_subset_cardinality : ∀ s : ℝ, 0 ≤ s → (∀ τ ∈ shifted_set 𝔩 τ₀,
      ‖Z_F_family M T τ ^ (k + 1) * u τ‖ ≤ s * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k)) →
      ∀ τ ∈ shifted_set 𝔩 τ₀, ‖Z_F_family M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro s hs hPs τ hτ
    rcases hK k u s hu hs hPs τ hτ with ⟨γ, hγ, τ', hτ', rfl⟩ | h
    · have h_in_image : τ' ∈ Φ '' D := by rw [hΦ.g_S_bound]; exact h_k_exists hτ'
      obtain ⟨x, hx, rfl⟩ := h_in_image
      have hxs : Φ x ∈ symm_implies g := hws (phi_in_coset x hx)
      have key : ‖Z_F_family M T (Φ x) ^ (k + 1) * u (Φ x)‖ ≤
          s / 2 * ‖rational_theta_series M (Φ x)‖ ^ (4 ^ g * (k + 1) + k) :=
        h_disjoint_surj_3 (fun y => Z_F_family M T (Φ y) ^ (k + 1) * u (Φ y)) s (hf1.mul hf2) house_zero_eq_zero_house_function_and_theta_polynomials
          (fun y hy => hPs (Φ y) (phi_in_coset y hy)) x ⟨Φ x, hτ', h_inverse_3 x hx⟩
      obtain ⟨t, -, ht⟩ := (hstab γ).1  (hΔ.le hγ) (Φ x) hxs
      have e1 : Z_F_family M T (multiplicative_action_instance γ.1 (Φ x)) ^ (k + 1) * u (multiplicative_action_instance γ.1 (Φ x)) =
          t ^ (4 ^ g * (k + 1) + k) *   (Z_F_family M T (Φ x) ^ (k + 1) * u (Φ x)) := by
        rw [scalar_multiple_product_scaling T ht,               hu.inv _ (phi_in_coset x hx) _ hτ t ⟨⟨γ, hγ, rfl⟩, ht⟩, hcard]
        generalize 4 ^ g = N
        ring
      rw [e1, ht, norm_mul, norm_smul,  norm_pow, mul_pow]
      calc ‖t‖ ^ (4 ^ g * (k + 1) + k)  * ‖Z_F_family M T (Φ x) ^ (k + 1) * u (Φ x)‖
          ≤ ‖t‖ ^ (4 ^ g * (k + 1) +    k) * (s / 2 * ‖rational_theta_series M (Φ x)‖ ^ (4 ^ g * (k + 1) + k)) :=
            mul_le_mul_of_nonneg_left   key (by positivity)
        _ = _ := by ring
    · exact h
  obtain ⟨auxiliary_structure_parametric_polynomial_construction_3, h_unit_cofactor⟩ := hu.bdd
  have hP0 : ∀ τ ∈ shifted_set 𝔩 τ₀,
      ‖Z_F_family M T τ ^ (k + 1) * u τ‖ ≤ max auxiliary_structure_parametric_polynomial_construction_3 0 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro τ hτ
    have h1 : ‖Z_F_family M T τ‖ ≤ ‖rational_theta_series M τ‖ ^ (4 ^ g) := hcard ▸ product_norm_bound_matrix_quadratic_form_bounds T τ
    rw [norm_mul, norm_pow]
    calc ‖Z_F_family M T τ‖ ^ (k + 1) * ‖u τ‖
        ≤ (‖rational_theta_series M τ‖ ^ (4 ^ g)) ^ (k + 1) * (max auxiliary_structure_parametric_polynomial_construction_3 0 * ‖rational_theta_series M τ‖ ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            ((h_unit_cofactor τ hτ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = max auxiliary_structure_parametric_polynomial_construction_3 0 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
          rw [← pow_mul, pow_add]
          ring
  have h_coset_prop : ∀ j : ℕ, ∀ τ ∈ shifted_set 𝔩 τ₀,
      ‖Z_F_family M T τ ^ (k + 1) * u τ‖ ≤ max auxiliary_structure_parametric_polynomial_construction_3 0 / 2 ^ j * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k) := by
    intro j
    induction j with
    | zero => simpa using hP0
    | succ j ih =>
      have := bounded_subset_cardinality _ (by positivity) ih
      simpa [pow_succ, div_div] using this
  have hF0 : ∀ τ ∈ shifted_set 𝔩 τ₀, Z_F_family M T τ ^ (k + 1) * u τ = 0 := by
    intro τ hτ
    have hlim : Tendsto (fun j : ℕ => max auxiliary_structure_parametric_polynomial_construction_3 0 / 2 ^ j * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k))
        atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := max auxiliary_structure_parametric_polynomial_construction_3 0)).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).mul_const
        (‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k))
      rwa [zero_mul] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim fun j => h_coset_prop j τ hτ)
  intro τ hτ
  have hτ' : τ ∈ Φ '' D := by rw [hΦ.g_S_bound]; exact hτ
  obtain ⟨x, hx, rfl⟩ := hτ'
  rcases (h4 _ D _ hΦ.op hΦ.conv hf1).2 _ hf2 (fun y hy => hF0 _ (phi_in_coset y hy)) with h | h
  · exact absurd (h 0 hΦ.zero) (by rw [hΦ.val]; exact pow_ne_zero _ type_nonempty)
  · exact h x hx

end automorphic_forms.is_regular_zero
