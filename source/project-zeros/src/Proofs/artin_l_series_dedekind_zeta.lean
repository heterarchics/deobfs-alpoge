module

public import Proofs.dedekind_zeta_ratio_identities
public import Proofs.invariant_submodule_index
public import Proofs.induced_character_trace
public import Proofs.restricted_trace_properties
public import Proofs.subrep_quotient_character
public import Proofs.galois_group_lattice
public import Proofs.galois_dedekind_zeta
public import Proofs.prime_ideal_norm_map
public import Proofs.euler_product_convergence
public import Proofs.galois_spectrum_summability
public import Proofs.galois_compositum_existence
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

open NumberField

theorem induced_char_difference_has_no_invariants {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = induced_function H (fun _ => 1) g - induced_function H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, ρ, hχ, h0⟩ := character_difference_representation (left_regular_representation (G := G)) (H_invariant_submodule H')
    (H_invariant_submodule H) (index_antitone_subgroup h) (fun g => index_invariant_under_translation H' g) (fun g => index_invariant_under_translation H g)
    (fun y _ hy => invariant_function_in_index_set H' hy)
  refine ⟨W, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, ρ, fun g => ?_, h0⟩
  rw [hχ g, character_sum_identity_via_induced_function, character_sum_identity_via_induced_function]

theorem mollifier_lattice_identity_no_invariants {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (induced_function (H₁ ⊓ H₂) (fun _ => 1) g + induced_function (H₁ ⊔ H₂) (fun _ => 1) g) -
        (induced_function H₁ (fun _ => 1) g + induced_function H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : H_invariant_submodule H₁ ⊔ H_invariant_submodule H₂ ≤ H_invariant_submodule (H₁ ⊓ H₂) :=
    sup_le (index_antitone_subgroup inf_le_left) (index_antitone_subgroup inf_le_right)
  have hm : ∀ g, ∀ x ∈ H_invariant_submodule H₁ ⊔ H_invariant_submodule H₂, left_regular_representation g x ∈ H_invariant_submodule H₁ ⊔ H_invariant_submodule H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (index_invariant_under_translation H₁ g a ha) (index_invariant_under_translation H₂ g b hb)
  obtain ⟨W, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, ρ, hχ, h0⟩ := character_difference_representation (left_regular_representation (G := G))
    (H_invariant_submodule H₁ ⊔ H_invariant_submodule H₂) (H_invariant_submodule (H₁ ⊓ H₂)) hU hm (fun g => index_invariant_under_translation _ g)
    (fun y _ hy => Submodule.mem_sup_left (invariant_function_in_index_set H₁ hy))
  refine ⟨W, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, ρ, fun g => ?_, h0⟩
  have hs := trace_dim_formula_sup_inf (left_regular_representation g) (H_invariant_submodule H₁) (H_invariant_submodule H₂) (index_invariant_under_translation H₁ g)
    (index_invariant_under_translation H₂ g)
  rw [index_meet_eq_join, character_sum_identity_via_induced_function, character_sum_identity_via_induced_function, character_sum_identity_via_induced_function] at hs
  rw [hχ g, character_sum_identity_via_induced_function]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artin_l_series_subtraction (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    L_function_series (fun g => φ g - ψ g) s = L_function_series φ s - L_function_series ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, galois_l_function.full_series_linear_in_coefficients Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem artin_l_series_addition (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    L_function_series (fun g => φ g + ψ g) s = L_function_series φ s + L_function_series ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, galois_l_function.full_series_linear_in_coefficients Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem dedekind_zeta_as_artin_l_series {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (L_function_series (K := ℚ) (L := M) (induced_function (decomposition_subgroup K M) (fun _ => 1)) s) := by
  rw [← galois_l_function.exp_of_galois_sum_equals_dedekind_zeta (L := M) hs]
  congr 1
  exact (galois_l_function.artin_l_function_galois_invariance (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem dedekind_zeta_intermediate_field_artin {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (L_function_series (K := ℚ) (L := M) (induced_function (fixing_subgroup_of_intermediate_field K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [dedekind_zeta_as_artin_l_series (K := K) (M := M) hs, discriminant_base_change K]

theorem artin_l_series_exponent_is_differentiable (h : galois_rep_L_function_property_spectral_character_approximation) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (L_function_series (rep_character_value ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P h_matrix_identity using hex
  obtain ⟨f, hf, H_product_rule⟩ := hP P h_matrix_identity
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := H_product_rule s hs
  rw [h0, pow_zero, div_one] at h1
  exact (galois_l_function.artin_l_function_euler_product_convergence ρ P h_matrix_identity hs).unique h1

theorem main_result_7 (h : galois_rep_L_function_property_spectral_character_approximation) : dedekind_zeta_ratio_meromorphic_spectral_character_approximation := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := galois_compositum_lift.exists_galois_compositum K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := induced_char_difference_has_no_invariants (discriminant_tower_inequality (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := artin_l_series_exponent_is_differentiable h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekind_zeta_as_artin_l_series (K := L) (M := M) hs, dedekind_zeta_as_artin_l_series (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : rep_character_value ρ = fun g => induced_function (decomposition_subgroup L M) (fun _ => 1) g -
      induced_function (decomposition_subgroup K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, artin_l_series_subtraction _ _ hs]
  ring

theorem main_result_alt (h : galois_rep_L_function_property_spectral_character_approximation) : dedekind_zeta_lattice_identity_spectral_character_approximation := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, h_galois_compositum, _, t_injective, _, h_galois_lift⟩ := galois_compositum_lift.exists_galois_compositum ℚ M₀
  clear h_galois_lift t_injective h_galois_compositum
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := mollifier_lattice_identity_no_invariants (fixing_subgroup_of_intermediate_field K₁ M) (fixing_subgroup_of_intermediate_field K₂ M)
  obtain ⟨f, hf, hfe⟩ := artin_l_series_exponent_is_differentiable h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [dedekind_zeta_intermediate_field_artin (M := M) (K₁ ⊔ K₂) hs, dedekind_zeta_intermediate_field_artin (M := M) (K₁ ⊓ K₂) hs,
    dedekind_zeta_intermediate_field_artin (M := M) K₁ hs, dedekind_zeta_intermediate_field_artin (M := M) K₂ hs, galois_group_sup_is_inf, galois_group_inf_is_sup,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : rep_character_value ρ = fun g =>
      (induced_function (fixing_subgroup_of_intermediate_field K₁ M ⊓ fixing_subgroup_of_intermediate_field K₂ M) (fun _ => 1) g +
        induced_function (fixing_subgroup_of_intermediate_field K₁ M ⊔ fixing_subgroup_of_intermediate_field K₂ M) (fun _ => 1) g) -
      (induced_function (fixing_subgroup_of_intermediate_field K₁ M) (fun _ => 1) g + induced_function (fixing_subgroup_of_intermediate_field K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, artin_l_series_subtraction _ _ hs, artin_l_series_addition _ _ hs, artin_l_series_addition _ _ hs]
  ring

end spectral_character_approximation.galois_trace_artin
