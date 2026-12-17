import Proofs.transcendental_degree_conjectures
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField

theorem step_bound_transfer {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.frame_K_of_other_place ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.h_derivation_coeff_formula k F P P.frame_K_of_other_place a b (P.valuation_uniformizer_val hC.h_val_surjective) hab).1.2 hz u hu

theorem opaque_main_implication_transcendental_degree_main_implications : extended_scheme_implies_frame_degree_bound := by
  intro extended_scheme_structure_instance k F _ _ _ _ X hV
  have hC := extended_scheme_structure_instance.def_X
  have h_intro_42 := extended_scheme_structure_instance.pairing
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hK0 := hC.trivial_on_base
  have hR := hC.valuation_ring_char
  have hP := hC.h_val_surjective
  have morphism_evaluation_at_points := hC.valuation_finite_support_3
  have hI := hC.valuation_ring_membership
  have hE := hC.exists_derivation_unit
  have hO := hC.derivation_scaling_value
  have h_k_prop := hC.frame_k_formula
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have pred_trace : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : divisor_data k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (property_closed_under_division k X.x)
  have hLP : ∀ P : valuation_subring_data_reduced_basis_valuation k F, L P = max 0 (-P.to_fin_conversion X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, valuation_agrees_with morphism_evaluation_at_points hx0 P]
  have hu : ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.to_fin_conversion (X.D u) = 2 * max 0 (-P.to_fin_conversion X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases independent_on_Z : P.upper_tail_sup 0 X.x
    · refine ⟨X.x, (hR k F P _).2 independent_on_Z, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.iff_le_valuation hx0).1 independent_on_Z
      rw [X.hD, P.height_one_valuation_one hM, max_eq_left (by omega : -P.to_fin_conversion X.x ≤ 0)]
      ring
    · have hlt : P.to_fin_conversion X.x < 0 := by
        by_contra h
        exact independent_on_Z (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.valuation_inv_negates hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.valuation_neg_symmetry hM,
          P.valuation_nat_pow_scales hM (inv_ne_zero hx0), P.valuation_inv_negates hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.to_fin_conversion X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : valuation_subring_data_reduced_basis_valuation k F, 0 ≤ X.K P + 2 * max 0 (-P.to_fin_conversion X.x) := by
    intro P
    obtain ⟨u, h_u_in_r, h_dual_deriv_3, h_submodule_eq_2, -⟩ := hu P
    have coordinate_satisfies_H := P.valuation_uniformizer_val hP
    obtain ⟨hDz, hKP⟩ := Frame.frame_derivative_and_K_identity hK0 hE hO h_k_prop X P coordinate_satisfies_H
    let a' : Derivation ℤ F F := ((X.D P.frame_K_of_other_place)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.frame_K_of_other_place)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.frame_K_of_other_place ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := step_bound_transfer hC P a' 0 hab hk h_u_in_r
    rw [hR k F P] at h1
    have kernel_nonzero : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) h_dual_deriv_3
    have h2 := (P.iff_le_valuation kernel_nonzero).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) h_dual_deriv_3, P.valuation_inv_negates hM hDz, h_submodule_eq_2] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ bounded_element_submodule k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ bounded_element_submodule k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.val_mono_valuation_algebraic_properties_3 (by linarith [hKL P]) h1
  have log_height_bound : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), good_element_condition_growth_sequence_moments d a₀ → a₀ X.x = 0 →
      ∀ h ∈ bounded_element_submodule k (X.K - (2 : ℤ) • L), ∀ P : valuation_subring_data_reduced_basis_valuation k F,
        X.residue_map_abbrev P (h * a₀ P.frame_K_of_other_place / X.D P.frame_K_of_other_place) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, h_u_in_r, h_dual_deriv_3, h_submodule_eq_2, hau⟩ := hu P
    have coordinate_satisfies_H := P.valuation_uniformizer_val hP
    obtain ⟨hDz, hKP⟩ := Frame.frame_derivative_and_K_identity hK0 hE hO h_k_prop X P coordinate_satisfies_H
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.frame_K_of_other_place * (X.D P.frame_K_of_other_place)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.frame_K_of_other_place * (X.D P.frame_K_of_other_place)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.frame_K_of_other_place ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := step_bound_transfer hC P b₀ d hbc hbz h_u_in_r
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.upper_tail_sup 0 (a₀ P.frame_K_of_other_place * (X.D P.frame_K_of_other_place)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.frame_vanishing_2 k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.upper_tail_sup 0 (h / (X.D u * X.D P.frame_K_of_other_place)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.valuation_div_subtracts hM h0 (mul_ne_zero h_dual_deriv_3 hDz), hM k F P _ _ h_dual_deriv_3 hDz, h_submodule_eq_2]
        have h3 := (P.iff_le_valuation h0).1 hh'
        linarith
    have heq : h * a₀ P.frame_K_of_other_place / X.D P.frame_K_of_other_place =
        (h / (X.D u * X.D P.frame_K_of_other_place)) * (a₀ P.frame_K_of_other_place * (X.D P.frame_K_of_other_place)⁻¹ * X.D u) * X.D P.frame_K_of_other_place := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.field_valuation_mul hM (P.field_valuation_mul hM hfac hs) ((P.iff_le_valuation hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ bounded_element_submodule k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := h_intro_42 k F X
    obtain ⟨a₀, ⟨h_last_bound, ha0⟩, -⟩ := hlift d 0
    have e1 : frame_deriv_sum X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : frame_deriv_sum X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ h_last_bound ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold frame_deriv_sum
    rw [finsum_congr (fun P => log_height_bound d a₀ h_last_bound ha0 h hh P)]
    exact finsum_zero
  have h_denom_inverse : finrank k (bounded_element_submodule k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : bounded_element_submodule k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have h_matrix_eq := hC.linear_dim_growth k F X ((2 : ℤ) • L)
  have h_discriminant_bound : L.degree_2 = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.derivation_negativity_degree k F X.x hnc).2]
    unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [h_denom_inverse, divisor_data.divisor_smul_coeff, h_discriminant_bound] at h_matrix_eq
  have := hC.h_finite_dim_7 k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ bounded_element_submodule k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.valuation_nat_pow_scales hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.to_fin_conversion X.x) with h | h
    · rw [max_eq_left (by omega : -P.to_fin_conversion X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.to_fin_conversion X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 pred_trace))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → bounded_element_submodule k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have frame_derivative_formula : LinearIndependent k v := LinearIndependent.of_comp (bounded_element_submodule k ((2 : ℤ) • L)).subtype hli
  have h3 := frame_derivative_formula.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at h_matrix_eq
  omega

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
