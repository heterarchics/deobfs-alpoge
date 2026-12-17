import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.twisted_lie_algebra_projection
import Proofs.lattice_map_fixed_points

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix

section Gen
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem orthogonal_complement_char_valuation_integrality_spectral {W : nat_le_mul_class D.n} {w : vec_2 D.n ℚ} : w ∈ D.exists_commute W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [data_bundle_almost_complex_lattice_automorphic.exists_commute, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem eigenweight_membership {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ} {w : vec_2 D.n ℚ} :
    w ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t ↔ w ∈ D.exists_commute U ∧ ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ w = 0 := by
  simp only [almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem real_dual_separates {v : vec_2 D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem additive_function (a b : vec_2 D.n ℚ) : int_to_rat_coe (a + b) = int_to_rat_coe a + int_to_rat_coe b := by funext i; simp [int_to_rat_coe]

theorem join_closure_under_adjoint {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ}
    (hsub : ∀ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ∀ b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ad D.L ℚ a *ᵥ b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U)
    (hc : ∀ s ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ∀ w ∈ D.exists_commute U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ∀ w' ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ∀ b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t,
      ad D.L ℚ a *ᵥ b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (eigenweight_membership.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, hc s' hs' w (eigenweight_membership.1 hw).1, neg_zero]
  rw [ad_additive_adjoint_structure_constants, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem pm_eigenvalue {y : vec_2 D.n ℝ} (hy : y ∈ special_mu_set D.L) : D.embed_right_real y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.embed_right_real y ^ 3 = -D.embed_right_real y := ad_left_cubed_is_neg_self hy
  simp only [data_bundle_almost_complex_lattice_automorphic.pm]
  calc D.embed_right_real y * ((2 : ℂ)⁻¹ • (Complex.I • D.embed_right_real y - D.embed_right_real y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.embed_right_real y * D.embed_right_real y) - D.embed_right_real y * D.embed_right_real y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.embed_right_real y ^ 2 + D.embed_right_real y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.embed_right_real y - D.embed_right_real y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem main_technical_result_valuation_integrality_spectral (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (bounded_search_existence : refinement_existence) (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (B : ℕ)
    (h : almost_complex_lattice_automorphic.lie_adjugation_intertwining.height_growth_structure D y U t B) :
    (D.good_sequence_properties (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) y ∧ cast_vec_int_to_rat t ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t ∧
      (∀ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0) ∧
      (∀ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, (∀ a' ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.shift_deriv (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) = almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ∧
    ∀ x, D.good_sequence_properties (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) x → x ∈ D.shifted_set (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) y := by
  have hT : D.stewart_theorem_identity U y := h.energy_minus_max_def.1.1
  have hN : D.compatible_tau_lie U y := hT.1
  have h_family_bound : D.compatible_tau_lie (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) y := (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.preserved_by_extension_simple_lie_algebra_realization_3 hT).1
  have center_eq_comap : D.exists_commute (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) = D.exists_commute U := (bounded_search_existence D U y hT).2.1
  have ht : cast_vec_int_to_rat t ∈ D.exists_commute U := h.linear_form_in_ideal.1.1
  have hc : ∀ s ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ∀ w ∈ D.exists_commute U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    orthogonal_complement_char_valuation_integrality_spectral.1 (center_eq_comap ▸ hw) s hs
  have hab : ∀ w ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ∀ w' ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.linear_form_in_ideal.2.2 w hw w' (eigenweight_membership.1 hw').2
  have hy0 : ∀ w ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℝ y *ᵥ int_to_rat_coe w = 0 := fun w hw =>
    h.linear_form_in_ideal.1.2 w (eigenweight_membership.1 hw).1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (eigenweight_membership.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ∀ b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ad D.L ℚ a *ᵥ b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U := h_family_bound.2.1
  have commutator_in_r := join_closure_under_adjoint hsub hc hab
  have hSub : D.Sub (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (commutator_in_r a ha b hb)
  have h_lie_intertwining : cast_vec_int_to_rat t ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t := eigenweight_membership.2 ⟨ht, ad_self_zero _⟩
  have hyV : y ∈ real_span_lie (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) := by
    obtain ⟨a, ha, hz⟩ := (le_H_plus_one_times_pi D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := real_dual_separates fun φ => by
      rw [ad_map_linear_eq]; exact (orthogonal_complement_char_valuation_integrality_spectral.1 ht) _ (toR_mem_span_toR.1 ha φ)
    have specialization_transfer_preservation_polynomial_evaluation_and_n : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := h.linear_form_in_ideal.1.2 _ ht (ad_self_zero _)
    have hz' : y - a ∈ real_span_lie (almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) := toR_mem_span_toR.2 fun φ => eigenweight_membership.2 ⟨toR_mem_span_toR.1 hz φ, by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mulVec, specialization_transfer_preservation_polynomial_evaluation_and_n, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (real_span_mono.2 (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.U_subset_extended_module.trans le_sup_left) ha) (real_span_mono.2 le_sup_right hz')
  have norm_nonneg_z : ∀ s ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, (∀ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine almost_complex_lattice_automorphic.bounded_lattice_approximation.lie_module_property h_family_bound hs fun a ha => ?_
    have hd : D.shift_deriv (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) = almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U := ((field_descent_valuation_3 D (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) y).2 (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.preserved_by_extension_simple_lie_algebra_realization_3 hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ transpose_relation D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := ad_skew_orthogonality (L := D.L) x s x'
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right h_lie_intertwining, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie, hc s hs _ ht, neg_zero, (eigenweight_membership.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := norm_nonneg_z s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [ad_additive_adjoint_structure_constants, Matrix.add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w, hc a' ha' w (eigenweight_membership.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.linear_form_in_ideal.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact commutator_in_r a ha b hb
    · have hd : D.shift_deriv (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) = almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U := ((field_descent_valuation_3 D (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) y).2 (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.preserved_by_extension_simple_lie_algebra_realization_3 hT)).2.1
      calc almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U = D.shift_deriv (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have strong_approximation : D.compatible_tau_lie (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) y := ⟨hN.1, hSub, fun v boolean_component_weight => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
      rw [additive_function, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact real_span_mono.2 le_sup_left (h_family_bound.2.2 s hs)⟩
    have h_counting_bound := (le_H_plus_one_times_pi D _ y strong_approximation).2.2.2.2.2.1
    have h_card_bound_20 := (le_H_plus_one_times_pi D _ y h_family_bound).2.2.2.2.2.1
    have hxV : x ∈ D.shifted_set (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.embed_right_real y *ᵥ rational_to_complex_matrix_embedding D.n a = unit_conjugate (ad D.L ℝ y *ᵥ int_to_rat_coe a) := fun a => by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, embedding_equals_composition_map, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding]
    have group_action_jet_smoothness : D.slice (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) y ≤ D.slice (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) y := by
      intro z hz
      obtain ⟨hzV, v, boolean_component_weight⟩ := Submodule.mem_inf.1 hz
      have hle : cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) ≤ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) ⊔ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) :=
        almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.span_le_iff.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.set_Q_membership hs)) (Submodule.mem_sup_right (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.set_Q_membership hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.embed_right_real y *ᵥ w = 0 := by
        have := almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.map_le_map_mulVecLin (V := ⊥) (A := D.embed_right_real y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [unit_conjugate]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.embed_right_real y *ᵥ u ∈ cons_bit (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) :=
        almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.map_le_map_mulVecLin (A := D.embed_right_real y) (fun a ha => by rw [hac]; exact almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.maps_into (h_family_bound.2.2 a ha)) u hu
      have coordinate_satisfies_H : D.embed_right_real y *ᵥ z = -Complex.I • z := by
        rw [← boolean_component_weight, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, pm_eigenvalue (almost_complex_lattice_automorphic.bounded_lattice_approximation.mem_limit_set_implies_in_domain hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at coordinate_satisfies_H
      have hw1 : w = Complex.I • (D.embed_right_real y *ᵥ u + Complex.I • u) := by
        rw [coordinate_satisfies_H, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, boolean_component_weight⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (h_card_bound_20 x hx.1).2 (group_action_jet_smoothness ((h_counting_bound x hx.1).1 hxV))
theorem simultaneous_kernel {n : ℕ} (A T : sq_matrix n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let auxiliary_data_weight_decomposition_proximity := T.mulVecLin
  let R := LinearMap.range auxiliary_data_weight_decomposition_proximity
  have hTR : ∀ x ∈ R, auxiliary_data_weight_decomposition_proximity x ∈ R := fun x _ => LinearMap.mem_range_self auxiliary_data_weight_decomposition_proximity x
  have h_coeff_bounded_2 : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [auxiliary_data_weight_decomposition_proximity, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have h_intro_var_66 : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let lie_algebra_padic_definitions : R →ₗ[ℚ] R := auxiliary_data_weight_decomposition_proximity.restrict hTR
  let height_bounds_and_theta_series_approximation : R →ₗ[ℚ] R := A.mulVecLin.restrict h_coeff_bounded_2
  have inj : Function.Injective lie_algebra_padic_definitions := by
    intro x y hxy
    have : T *ᵥ ((x : vec_2 n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (h_intro_var_66 _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo lie_algebra_padic_definitions inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ height_bounds_and_theta_series_approximation
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : vec_2 n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : vec_2 n ℚ) + (m : ℚ) • (T *ᵥ (r : vec_2 n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (h_coeff_bounded_2 _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have eval_nonzero_3 : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := h_intro_var_66 _ hxR eval_nonzero_3
  have h_twenty_over_r_lt_a : A *ᵥ (r : vec_2 n ℚ) + (m : ℚ) • (T *ᵥ (r : vec_2 n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra kernel_nonzero
    have cramer_rule_det : C r = (-(m : ℚ)) • r := by
      have h1 : height_bounds_and_theta_series_approximation r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : vec_2 n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : vec_2 n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, h_twenty_over_r_lt_a]
      show e.symm (height_bounds_and_theta_series_approximation r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have homogeneous_form_eval_diophantine_approximation_main_2 : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 cramer_rule_det, kernel_nonzero⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 homogeneous_form_eval_diophantine_approximation_main_2)))
  have h_poly_ne_zero : (r : vec_2 n ℚ) = 0 := by rw [hr0]; rfl
  rw [h_poly_ne_zero, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [h_poly_ne_zero, sub_zero] at hx0; exact hx0

theorem nilpotency_descent_valuation_integrality_spectral {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (t : vec_2 D.n ℚ) (specialization_transfer_preservation_polynomial_evaluation_and_n : ad D.L ℝ y *ᵥ int_to_rat_coe t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v boolean_component_weight
  have cq_ne_zero : ∀ u : vec_2 D.n ℚ, int_to_rat_coe (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (int_to_rat_coe t) *ᵥ int_to_rat_coe u := fun u => by rw [almost_complex_lattice_automorphic.bounded_lattice_approximation.ad_real_commutes_with_coe, almost_complex_lattice_automorphic.bounded_lattice_approximation.rat_coe_mulVec_commute]
  have hw : ad D.L ℝ (int_to_rat_coe t) *ᵥ int_to_rat_coe (ad D.L ℚ t *ᵥ v) = 0 := by rw [← cq_ne_zero, boolean_component_weight]; funext i; simp [int_to_rat_coe]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (int_to_rat_coe t)) := by
    have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (int_to_rat_coe t); rw [specialization_transfer_preservation_polynomial_evaluation_and_n, ad_zero_simultaneous_diagonalization_lie] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (left_mult_conjugation D.L y) (ad D.L ℝ (int_to_rat_coe t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : int_to_rat_coe (ad D.L ℚ t *ᵥ v) ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ (ad D.L ℝ (int_to_rat_coe t) *ᵥ int_to_rat_coe v) = 0 := by
    rw [Matrix.mulVec_mulVec (int_to_rat_coe v) (left_mult_conjugation D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := ad_skew_orthogonality (L := D.L) (int_to_rat_coe t) (int_to_rat_coe (ad D.L ℚ t *ᵥ v)) (left_mult_conjugation D.L y *ᵥ int_to_rat_coe v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : int_to_rat_coe (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [almost_complex_lattice_automorphic.bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, show left_mult_conjugation D.L y *ᵥ int_to_rat_coe (ad D.L ℚ t *ᵥ v) = left_mult_conjugation D.L y *ᵥ (ad D.L ℝ (int_to_rat_coe t) *ᵥ int_to_rat_coe v) by rw [cq_ne_zero],
      key, neg_zero]
  by_contra kernel_nonzero
  have hne' : int_to_rat_coe (ad D.L ℚ t *ᵥ v) ≠ 0 := fun k_nonneg => kernel_nonzero (funext fun i => by
    have := congrFun k_nonneg i; simpa [int_to_rat_coe] using this)
  have := (almost_complex_lattice_automorphic.bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem orthogonal_complement_in_span_valuation_integrality_spectral (bounded_search_existence : refinement_existence) (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (B : ℕ) (h : almost_complex_lattice_automorphic.lie_adjugation_intertwining.height_growth_structure D y U t B)
    (h_m_le_n_2 : almost_complex_lattice_automorphic.E.transfer_relation_at_N D (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U)) :
    ∃ a ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t := by
  have hT : D.stewart_theorem_identity U y := h.energy_minus_max_def.1.1
  have hN : D.compatible_tau_lie U y := hT.1
  have center_eq_comap : D.exists_commute (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) = D.exists_commute U := (bounded_search_existence D U y hT).2.1
  have ht : cast_vec_int_to_rat t ∈ D.exists_commute U := h.linear_form_in_ideal.1.1
  have ht' : cast_vec_int_to_rat t ∈ D.exists_commute (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) := center_eq_comap.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := h_m_le_n_2
  have hat : ad D.L ℚ a₀ *ᵥ cast_vec_int_to_rat t = 0 := orthogonal_complement_char_valuation_integrality_spectral.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (cast_vec_int_to_rat t) = ad D.L ℚ (cast_vec_int_to_rat t) * ad D.L ℚ a₀ := by
    have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) a₀ (cast_vec_int_to_rat t); rw [hat, ad_zero_simultaneous_diagonalization_lie] at this; exact sub_eq_zero.1 this.symm
  have specialization_transfer_preservation_polynomial_evaluation_and_n : ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := h.linear_form_in_ideal.1.2 _ ht (ad_self_zero _)
  obtain ⟨m, hm⟩ := simultaneous_kernel _ _ hcomm (nilpotency_descent_valuation_integrality_spectral hN.1 (cast_vec_int_to_rat t) specialization_transfer_preservation_polynomial_evaluation_and_n)
  refine ⟨a₀ + (m : ℚ) • cast_vec_int_to_rat t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (eigenweight_membership.2 ⟨ht, ad_self_zero _⟩))), fun b hb => ?_⟩
  rw [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds] at hb
  obtain ⟨hA, h_t_upper⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have height_one_spectrum_of_maximal : ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ s = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, orthogonal_complement_char_valuation_integrality_spectral.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, eigenweight_membership.2 ⟨center_eq_comap ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, height_one_spectrum_of_maximal, zero_add] at h_t_upper; exact h_t_upper
theorem dim_bound_for_orthogonal_join {P Q : nat_le_mul_class D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ transpose_relation D.L ℚ *ᵥ q = 0)
    (d1 : D.valuation_divisibility_property_bounded_integer_matrix_constructions P N₁) (d2 : D.valuation_divisibility_property_bounded_integer_matrix_constructions Q N₂) : D.valuation_divisibility_property_bounded_integer_matrix_constructions (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : cast_vec_int_to_rat ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • cast_vec_int_to_rat b₁ + (N₁ : ℚ) • cast_vec_int_to_rat b₂ := by
    funext i; simp [cast_vec_int_to_rat]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : vec_2 D.n ℚ, u ⬝ᵥ transpose_relation D.L ℚ *ᵥ v = v ⬝ᵥ transpose_relation D.L ℚ *ᵥ u := fun u v => dot_product_symmetry (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have g_inverse_lipschitz : cast_vec_int_to_rat b₂ ⬝ᵥ transpose_relation D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have eventually_property_c_at_top : cast_vec_int_to_rat b₁ ⬝ᵥ transpose_relation D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * g_inverse_lipschitz + (N₁ : ℚ) * e2 - (N₂ : ℚ) * eventually_property_c_at_top

theorem existence_bounded_dimension_join (field_descent_valuation_3 : F.field_descent_valuation) (bounded_search_existence : refinement_existence) (c : ℕ)
    (hc : ∀ (U : nat_le_mul_class D.n) (X : ℕ), almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_rational_submodule U X → (∀ y, D.compatible_tau_lie U y → ∃ N ≤ (X + 2) ^ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) ∧
      ∀ V, almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_rational_submodule V X → almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_rational_submodule (U ⊓ V) ((X + 2) ^ c) ∧ almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_rational_submodule (almost_complex_lattice_automorphic.transfer_structure_congruence.commutator_set D U V) ((X + 2) ^ c))
    (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (B : ℕ) (h : almost_complex_lattice_automorphic.lie_adjugation_intertwining.height_growth_structure D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.valuation_divisibility_property_bounded_integer_matrix_constructions (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U ⊔ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) N := by
  have hT : D.stewart_theorem_identity U y := h.energy_minus_max_def.1.1
  have hN : D.compatible_tau_lie U y := hT.1
  have center_eq_comap : D.exists_commute (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) = D.exists_commute U := (bounded_search_existence D U y hT).2.1
  have ht : cast_vec_int_to_rat t ∈ D.exists_commute U := h.linear_form_in_ideal.1.1
  have hcs : ∀ s ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ∀ w ∈ D.exists_commute U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    orthogonal_complement_char_valuation_integrality_spectral.1 (center_eq_comap ▸ hw) s hs
  have hab : ∀ w ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ∀ w' ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.linear_form_in_ideal.2.2 w hw w' (eigenweight_membership.1 hw').2
  have hy0 : ∀ w ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, ad D.L ℝ y *ᵥ int_to_rat_coe w = 0 := fun w hw =>
    h.linear_form_in_ideal.1.2 w (eigenweight_membership.1 hw).1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (eigenweight_membership.1 hw).2, neg_zero])
  set Z := almost_complex_lattice_automorphic.transfer_structure_congruence.commutator_set D (Submodule.span ℚ {cast_vec_int_to_rat t}) ⊥ with one_point_weighted_sum_probabilistic_independence_bounds
  have h_orthogonal_implies : ∀ b, b ∈ Z ↔ ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 := by
    intro b
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, almost_complex_lattice_automorphic.transfer_structure_congruence.commutator_set, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec, hb, smul_zero]
  have matrix_prod_eq_comm : almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t = almost_complex_lattice_automorphic.transfer_structure_congruence.commutator_set D Z ⊥ := by
    ext b
    simp only [almost_complex_lattice_automorphic.transfer_structure_congruence.commutator_set, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, h.linear_form_in_ideal.2.2 b hb x ((h_orthogonal_implies x).1 hx), neg_zero]
    · intro hb
      refine eigenweight_membership.2 ⟨orthogonal_complement_char_valuation_integrality_spectral.2 fun u hu => hb u ((h_orthogonal_implies u).2 ?_), hb _ ((h_orthogonal_implies _).2 (ad_self_zero _))⟩
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, orthogonal_complement_char_valuation_integrality_spectral.1 ht u hu, neg_zero]
  obtain ⟨N₁, h_n1_exists, moller_column_decomposition⟩ := h.energy_minus_max_def.2
  have valuation_det_bound : almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_rational_submodule (Submodule.span ℚ {cast_vec_int_to_rat t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.linear_form_in_ideal.2.1⟩))
  have h_choice_admissible : ∀ X, almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_rational_submodule (⊥ : nat_le_mul_class D.n) X := fun X => bot_le
  have sZ := ((hc _ B valuation_det_bound).2 ⊥ (h_choice_admissible B)).2
  have subspace_family_trivial := ((hc Z _ sZ).2 ⊥ (h_choice_admissible _)).2
  rw [← matrix_prod_eq_comm] at subspace_family_trivial
  have h_valuation_filtration : D.compatible_tau_lie (almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, modular_difference_expression_derivative⟩ := (hc _ _ subspace_family_trivial).1 y h_valuation_filtration
  have hPQ : ∀ p ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U, ∀ q ∈ almost_complex_lattice_automorphic.lie_adjugation_intertwining.complex_analytic_bound D U t, p ⬝ᵥ transpose_relation D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.shift_deriv (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) = almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U := ((field_descent_valuation_3 D (almost_complex_lattice_automorphic.lie_adjugation_intertwining.closure_transfer_across_spans D U) y).2 (almost_complex_lattice_automorphic.lie_adjugation_intertwining.R.preserved_by_extension_simple_lie_algebra_realization_3 hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ transpose_relation D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [ad_skew_orthogonality, hcs x (hd ▸ hx) q (eigenweight_membership.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, dim_bound_for_orthogonal_join hPQ moller_column_decomposition modular_difference_expression_derivative⟩
  have hq3 : 3 ≤ B + 2 := by have := moller_column_decomposition.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have cancellation_mod_three := aux _ _ s2
  have existence_bound_nat_param : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left cancellation_mod_three c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans existence_bound_nat_param)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem adjoin_closure_implication (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (bounded_search_existence : refinement_existence) (submatrix_2 : almost_complex_lattice_automorphic.transfer_structure_congruence.Ab_condition_def) : adjoin_closure_property := by
  intro D
  obtain ⟨c, hc⟩ := submatrix_2 D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h h_m_le_n_2 => ?_⟩
  have r := main_technical_result_valuation_integrality_spectral le_H_plus_one_times_pi field_descent_valuation_3 bounded_search_existence y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, orthogonal_complement_in_span_valuation_integrality_spectral bounded_search_existence y U t B h h_m_le_n_2⟩, existence_bounded_dimension_join field_descent_valuation_3 bounded_search_existence c hc y U t B h, r.2.1, r.2.2⟩

theorem main_result_with_two_hypotheses_valuation_integrality_spectral (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (submatrix_2 : almost_complex_lattice_automorphic.transfer_structure_congruence.Ab_condition_def) : adjoin_closure_property := adjoin_closure_implication le_H_plus_one_times_pi field_descent_valuation_3 (hypotheses_chain_d_implies_full_conclusion field_descent_valuation_3) submatrix_2

end almost_complex_lattice_automorphic.valuation_integrality_spectral
