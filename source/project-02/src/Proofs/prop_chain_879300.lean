import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

theorem prop_chain_result : six_hypothesis_implication_chain := by
  intro ad smul_2 bu mem_iterated_kernel_iff re L Ω F _ _ _ _ _ _ t ht hg C
  have convolution_shift_identity_witt_vector_measure := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, choice_alpha_exponential_bound, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) choice_alpha_exponential_bound
  choose S M hM hB _ using smul_2 L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : ring_hom_data L t → ℝ, finite_dg_structure ψ ∧
      step_mean ψ = quadratic_integer_function n * volume_of_submodule (C.ν 2) (C.X.R 2 0) - 13 * volume_of_submodule (C.ν n) (C.X.R n 0) ∧
      ∀ (b : ring_hom_data L t) (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), full_reduction_structure_axioms C.X b.1 M' → S'.degree_parity_condition →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - quadratic_integer_function n) * M'.sum_phi := by
    intro n hn
    obtain ⟨and_of_pred, -, ⟨r, e, snoc_extend, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨inv_fun_decode, eval_composed_with_w_nonzero, -⟩ := dl.basis (C.ν n) r e (snoc_extend ▸ and_of_pred) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, snoc_extend⟩ ⟨choice_alpha_exponential_bound, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, pointwise_sum_lift, membership_predicate_from_set_family⟩ := mem_iterated_kernel_iff L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : ring_hom_data L t → ℝ), finite_dg_structure χ → finite_dg_structure (c • χ) := fun c χ h =>
      convolution_shift_identity_witt_vector_measure.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have property_B_monotone_in_R : ∀ χ χ' : ring_hom_data L t → ℝ, finite_dg_structure χ → finite_dg_structure χ' → finite_dg_structure (χ + χ') := fun χ χ' h h' =>
      convolution_shift_identity_witt_vector_measure.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => neg_log (atom_2 Ω (C.ν n b) e)) +
      (quadratic_integer_function n : ℝ) • fun b => neg_log (atom_2 Ω (C.ν 2 b) e')), property_B_monotone_in_R _ _ pointwise_sum_lift (property_B_monotone_in_R _ _ (sc _ _ inv_fun_decode) (sc _ _ v2)), ?_, ?_⟩
    · rw [convolution_shift_identity_witt_vector_measure.integral_axioms_2.add _ _ pointwise_sum_lift (property_B_monotone_in_R _ _ (sc _ _ inv_fun_decode) (sc _ _ v2)), convolution_shift_identity_witt_vector_measure.integral_axioms_2.add _ _ (sc _ _ inv_fun_decode) (sc _ _ v2),
        convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul _ _ inv_fun_decode, convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul _ _ v2, membership_predicate_from_set_family, ← eval_composed_with_w_nonzero, ← d2, snoc_extend, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, main_theorem_chain_2_main_implication_chains, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : ring_hom_data L t) (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), full_reduction_structure_axioms C.X b.1 M' → S'.degree_parity_condition →
      M'.sum_phi = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [quadratic_integer_function]
  have del : ∀ b : ring_hom_data L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M ∧ S.degree_parity_condition ∧ s = M.sum_phi} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : finite_dg_structure fun b : ring_hom_data L t => delta L C.X b.1 := by
    simpa only [del] using convolution_shift_identity_witt_vector_measure.map₂ (fun x _ => x / 2) ψ ψ (by simp) main_theorem_chain_2_main_implication_chains main_theorem_chain_2_main_implication_chains
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - quadratic_integer_function n) • fun b : ring_hom_data L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul _ _ sd] at m1
  simp only [derivation_interpolation_data.scaled_la_minus_delta, derivation_interpolation_data.la, derivation_interpolation_data.ultrametric_delta_infimum, quadratic_integer_function] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
