import Proofs.adelic_height_approximation
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module lattice_reduction_core
open scoped NNReal Classical

theorem height_main_result_height_implication_chain_2 : height_implication_chain_6 := by
  intro cl al smul_2 bu co truncation_submodule monic_polynomial_eval height_of_nat_inv_le_two L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using smul_2 L Ω F t ht hg C
  set μ : ring_hom_data L t → ℝ≥0 := fun b => height_def (M b) C.X b.1 x
  have bound_monotone_exponent : ∀ b : ring_hom_data L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.upper_tail_sup (j - n * C.X.K x) q →
      b.1 (dual_coefficient_map C.X n x.frame_K_of_other_place x j q) * μ b ^ (n + j) ≤ frame_sup_norm_reduced_basis_valuation C.X n b.1 q := fun b =>
    truncation_submodule L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : ring_hom_data L t, ∃ s ∈ C.X.R 3 0, frame_sup_norm_reduced_basis_valuation C.X 3 b.1 s ≤ 1 ∧
      b.1 (dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s) * μ b ^ 3 = 1 := fun b =>
    monic_polynomial_eval L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨step_mean fun b => neg_log (μ b), μ, fun b => ⟨bound_monotone_exponent b, hunit b⟩, ?_, rfl⟩
  by_cases kernel_nonzero : Nonempty (ring_hom_data L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (kernel_nonzero ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (kernel_nonzero ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := kernel_nonzero
  have embed_extended_into_augmented : x.to_fin_conversion x.frame_K_of_other_place = 1 := x.valuation_uniformizer_val cl.h_val_surjective
  obtain ⟨bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, -⟩ := co Ω F C.X x x.frame_K_of_other_place embed_extended_into_augmented
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 q
      map_add' := fun q q' => by simp only [dual_coefficient_map, add_div]; exact bound_add_diophantine_approximation_bounds_7 0 _ _
      map_smul' := fun c q => by simp only [dual_coefficient_map, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact aeval_scaling_homogeneous_norm_and_integral_dependence 0 c _ }
  have h_measure_bound : ∀ b : ring_hom_data L t, ∀ s, b.1 (dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s) * μ b ^ 3 = 1 →
      dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have h_finite_dg_structure : finite_dg_structure fun b => neg_log (μ b ^ 3) := by
    refine (height_of_nat_inv_le_two L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v frame_derivative_formula => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (h_measure_bound b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (h_measure_bound b s he).2
    · have independent_on_Z : x.upper_tail_sup (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.valuation_ring_membership Ω F (3 • C.X.K + 0) v).1 frame_derivative_formula x
        simpa using this
      have h := bound_monotone_exponent b 3 (by norm_num) 0 v frame_derivative_formula independent_on_Z
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (h_measure_bound b s he).1, ?_⟩
      show frame_sup_norm_reduced_basis_valuation C.X 3 b.1 s ≤ b.1 (dual_coefficient_map C.X 3 x.frame_K_of_other_place x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) h_finite_dg_structure h_finite_dg_structure
  convert h using 2 with b
  rw [log_pow_nonneg]
  push_cast
  ring

end bounded_height_framework.reduced_basis_valuation.Height
