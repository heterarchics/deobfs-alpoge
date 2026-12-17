module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private theorem summable_has_sum_monomial_expansion (hM : 0 < M) (exp_nilpotent_intertiner : monomial_summability g M)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) :
    Summable (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖theta_series_at_point m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z‖) ∧
      HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          theta_series_at_point m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z)
        (eval (sum_elim_theta_map M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := exp_nilpotent_intertiner hM m τ z hτ
  set f : (indexed_sigma_type m → Fin g → ℤ) → ℂ := fun n =>
    complex_exponential_phase n * archimedean_factor (outer_product_matrix_gaussian_theta_transformations n) (right_component_sum_gaussian_theta_transformations n) τ z with hf
  let F : (indexed_sigma_type m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (outer_product_matrix_gaussian_theta_transformations n, right_component_sum_gaussian_theta_transformations n)
  have key : ∀ galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {galois_representation_structure_sigma_decomposition_and_lattice}, f b =
        theta_series_at_point m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z := by
    intro galois_representation_structure_sigma_decomposition_and_lattice
    let e : F ⁻¹' {galois_representation_structure_sigma_decomposition_and_lattice} ≃
        {n : indexed_sigma_type m → Fin g → ℤ //
          outer_product_matrix_gaussian_theta_transformations n = galois_representation_structure_sigma_decomposition_and_lattice.1 ∧ right_component_sum_gaussian_theta_transformations n = galois_representation_structure_sigma_decomposition_and_lattice.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [theta_series_at_point, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {galois_representation_structure_sigma_decomposition_and_lattice}, f b
        = ∑' b : F ⁻¹' {galois_representation_structure_sigma_decomposition_and_lattice}, complex_exponential_phase (e b).1 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = galois_representation_structure_sigma_decomposition_and_lattice := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show outer_product_matrix_gaussian_theta_transformations b.1 = galois_representation_structure_sigma_decomposition_and_lattice.1 from congrArg Prod.fst hb,
            show right_component_sum_gaussian_theta_transformations b.1 = galois_representation_structure_sigma_decomposition_and_lattice.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => complex_exponential_phase n.1 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun galois_representation_structure_sigma_decomposition_and_lattice => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem eval_expand_support_gaussian_theta_transformations {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem main_convergence_prop_gaussian_theta_transformations_2 : main_convergence_prop_gaussian_theta_transformations_3 := by
  intro g M h_exp_nilpotent_2 exp_nilpotent_intertiner hM P τ z hτ
  have hmono := fun m => summable_has_sum_monomial_expansion hM exp_nilpotent_intertiner m τ z hτ
  have log_height_bound_2 : ∀ galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      mv_poly_theta_eval P galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (theta_series_at_point m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z) := by
    intro galois_representation_structure_sigma_decomposition_and_lattice
    simp only [mv_poly_theta_eval, Finset.sum_mul, mul_assoc]
  simp only [log_height_bound_2]
  rw [eval_expand_support_gaussian_theta_transformations]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun galois_representation_structure_sigma_decomposition_and_lattice => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end bounded_height_framework_2.gaussian_theta_transformations
