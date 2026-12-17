module
public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private theorem exists_delta_extending_t {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (h_frame_nonvanishing_2 : frobenius_splitting_identities) {f : σ → B} {W : B}
    (F : kaehler_derivation_splitting ℤ f W) (π : B →+* R) {δ : B → R} (hδ : p_derivative_structure p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, p_derivative_structure p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, valuation_bound_estimate_discriminant_solution_decomposition, hbf, hpf, -⟩ := h_frame_nonvanishing_2 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.frobenius_defect p π δ b + ∑ i, t i * F.frobenius_part_power p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (p_derivative_structure.finsum_x Finset.univ t (fun _ => 0) _ fun i _ => valuation_bound_estimate_discriminant_solution_decomposition i)).fourier_series_smul
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem algebra_derivations_uniqueness_holds : algebra_derivations_implication_descent_data_frobenius_lifting_2 := by
  intro h_frame_nonvanishing_2 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.polynomial_dual_number_geometry.injective p
  obtain ⟨δ₀, chosen_elem, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, delta_extending⟩ := exists_delta_extending_t h_frame_nonvanishing_2 (M.comm_ring_polynomial_derivative_structure f) M.polynomial_dual_number_geometry.base hδ₀
    (by rwa [M.base_eq_coord]) fun i => algebraMap k R (t i)
  obtain ⟨h_param_14, h_aux⟩ := hFE p _ _ _ _ _ _ _ _ M.polynomial_dual_number_geometry 1 δ hδ
  have homogeneous_form_eval_diophantine_approximation_main_2 := hE p 𝒮.dim 𝒮.order 𝒮.aux_threshold 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.polynomial_dual_number_geometry M.polynomial_dual_number_geometry
    (.Le_refl _) M.dual_number_component_extraction M.dual_number_component_extraction 1 1 _ _ (M.comm_ring_polynomial_derivative_structure f) δ₀ (chosen_elem f) (ϖ f) δ h_param_14 l.1 l.2
    M.unit_valued_at_one ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, RingHom.id_comp]) h_aux.Le_refl
  have hq := hQ δ h_param_14 hδ h_aux
  simp only [delta_extending] at hq homogeneous_form_eval_diophantine_approximation_main_2
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.base_eq_coord] at homogeneous_form_eval_diophantine_approximation_main_2
  rw [hq, eval_mul, eval_C, mul_assoc, ← homogeneous_form_eval_diophantine_approximation_main_2]
  rfl

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
