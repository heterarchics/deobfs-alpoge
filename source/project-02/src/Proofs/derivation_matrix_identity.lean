module
public import Proofs.jacobian_derivatives_predicate
public import Proofs.det_preservation_ring_map
public import Proofs.matrix_convergence_determinant
public import Proofs.derivation_commute

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

theorem derivation_matrix_identity_derivations_and_power_series_independence {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (color_branch_selection : Fin d → T → MvPowerSeries T F)
    (h_s_c_ne_zero : ∀ j t, formally_rational_at_point x w (color_branch_selection j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, color_branch_selection j t * MvPowerSeries.pderiv t Y))
    (h_forall_j_a : ∀ j a,
      e (Z.submodule_2 ω a (V' j)) = algebraMap _ _ (∑ t, color_branch_selection j t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t))
    (h_vanishes_3 : ∀ j I, V' j (Z.ratio_def ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, color_branch_selection j t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (param_bound_2 : Fin d → T → MvPowerSeries T F),
      (∀ j t, formally_rational_at_point x w (param_bound_2 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.ratio_def ω I₀ I) = 0) ∧ ∀ i j, Z.submodule_2 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.submodule_2 ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, color_branch_selection j t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => h_forall_j_a j (P i)
  have h_valuation_subring_closure : ∀ i j, formally_rational_at_point x w (M i j) := fun i j =>
    formally_rational_at_point.growth_bound_finset_sum _ fun t _ => (h_s_c_ne_zero j t).mul (single_term_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl (P i) t)
  have h_mul_vec_zero : IsUnit M.det := unit_det_of_nonzero_constant_coeff hP
  have h_nu_in_lattice : IsUnit N.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_det_unit _ hNM h_mul_vec_zero)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    inv_entry_eq_algebra_map_inv (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM h_mul_vec_zero l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * color_branch_selection l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact formally_rational_at_point.growth_bound_finset_sum _ fun l _ => (formally_rational_at_point.inverse_matrix_converges hw0 h_valuation_subring_closure hP l j).mul (h_s_c_ne_zero l t)
  · intro j y Y hy
    exact e_commutes_with_derivation_sum_derivations_and_power_series_independence_2 Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [h_vanishes_3]
  · intro i j
    rw [number_field_data_structure_derivations_and_power_series_independence.linear_in_derivations]
    calc ∑ l, N⁻¹ l j * Z.submodule_2 ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ h_nu_in_lattice, Matrix.one_apply]

end valuation_height_bounds_3.derivations_and_power_series_independence
