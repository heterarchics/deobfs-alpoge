module
public import Proofs.jacobian_derivatives_predicate
public import Proofs.det_preservation_ring_map
public import Proofs.matrix_convergence_determinant
public import Proofs.derivation_commute


@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

theorem existence_of_derivations_with_jacobian_property {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (o : Fin (r + 1)) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (group_convolution_form : ∀ a s, e (Z.submodule_2 ω a (Z.D s)) = algebraMap _ _ (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a (ν s)))
    (h_ratio_in_oval : ∀ I, e (Z.ratio_def ω I₀ I) = algebraMap _ _ (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (existence_of_differentiable_determinant_function : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_def ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.ratio_def ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ (R i))).det ≠ 0) :
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (color_branch_selection : Fin d → T → MvPowerSeries T F),
      (∀ j t, formally_rational_at_point x w (color_branch_selection j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, color_branch_selection j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.submodule_2 ω a (V' j)) =
        algebraMap _ _ (∑ t, color_branch_selection j t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t)) ∧
      (∀ j I, V' j (Z.ratio_def ω I₀ I) = 0) ∧
      ∀ j j', color_branch_selection j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.ratio_def ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ (R i))
  have h_extra_48 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => h_z_eq_eval _ _ _ (h_ratio_in_oval _)
  have h_valuation_subring_closure : ∀ i b, formally_rational_at_point x w (M i b) := fun i b =>
    formally_rational_at_point.bounded_pderiv hx hw0 h_w_mem_t hw (ratio_of_indexed_families_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl ν I₀ (R i) h₀) _
  let dominates_level : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let diophantine_approximation_property_matrix_quadratic_form_bounds : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have h_forall_ij : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (dominates_level i j) = algebraMap _ _ (diophantine_approximation_property_matrix_quadratic_form_bounds i j) :=
    fun i j => h_extra_48 i (.inl j)
  have h_det_ne_zero_4 : MvPowerSeries.constantCoeff diophantine_approximation_property_matrix_quadratic_form_bounds.det ≠ 0 := hμ
  have h_det_unit : IsUnit diophantine_approximation_property_matrix_quadratic_form_bounds.det := unit_det_of_nonzero_constant_coeff h_det_ne_zero_4
  have h_det_ne_zero_11 : dominates_level.det ≠ 0 := det_ne_zero_of_det_unit _ h_forall_ij h_det_unit
  have hinv : ∀ i j, e (dominates_level⁻¹ i j) = algebraMap _ _ (diophantine_approximation_property_matrix_quadratic_form_bounds⁻¹ i j) :=
    inv_entry_eq_algebra_map_inv _ h_forall_ij h_det_unit
  have h_rational_at_point : ∀ i j, formally_rational_at_point x w (diophantine_approximation_property_matrix_quadratic_form_bounds⁻¹ i j) :=
    formally_rational_at_point.inverse_matrix_converges hw0 (fun i j => h_valuation_subring_closure i (.inl j)) h_det_ne_zero_4
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(dominates_level⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(diophantine_approximation_property_matrix_quadratic_form_bounds⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, h_extra_48]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have h_weierstrass_eval : ∀ (p : Prop) [Decidable p],
      formally_rational_at_point x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using valuation_on_constants (x := x) (w := w) (if p then 1 else 0)
  have h_rat_at_point : ∀ j b, formally_rational_at_point x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (formally_rational_at_point.growth_bound_finset_sum _ fun l _ => (h_rational_at_point i l).mul (h_valuation_subring_closure l (.inr j))).neg_mem_2
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using h_weierstrass_eval _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let color_branch_selection : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', color_branch_selection, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact formally_rational_at_point.growth_bound_finset_sum _ fun b _ => (h_rat_at_point j b).mul (h_weierstrass_eval _)
  · intro j y Y hy
    exact e_commutes_with_derivation_sum_derivations_and_power_series_independence_2 Z (fun b y Y hy => e_commutes_with_single_derivation_derivations_and_power_series_independence_2 Z h_z_eq_eval (C b) hy) (hvU j) hy
  · intro j a
    exact e_commutes_with_derivation_sum_derivations_and_power_series_independence_3 Z ω (fun b a => e_commutes_with_single_derivation_derivations_and_power_series_independence_3 Z ω group_convolution_form a (C b)) (hvU j) a
  · intro j
    refine existence_of_differentiable_determinant_function (V' j) fun i => ?_
    have h := congrFun (block_matrix_null_vector A h_det_ne_zero_11 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [color_branch_selection, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end valuation_height_bounds_3.derivations_and_power_series_independence
