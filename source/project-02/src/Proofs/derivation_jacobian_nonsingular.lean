module
public import Proofs.derivation_power_series_ext
public import Proofs.pderiv_algebra_map_constant

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem derivation_sum_zero [CharZero F] (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (param_bound_2 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (phi_zero : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (phi_in_coset : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, param_bound_2 j t * MvPowerSeries.pderiv t f))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (hψ : ∀ f, (ψ f : fraction_ring_mv_power_series_alg_closure F d) = algebraMap _ (fraction_ring_mv_power_series_alg_closure F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formally_rational_at_point x w (Q i))
    (h_pow_le_2 : ∀ i j, ∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, valuation_on_variables (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).bounded_pderiv hx hw0 h_w_mem_t hw t⟩ = 0 := by
  have hsum := derivation_power_series_formula hx hw0 h_w_mem_t hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    pderiv_algebra_map_constant_coefficient witt_index_inr_inr_inr_inl param_bound_2 Φ phi_zero phi_in_coset ψ hψ ⟨Q i, hQ i⟩ fun j => h_pow_le_2 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem derivation_on_variable_derivations_and_power_series_independence (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (param_bound_2 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, formally_rational_at_point x w (param_bound_2 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_product_convergence (hcU j) fun t =>
        (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, valuation_on_variables (t : ι)⟩) = ψ ⟨param_bound_2 j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, param_bound_2 j s * MvPowerSeries.pderiv s (w t) = param_bound_2 j t
  have h_poly_property : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [h_w_mem_t t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [h_poly_property, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem jacobian_det_nonsingular (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, formally_rational_at_point x w (Q i))
    (q_pow_mu_nonneg : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).bounded_pderiv hx hw0 h_w_mem_t hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (convergent_power_series_subalgebra x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).bounded_pderiv hx hw0 h_w_mem_t hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (convergent_power_series_subalgebra x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact q_pow_mu_nonneg
  have kernel_nonzero : ψ M.det ≠ 0 := by
    intro h0
    have hinv : formally_rational_at_point x w (M.det : MvPowerSeries T F)⁻¹ := formally_rational_at_point.one_inv_x hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : convergent_power_series_subalgebra x w →+* intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end valuation_height_bounds_3.derivations_and_power_series_independence
