module
public import Proofs.derivation_jacobian_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}
  (ω : gluing_data ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
include hx hw0 h_w_mem_t hw

omit [Fintype ι] hx hw0 h_w_mem_t hw in
private theorem mv_poly_eval_satisfies_predicate (p : MvPolynomial (Fin (r + 1)) k) :
    formally_rational_at_point x w (aeval (fun l => w (witt_index_inr_inr_inr_inl l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact valuation_on_constants _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (valuation_on_variables (witt_index_inr_inr_inr_inl l))

theorem single_term_satisfies_predicate (a : Fin ω.g) (t : T) :
    formally_rational_at_point x w (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t) := by
  rw [← mem_convergent_power_series_subalgebra]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact mv_poly_eval_satisfies_predicate (x := x) (w := w) witt_index_inr_inr_inr_inl _
  · exact formally_rational_at_point.bounded_pderiv hx hw0 h_w_mem_t hw (valuation_on_variables (witt_index_inr_inr_inr_inl l)) t

theorem indexed_family_satisfies_predicate {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    formally_rational_at_point x w (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I) := by
  let M : Matrix (Fin n) (Fin n) (convergent_power_series_subalgebra x w) := Matrix.of fun i j =>
    ⟨pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (I i) (ν j), single_term_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl (I i) (ν j)⟩
  have h : jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I = (convergent_power_series_subalgebra x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← mem_convergent_power_series_subalgebra]
  exact SetLike.coe_mem _

theorem ratio_of_indexed_families_satisfies_predicate {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I₀) ≠ 0) :
    formally_rational_at_point x w (jacobian_ratio ω o w witt_index_inr_inr_inr_inl ν I₀ I) :=
  (indexed_family_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl ν I).mul
    ((indexed_family_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl ν I₀).mem_inv_x hw0 h₀)

end valuation_height_bounds_4.derivations_and_power_series_independence
