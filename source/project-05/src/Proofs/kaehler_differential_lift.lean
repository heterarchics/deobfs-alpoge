module
public import Proofs.jacobian_derivatives_predicate
public import Proofs.derivation_power_series_ext

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] in
private theorem aeval_commutes_with_algebraic_extension_map (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) p) =
      ψ ⟨aeval (fun l => w (witt_index_inr_inr_inr_inl l)) p, aeval_convergence witt_index_inr_inr_inr_inl p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (⟨aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (C c), aeval_convergence witt_index_inr_inr_inr_inl (C c)⟩ :
        convergent_power_series_subalgebra x w) = algebraMap F (convergent_power_series_subalgebra x w) (algebraMap k F c) := by
      apply Subtype.ext
      simp [IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    rw [hc, AlgHom.commutes, map_C, aeval_C,
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_X, aeval_X, ← map_mul]
    congr 1
    apply Subtype.ext
    simp

theorem kaehler_differential_lift_compatibility (ω : gluing_data ρ) (o : Fin (r + 1))
    (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (param_bound_2 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, formally_rational_at_point x w (param_bound_2 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, param_bound_2 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_product_convergence (hcU j) fun t =>
        (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩)
    (j : Fin d) (a : Fin ω.g) :
    (Θ j).liftKaehlerDifferential (∑ l, aeval (fun l => ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
        KaehlerDifferential.D (AlgebraicClosure F) (intermediate_field_adjoin_images Φ w witt_index_inr_inr_inr_inl)
          (ψ ⟨w (witt_index_inr_inr_inr_inl l), valuation_on_variables (witt_index_inr_inr_inr_inl l)⟩)) =
      ψ ⟨∑ t, param_bound_2 j t * pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t,
        sum_product_convergence (hcU j) fun t => single_term_satisfies_predicate ω o hx hw0 h_w_mem_t hw witt_index_inr_inr_inr_inl a t⟩ := by
  simp_rw [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, aeval_commutes_with_algebraic_extension_map witt_index_inr_inr_inr_inl Φ ψ,
    hΘ, smul_eq_mul, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, pderiv_eval_matrix_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end valuation_height_bounds_4.derivations_and_power_series_independence
