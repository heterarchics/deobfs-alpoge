import Proofs.valuation_transcendence_2
import Proofs.transcendence_basis_transfer_2
import Proofs.option_var_polynomial_eval

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.option_polynomial_evaluation
open MvPolynomial IntermediateField Set
open Filter hiding map

theorem sum_product_algebra_identity (d0 : transcendence_main_conjectures.norm_coefficient_and_degree_property) (transcendence_basis_degree_bound : transcendence_main_conjectures.degree_additivity_and_le_symmetry) : transcendence_main_conjectures.eventual_degree_stabilization := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb R hR
  have s : ∀ c : K, bound_scaling c R = ev (RingHom.id K) c R := fun c => aeval_as_sum c R
  obtain ⟨g, B, E, nz⟩ := continuous_val_x ((s _).symm.trans_ne (hR 0))
  obtain ⟨δ, d_a_param⟩ := (d0 k K fg ι ac ne (Option τ) y tb B).2.1 fun z => nz K (RingHom.id K) 0 (by rw [z, map_zero])
  have degree_bound_s : ∀ c, g.eval (algebraMap k K c) ≠ 0 := fun c z => hR c (by rw [s, E, z, map_zero, zero_mul])
  refine ⟨δ, B, d_a_param, fun c => ⟨_, inv_ne_zero (degree_bound_s c), fun O o => ?_⟩, ?_⟩
  · have b : ∀ β, O.valuation (B.coeff β) ≤ val_polynomial_sup O B := fun β => by
      by_cases u : β ∈ B.support
      · exact Finset.le_sup (f := fun α => O.valuation (B.coeff α)) u
      · rw [notMem_support_iff.1 u, map_zero]
        exact zero_le
    have : val_polynomial_sup O (bound_scaling (algebraMap k K c) R) ≤ O.valuation (g.eval (algebraMap k K c)) * val_polynomial_sup O B := Finset.sup_le fun α _ => by
      rw [s, E, coeff_C_mul, map_mul]
      exact mul_le_mul' le_rfl (val _ b (O.valuation_le_one ⟨_, o.1 c⟩) α)
    rw [pow_zero, mul_one, map_inv₀]
    exact (mul_le_mul' le_rfl this).trans_eq (inv_mul_cancel_left₀ ((map_ne_zero _).2 (degree_bound_s c)) _)
  obtain ⟨c₀, c0, P, analytic_shift, nonvanishing_product_lambda_action_and_filtration⟩ := d_a_param
  have := tb.isAlgebraic_field
  have := (fg.top (adjoin k (range y))).fin
  have : Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K) := minpoly.AlgHom.fintype _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →ₐ[k] AlgebraicClosure K, φ = aeval (algebraMap K (AlgebraicClosure K) ∘ y) := ⟨_, rfl⟩
  have inj : Function.Injective φ.toRingHom := hφ ▸
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have key : ∀ t, ∏ σ : K →ₐ[adjoin k (range y)] AlgebraicClosure K, ev σ.toRingHom t B = C c₀ * ev φ.toRingHom t P := fun t => by
    have := congrArg (ev (RingHom.id _) t) nonvanishing_product_lambda_action_and_filtration
    rw [norm_map_2, finprod_eq_prod_of_fintype, map_prod, map_mul, ev_C, eval_mv_poly_map, ← hφ] at this
    simpa only [eval_comp_ring_hom, RingHom.id_comp, RingHom.id_apply] using this
  have h2 : ∀ t, ev φ.toRingHom t P ≠ 0 := fun t =>
    right_ne_zero_of_mul ((key t).symm.trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => nz _ _ _))
  filter_upwards [exists_factor_nonzero_map (k := k) inj analytic_shift.1 h2, sup_value (P := P) fun z => h2 0 (by rw [z, map_zero])] with c p1 p2
  have derivation_lift_to_poly : exists_nonzero_poly_vanishing_at_point k y δ (ev (RingHom.id K) (algebraMap k K c) B) := ⟨c₀, c0, _, ⟨p1, p2.trans analytic_shift.2⟩, by
    have q : φ.toRingHom (algebraMap k _ c) = algebraMap k _ c := φ.commutes c
    rw [norm_map_2, finprod_eq_prod_of_fintype, eval_mv_poly_map, ← hφ, ev_map_commute, RingHom.comp_id, q, ← key]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have q' : σ.toRingHom (algebraMap k K c) = algebraMap k _ c := (σ.restrictScalars k).commutes c
    rw [ev_map_commute, RingHom.comp_id, q']⟩
  have a := transcendence_basis_degree_bound k K fg ι ac ne τ y tb
  have := (a.2 _ 0 δ (a.1 _ (degree_bound_s c))).1 _ derivation_lift_to_poly
  rwa [zero_add, ← E, ← s] at this

end transcendence_main_conjectures.option_polynomial_evaluation
