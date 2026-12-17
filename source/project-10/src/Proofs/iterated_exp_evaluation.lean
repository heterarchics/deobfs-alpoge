module
public import Proofs.witt_vector_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds option_extension_property_witt_vector_polynomial_idioms_2)

theorem evaluation_extension_from_iterated_exp : implies_evaluation_extension := by
  intro collective_hypotheses_height_bound_implications p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', total_coeff_degree, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (collective_hypotheses_height_bound_implications p K n).2.2.2.2 k R hn hR
  refine ⟨R', total_coeff_degree, ?_⟩
  let u : tree_truncation_data p (Option ζ) (witt_mv_polynomial K n (Option ζ)) := teichm_ller_lift p (fun _ : Option ζ => n) K
  let Y : tree_truncation_data p ζ (witt_mv_polynomial K n (Option ζ)) := fun w => u (some w)
  let x' : tree_truncation_data p (Option ζ) (witt_mv_polynomial K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : Option ζ => n) := by
    simp [u, teichm_ller_lift, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (witt_mv_polynomial K n (Option ζ))) :=
      ((algebraMap (witt_mv_polynomial K n (Option ζ)) (FractionRing (witt_mv_polynomial K n (Option ζ)))).comp
        (algebraMap K (witt_mv_polynomial K n (Option ζ)))).toAlgebra
    let φ : witt_mv_polynomial K n (Option ζ) →ₐ[K] FractionRing (witt_mv_polynomial K n (Option ζ)) :=
      { algebraMap (witt_mv_polynomial K n (Option ζ)) (FractionRing (witt_mv_polynomial K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (witt_mv_polynomial K n (Option ζ)) (FractionRing (witt_mv_polynomial K n (Option ζ))) h
    have e0 :
        (tree_truncation_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (tree_truncation_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, tree_truncation_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' (some w) =
        tree_truncation_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' none *
          tree_truncation_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) (x' none) *
          WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [ev_map_commute, homogeneous_form_eval_diophantine_approximation_main_2 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, ev_map_commute]
  intro S _ _ x y
  let z : tree_truncation_data p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_map_ev_teichmuller (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [ev_map_commute, map_mul, map_pow, map_pow, ev_map_commute] at h1
  have e1 : ev K _ (tree_truncation_data.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : witt_mv_polynomial K n (Option ζ) →ₐ[K] S => f R') (ev_congruent_mod_eq fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (tree_truncation_data.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : witt_mv_polynomial K n ζ →ₐ[K] S => f R) (ev_congruent_mod_eq fun w => hu (some w))
  have eval_rename_sum_inr_eq_aeval_map : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_X_eq_coeff z _
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map] at h1
  exact h1

end bounded_height_framework.V.graded_valuation_witt_vectors
