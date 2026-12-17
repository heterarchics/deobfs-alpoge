module
public import Proofs.witt_vector_approximation_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra derivation_height_bounds option_extension_property_witt_vector_polynomial_idioms_2)

theorem evaluation_extension_from_iterated_exp : implies_evaluation_extension := by
  intro iterated_exp_properties_hold p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', total_coeff_degree, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (iterated_exp_properties_hold p K n).2.2.2.2 k R hn hR
  refine ⟨R', total_coeff_degree, ?_⟩
  let u : triplet_structure p (Option ζ) (local_chart_data_theta_series_lie_algebra K n (Option ζ)) := teichm_ller_lift p (fun _ : Option ζ => n) K
  let Y : triplet_structure p ζ (local_chart_data_theta_series_lie_algebra K n (Option ζ)) := fun w => u (some w)
  let x' : triplet_structure p (Option ζ) (local_chart_data_theta_series_lie_algebra K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : Option ζ => n) := by
    simp [u, teichm_ller_lift, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) :=
      ((algebraMap (local_chart_data_theta_series_lie_algebra K n (Option ζ)) (FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ)))).comp
        (algebraMap K (local_chart_data_theta_series_lie_algebra K n (Option ζ)))).toAlgebra
    let φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →ₐ[K] FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ)) :=
      { algebraMap (local_chart_data_theta_series_lie_algebra K n (Option ζ)) (FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (local_chart_data_theta_series_lie_algebra K n (Option ζ)) (FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) h
    have e0 :
        (triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) x' (some w) =
        triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) x' none *
          triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) (x' none) *
          WittVector.map (φ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* FractionRing (local_chart_data_theta_series_lie_algebra K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, homogeneous_form_eval_diophantine_approximation_main_2 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, ev_commutes_with_alg_hom_graded_ideal_witt_constructions]
  intro S _ _ x y
  let z : triplet_structure p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_map_ev (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, map_mul, map_pow, map_pow, ev_commutes_with_alg_hom_graded_ideal_witt_constructions] at h1
  have e1 : ev K _ (triplet_structure.map (ψ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : local_chart_data_theta_series_lie_algebra K n (Option ζ) →ₐ[K] S => f R') (eval_congr_on_vars fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (triplet_structure.map (ψ : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : local_chart_data_theta_series_lie_algebra K n ζ →ₐ[K] S => f R) (eval_congr_on_vars fun w => hu (some w))
  have g_inverse_lipschitz : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_coeff z _
  rw [e1, e2, g_inverse_lipschitz] at h1
  exact h1

end bounded_height_framework.V.graded_valuation_witt_vectors
