import Proofs.valuation_dichotomy_height
import Proofs.algebra_tower_evaluation
set_option autoImplicit false

namespace derivation_frame_existence
open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation Filter Topology

theorem exterior_power_and_dual_basis : symbolic_dynamics_data → cauchy_integral_torus → covering_space_lift_exists → derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3 → derivation_axioms → auxiliary_derivations_analytic_property := by
  intro sh c_prime_is_valid val_compatibility eval_divX_decomposition fourier_transform_sum_a_identity k E ι _ _ _ _ _ p A _ τ δ ξ u equiv_fin_to_finsupp fg h_finite_2 hδ ex h_cross_ratio
  have := (algebraMap k ℂ).charZero
  choose D' hD' using ex
  obtain ⟨D, hD⟩ := (fourier_transform_sum_a_identity k E).2.1 p ξ h_cross_ratio.1
  have d' : ∀ a b, D' a (τ b) = if a = b then 1 else 0 := fun a b => by rw [← hD', hδ]; split_ifs <;> rfl
  have f1 : ∀ j x, D j x = ∑ i, D' i x * D j (τ i) := fun j => ((fourier_transform_sum_a_identity k E).2.2 E).2 p _ D' h_finite_2 d' (D j)
  have f2 : ∀ i x, D' i x = ∑ j, D j x * D' i (ξ j) := fun i => ((fourier_transform_sum_a_identity k E).2.2 E).2 p ξ D h_cross_ratio hD (D' i)
  obtain ⟨s, hs⟩ := (Subalgebra.fg_top A).2 fg
  obtain ⟨t, Δ, Z, morphism_evaluation_at_points, hS⟩ := val_compatibility k E (ι ⊕ (s ⊕ Fin p × s) ⊕ Fin p × Fin p ⊕ Fin p × Fin p) p ξ
    (Sum.elim u (Sum.elim (Sum.elim (fun a => a.1.1) fun q => D q.1 q.2.1.1) (Sum.elim (fun q => D q.1 (τ q.2)) fun q => D' q.1 (ξ q.2)))) equiv_fin_to_finsupp h_cross_ratio
  let v := Polynomial.aevalTower (aeval ξ : MvPolynomial (Fin p) k →ₐ[k] E) t
  let e := fun q : complex_vector_main_multivariable_approximation p × ℂ => Polynomial.aevalTower (aeval q.1 : MvPolynomial (Fin p) k →ₐ[k] ℂ) q.2
  have e_anticommutation : ∀ q S, e q S = ring_hom_from_pq (map_polynomial_to_complex S) q := fun q S => algebra_tower_analytic_eval.aeval_tower_composition_algebra_tower_analytic_eval S q.1 q.2
  have element_family_pullback_morphism : v (Polynomial.C Δ) = aeval ξ Δ := Polynomial.aevalTower_C _ _ _
  have finset_product_norm_ratio : ∀ q, e q (Polynomial.C Δ) = eval q.1 Z.field_sum_sq_bound := fun q => (Polynomial.aevalTower_C _ _ _).trans (by rw [morphism_evaluation_at_points.1, eval_map, aeval_def])
  obtain ⟨R, hR, pt⟩ := algebra_tower_analytic_eval.implies_loc v (c := Polynomial.C Δ) (element_family_pullback_morphism ▸ (map_ne_zero_iff _ h_cross_ratio.1).2 fun z => Z.period_pair_discriminant_nonzero (by rw [morphism_evaluation_at_points.1, z, map_zero]))
  rw [element_family_pullback_morphism] at hR pt
  have nonvanishing_specialization_derivation_wronskian_galois_invarian : ∀ q ∈ Z.matrix_factorization_consequence, ∃ ev : R →ₐ[k] ℂ, ∀ (x : R) (n : ℕ) S, v S = aeval ξ Δ ^ n * x → ev x = e q S / e q (Polynomial.C Δ) ^ n := fun q hq => by
    obtain ⟨P, hP, -, adjugate_times_eval⟩ := morphism_evaluation_at_points.2.1
    refine pt (e q) (fun S z => ?_) (finset_product_norm_ratio q ▸ hq.2)
    obtain ⟨T, rfl⟩ := (adjugate_times_eval S).1 z
    rw [map_mul, e_anticommutation, ← hP, hq.1, zero_mul]
  have : Nonempty (R →ₐ[k] ℂ) := (sh p 0 0 Z fun _ => 0).1.elim fun q hq => (nonvanishing_specialization_derivation_wronskian_galois_invarian q hq).nonempty
  choose! ev aeval_homogeneous_scaling_independence_valuation using nonvanishing_specialization_derivation_wronskian_galois_invarian
  have right_mul_end := fun i => (hR _).2 ⟨1, (hS i).imp fun S h => h.trans (congrArg (· * _) (pow_one _).symm)⟩
  have h : A ≤ R := fun x hx => (Algebra.adjoin_le (S := R.comap A.val) fun a ha => right_mul_end (.inr (.inl (.inl ⟨a, ha⟩)))) (hs.ge (Algebra.mem_top (x := ⟨x, hx⟩)))
  have one : ∀ q ∈ Z.matrix_factorization_consequence, ∀ (x : R) S, eval_mv_poly_at_transcendence_basis ξ t S = aeval ξ Δ * x → ev q x = ring_hom_from_pq (map_polynomial_to_complex S) q / eval q.1 Z.field_sum_sq_bound := fun q hq x S a => by
    rw [aeval_homogeneous_scaling_independence_valuation q hq x 1 S (by rw [pow_one]; exact a), pow_one, finset_product_norm_ratio, e_anticommutation]
  have z0 : ∀ S, v S = aeval ξ Δ ^ 0 * eval_mv_poly_at_transcendence_basis ξ t S := fun S => by rw [pow_zero, one_mul]; rfl
  refine ⟨t, Δ, Z, R, h, ev, morphism_evaluation_at_points, fun i => ⟨right_mul_end (.inl i), hS (.inl i)⟩, fun S => ⟨(hR _).2 ⟨0, S, z0 S⟩, fun q hq => ?_⟩, fun U σ hU => ?_⟩
  · exact (aeval_homogeneous_scaling_independence_valuation q hq ⟨_, (hR _).2 ⟨0, S, z0 S⟩⟩ 0 S (z0 S)).trans (by rw [pow_zero, div_one, e_anticommutation])
  have and_of_pred : ∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U := fun a y hy => by
    obtain ⟨n, S, b⟩ := (hR a).1 a.2
    have h_gaussian_3 := ((c_prime_is_valid p U hU.1).1 σ hU.2.1).1 y hy
    have ne : e (y, σ y) (Polynomial.C Δ) ^ n ≠ 0 := pow_ne_zero n ((finset_product_norm_ratio (y, σ y)).trans_ne (hU.2.2 y hy).2)
    exact ((algebra_tower_analytic_eval.and_of_pred S h_gaussian_3).div ((algebra_tower_analytic_eval.and_of_pred (Polynomial.C Δ) h_gaussian_3).pow n) ne).congr (mem_of_superset (hU.1.mem_nhds hy) fun z hz => (aeval_homogeneous_scaling_independence_valuation _ (hU.2.2 z hz) a n S b).symm)
  let V : Fin p → Fin p → R := fun j i => ⟨D j (τ i), right_mul_end (.inr (.inr (.inl (j, i))))⟩
  let W : Fin p → Fin p → R := fun i j => ⟨D' i (ξ j), right_mul_end (.inr (.inr (.inr (i, j))))⟩
  refine ⟨and_of_pred, fun y => .of fun j i => ev (y, σ y) (V j i), algebra_tower_analytic_eval.matrix_content fun j i => (and_of_pred (V j i)).continuousOn, fun y hy => ⟨?_, fun a j => ?_⟩⟩
  · exact algebra_tower_analytic_eval.sum_of_determinant_heights_bound _ V W fun i l => (f2 i (τ l)).symm.trans (d' i l)
  · refine algebra_tower_analytic_eval.shift_deriv (fun y => (ev (y, σ y)).comp (Subalgebra.inclusion h)) δ (fun i => ev (y, σ y) (V j i)) (pigeonhole_large_coordinate j) 
      (fun a => (and_of_pred (Subalgebra.inclusion h a) y hy).differentiableAt) hs (fun a ha => ?_) a
    obtain ⟨S, b⟩ := hS (.inr (.inl (.inl ⟨a, ha⟩)))
    obtain ⟨S', b'⟩ := hS (.inr (.inl (.inr (j, ⟨a, ha⟩))))
    have c : (fun y => ev (y, σ y) (Subalgebra.inclusion h a)) =ᶠ[𝓝 y] fun z => ring_hom_from_pq (map_polynomial_to_complex S) (z, σ z) / eval z Z.field_sum_sq_bound :=
      mem_of_superset (hU.1.mem_nhds hy) fun z hz => one _ (hU.2.2 z hz) (Subalgebra.inclusion h a) S b
    have r : ((∑ i, V j i * Subalgebra.inclusion h (δ i a) : R) : E) = D j a :=
      (algebra_tower_analytic_eval.cons_bit _ _).trans ((f1 j a).trans (Finset.sum_congr rfl fun i _ => congrArg (· * D j (τ i)) (hD' i a).symm)).symm
    refine (DFunLike.congr_fun (c.fderiv_eq (𝕜 := ℂ)) (pigeonhole_large_coordinate j)).trans ((eval_divX_decomposition k E p ξ t Δ Z (D j) j a S S' morphism_evaluation_at_points (fun i => (hD j i).trans (if_congr eq_comm rfl rfl)) b b' U σ hU y hy).trans
      ((one _ (hU.2.2 y hy) (∑ i, V j i * Subalgebra.inclusion h (δ i a)) S' (b'.trans (congrArg (aeval ξ Δ * ·) r.symm))).symm.trans ?_))
    simp only [map_sum, map_mul, AlgHom.comp_apply]
end derivation_frame_existence
