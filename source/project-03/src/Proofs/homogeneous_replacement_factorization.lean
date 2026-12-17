module
public import Proofs.etale_lift_valuation_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding


private def homogeneous_replacement_polynomial {R σ τ : Type} [CommRing R] (f : MvPolynomial σ R) (p : σ → Polynomial (MvPolynomial τ R))
    (Δ : MvPolynomial τ R) (d : ℕ) : Polynomial (MvPolynomial τ R) :=
  ∑ a ∈ f.support, Polynomial.C (C (f.coeff a)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

private theorem eval_homogeneous_replacement {R S σ τ : Type} [CommRing R] [CommRing S] (f : MvPolynomial σ R)
    (p : σ → Polynomial (MvPolynomial τ R)) (Δ : MvPolynomial τ R) {d : ℕ} (hd : f.totalDegree ≤ d)
    (ψ : MvPolynomial τ R →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (homogeneous_replacement_polynomial f p Δ d).eval₂ ψ y = D ^ d * eval₂ (ψ.comp C) (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [homogeneous_replacement_polynomial, Polynomial.eval₂_finset_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.coe_comp, Function.comp_apply]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-(ψ (C (f.coeff a)) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

public theorem main_factorization_polynomial_existence : existence_of_factorization_polynomial := by
  intro prime_lift ι α β γ K _ _ _ _ s ρ n w θ u v π p _ hp G hG
  classical
  let cast : MvPolynomial (Fin (n + 2)) ℤ →+* MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    MvPolynomial.map (Int.castRingHom _)
  let transcendence_rank_axioms_bundle := π.F.map cast
  let cast_delta := cast π.Δ
  let mapped_poly : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := fun o => (π.num o).map cast
  let q := homogeneous_replacement_polynomial G mapped_poly cast_delta G.totalDegree
  have h_delta_ne_zero : cast_delta ≠ 0 := by
    intro h0
    have hc : ((π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree) : ℤ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by
      have := congrArg (fun P : MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) =>
        P.coeff (Finsupp.single 0 π.Δ.totalDegree)) h0
      simp only [cast_delta, cast, coeff_map, eq_intCast] at this
      exact this
    have hm := π.ne_zero.2.2.1
    have hmem : Finsupp.single 0 π.Δ.totalDegree ∈ π.Δ.support := mem_support_iff.mpr hm
    have hle : (π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree)).natAbs ≤ 2 ^ s :=
      (Finset.single_le_sum (f := fun a => (π.Δ.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hmem).trans
        π.size.2.2.1.2
    rw [CharP.intCast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at hc
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hc)
    omega
  have transcendence_rank_bundle : transcendence_rank_axioms_bundle.Monic := π.monic.1.map cast
  have hsep : Polynomial.C cast_delta ∈ Ideal.span {transcendence_rank_axioms_bundle, transcendence_rank_axioms_bundle.derivative} := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom cast) π.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simpa [transcendence_rank_axioms_bundle, cast_delta, Polynomial.derivative_map] using this
  have hint : ∀ (S : Type) [Field S] (i : MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S)
      (O : ValuationSubring S) (f : MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (y : S),
      Function.Injective i → Prime f → f ∣ cast_delta → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) →
        transcendence_rank_axioms_bundle.eval₂ i y = 0 → q.eval₂ i y / i cast_delta ^ G.totalDegree ∈ O := by
    intro S _ i O f y hi hf h_divisibility_10 hO pair_weight_measure_pos
    letI : Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S := (i.comp C).toAlgebra
    let t : Fin (n + 2) → S := fun j => i (X j)
    have hk : (aeval t : MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S).toRingHom = i := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aeval_C, RingHom.algebraMap_toAlgebra]
      · intro j; simp [t]
    have morphism_evaluation_at_points : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = i.comp cast := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [cast]
      · intro j; simp [t, cast]
    have eventually_good : aeval t π.Δ = i cast_delta := congrArg (fun φ : _ →+* S => φ π.Δ) morphism_evaluation_at_points
    have commute_bound : uniform_rho_covering_bound π O t y f := by
      refine ⟨?_, hf, h_divisibility_10, fun a => ?_, ?_⟩
      · intro a b hab
        apply hi
        simpa [← hk] using hab
      · have : aeval t a = i a := congrArg (fun φ : _ →+* S => φ a) hk
        rw [this]; exact hO a
      · rw [morphism_evaluation_at_points, ← Polynomial.eval₂_map]; exact pair_weight_measure_pos
    have hmem := hG S O t y f commute_bound
    have hD : i cast_delta ≠ 0 := fun h0 => h_delta_ne_zero (hi (by rw [h0, map_zero]))
    have hq := eval_homogeneous_replacement G mapped_poly cast_delta le_rfl i y (Units.mk0 _ hD) rfl
    have complex_sign_to_zmod2 : aeval (cone_target_map π t y) G =
        eval₂ (i.comp C) (fun o => ((Units.mk0 _ hD)⁻¹ : Sˣ).1 * (mapped_poly o).eval₂ i y) G := by
      rw [aeval_def]
      congr 1
      funext o
      simp only [cone_target_map, Units.val_inv_eq_inv_val, Units.val_mk0, mapped_poly, Polynomial.eval₂_map, ← morphism_evaluation_at_points, eventually_good]
    rw [hq, ← complex_sign_to_zmod2, Units.val_mk0, mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
    exact hmem
  obtain ⟨P0, hP0⟩ := prime_lift (MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) transcendence_rank_axioms_bundle q cast_delta G.totalDegree transcendence_rank_bundle h_delta_ne_zero hsep
    (fun S _ i O f y hi hf h_divisibility_10 hO pair_weight_measure_pos => hint S i O f y hi hf h_divisibility_10 hO pair_weight_measure_pos)
  refine ⟨P0.eval₂ (rename (R := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none), ?_⟩
  intro S _ _ t y D hD pair_weight_measure_pos
  let ψ := (aeval t : MvPolynomial (Fin (n + 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S).toRingHom
  have morphism_evaluation_at_points : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = ψ.comp cast := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [cast, ψ]
    · intro j; simp [cast, ψ]
  have h_psi_2 : ψ cast_delta = D := by
    rw [show ψ cast_delta = (ψ.comp cast) π.Δ from rfl, ← morphism_evaluation_at_points]; exact hD
  have hP : aeval (fun o : Option (Fin (n + 2)) => o.elim y t)
      (P0.eval₂ (rename (R := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none)) = P0.eval₂ ψ y := by
    have := Polynomial.hom_eval₂ P0 (rename (R := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom
      (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom (X none)
    have hc : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom.comp (rename (R := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom = ψ :=
      MvPolynomial.ringHom_ext (fun c => by simp [ψ]) (fun j => by simp [ψ])
    have hx : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom
        (X none : MvPolynomial (Option (Fin (n + 2))) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = y := by simp
    rw [hc, hx] at this
    exact this
  have h_eval_zero_12 : transcendence_rank_axioms_bundle.eval₂ ψ y = 0 := by rw [Polynomial.eval₂_map, ← morphism_evaluation_at_points]; exact pair_weight_measure_pos
  have key : ψ cast_delta ^ G.totalDegree * P0.eval₂ ψ y = transcendence_rank_axioms_bundle.derivative.eval₂ ψ y * q.eval₂ ψ y := by
    have h1 := congrArg (fun P => P.eval₂ ψ y) (Polynomial.modByMonic_add_div (transcendence_rank_axioms_bundle.derivative * q) transcendence_rank_axioms_bundle)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, h_eval_zero_12, zero_mul, add_zero, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, map_pow] at h1
    exact h1
  have hq := eval_homogeneous_replacement G mapped_poly cast_delta le_rfl ψ y D h_psi_2
  have homogeneous_poly_deriv_at_zero : transcendence_rank_axioms_bundle.derivative.eval₂ ψ y = π.F.derivative.eval₂ (aeval t).toRingHom y := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, ← morphism_evaluation_at_points]
  have hG' : eval₂ (ψ.comp C) (fun o => (D⁻¹ : Sˣ).1 * (mapped_poly o).eval₂ ψ y) G =
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G := by
    rw [aeval_def]
    congr 1
    · exact RingHom.ext fun c => aeval_C _ _
    · funext o; simp only [mapped_poly, Polynomial.eval₂_map, ← morphism_evaluation_at_points]
  rw [hP]
  rw [h_psi_2, hq, homogeneous_poly_deriv_at_zero, hG'] at key
  apply (D.isUnit.pow G.totalDegree).mul_left_cancel
  rw [key]; ring

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing
