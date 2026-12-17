import Proofs.scaled_evaluation_vanishing
import Proofs.monic_poly_vanishing

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix MvPolynomial almost_complex_lattice_automorphic fast_growing_bounds_algebraic.B.monic_polynomial_integral_dependence
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
variable {Y θ} {b d : ℕ} {u : A → ℂ}
def matrix_system_scalar (S : Matrix (Fin d) κ ℂ) (Y : Set A) (θ : A → κ → ℂ) (b : ℕ) (u : A → ℂ) (Q : Polynomial (MvPolynomial (Fin d) ℂ)) : Prop :=
  Q.Monic ∧ (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ Y, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
variable {S : Matrix (Fin d) κ ℂ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
theorem matrix_system_scalar.scaled_matrix (h : matrix_system_scalar S Y θ b u Q) {x} (m : x ∈ Y) (s : ℂ) : Q.eval₂ (eval (S *ᵥ (s • θ x))) (s ^ b * u x) = 0 := by
  rw [← mul_zero (s ^ (Q.natDegree * b)), ← h.2.2 x m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun j l => ?_
  rw [val_eval_in_subring (h.2.1 j), ← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 l)), Nat.add_sub_cancel]
  ring
def height_inv_real_le_two (S : Matrix (Fin d) κ ℂ) : MvPolynomial (Fin d) ℂ →+* MvPolynomial κ ℂ :=
  (aeval fun i => ∑ c, C (S i c) * X c : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom
theorem eval_comp_matrix_hom (z : κ → ℂ) : (eval z).comp (height_inv_real_le_two S) = eval (S *ᵥ z) :=
  (evaluation_alg_hom_at_point _ z).trans (congrArg eval (funext fun i => by simp [mulVec, dotProduct]))
theorem eval_nested_substitution (z : κ ⊕ Unit → ℂ) (R : MvPolynomial (κ ⊕ Unit) ℂ) :
    eval z (Q.eval₂ ((rename Sum.inl).toRingHom.comp (height_inv_real_le_two S)) R) = Q.eval₂ (eval (S *ᵥ (z ∘ Sum.inl))) (eval z R) := by
  rw [Polynomial.hom_eval₂, ← eval_comp_matrix_hom, ← RingHom.comp_assoc]
  exact congrArg (fun f => Q.eval₂ (RingHom.comp f _) _) (RingHom.ext fun p => eval_rename _ _ _)
theorem min_inv_bound {B : Type} [CommRing B] [IsDomain B] (φ : MvPolynomial (Fin d) ℂ →+* B) (inj : Function.Injective φ) (hi : φ.IsIntegral)
    (u : B) : ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧ m.eval₂ φ u = 0 ∧ (∀ p : Polynomial _, p.eval₂ φ u = 0 → m ∣ p) ∧
      ∀ w t, m.eval₂ (eval w) t = 0 → ∃ ψ : B →+* ℂ, (∀ p, ψ (φ p) = eval w p) ∧ ψ u = t := by
  let _ := φ.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have valuation_prime_not_dvd : IsIntegral (MvPolynomial (Fin d) ℂ) u := hi u
  have dvd_map : ∀ p : Polynomial (MvPolynomial (Fin d) ℂ), p.eval₂ φ u = 0 → minpoly _ u ∣ p := fun p z =>
    minpoly.isIntegrallyClosed_dvd valuation_prime_not_dvd z
  refine ⟨_, minpoly.monic valuation_prime_not_dvd, minpoly.aeval _ u, dvd_map, fun w t r => ?_⟩
  have c : (Polynomial.eval₂RingHom φ u).comp Polynomial.C = φ := RingHom.ext fun p => by simp
  obtain ⟨ψ, e⟩ := lifting_ring_hom_through_integral_extension (Polynomial.eval₂RingHom φ u) (RingHom.IsIntegral.tower_top Polynomial.C _ (c.symm ▸ hi))
    (Polynomial.eval₂RingHom (eval w) t) (fun a => ⟨Polynomial.C (C a), by simp⟩) fun p m => by
      obtain ⟨q, rfl⟩ := dvd_map p m
      rw [RingHom.mem_ker, map_mul, Polynomial.coe_eval₂RingHom, r, zero_mul]
  exact ⟨ψ, fun p => by simpa using RingHom.congr_fun e (.C p), by simpa using RingHom.congr_fun e .X⟩
theorem orbit_is_least_element (ind : ∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ Y, eval (S *ᵥ θ x) P = 0) → P = 0)
    (pr : (vanishingIdeal ℂ (scaled_evaluation_set Y θ b u)).IsPrime) (q : matrix_system_scalar S Y θ b u Q) (hc : ∀ c, ∃ R, matrix_system_scalar S Y θ 1 (θ · c) R) :
    ∃ Q', matrix_system_scalar S Y θ b u Q' ∧ Q'.natDegree ≤ Q.natDegree ∧ ∀ w t, Q'.eval₂ (eval w) t = 0 →
      ∃ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (scaled_evaluation_set Y θ b u)), S *ᵥ (z ∘ Sum.inl) = w ∧ z (Sum.inr ()) = t := by
  let π := Ideal.Quotient.mk (vanishingIdeal ℂ (scaled_evaluation_set Y θ b u))
  let φ := π.comp ((rename Sum.inl).toRingHom.comp (height_inv_real_le_two S))
  have ev : ∀ (R : Polynomial (MvPolynomial (Fin d) ℂ)) p, R.eval₂ φ (π p) = 0 ↔ ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 →
      R.eval₂ (eval (S *ᵥ (s • θ x))) (eval (Sum.elim (s • θ x) fun _ => s ^ b * u x) p) = 0 := fun R p => by
    rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun a x m s n => (eval_nested_substitution (Sum.elim (s • θ x) _) p).symm.trans (a _ (membership_characterization_bounded_height_polynomials_and_eigenform_existence.2 ⟨s, n, x, m, rfl⟩)), fun a z m => by
      obtain ⟨s, n, x, m', rfl⟩ := membership_characterization_bounded_height_polynomials_and_eigenform_existence.1 m
      exact (eval_nested_substitution _ p).trans (a x m' s n)⟩
  have iX : ∀ j, φ.IsIntegralElem (π (X j)) := Sum.rec
    (fun c => (hc c).imp fun R r => ⟨r.1, (ev R _).2 fun x m s _ => by simpa using r.scaled_matrix m s⟩)
    fun _ => ⟨Q, q.1, (ev Q _).2 fun x m s _ => by simpa using q.scaled_matrix m s⟩
  obtain ⟨m, monomial_to_poly, m0, dvd_map, p_lifts_to_ring⟩ := min_inv_bound φ ((injective_iff_map_eq_zero φ).2 fun p z => descent_approximation_framework.filtered_ring_approximation.mv_polynomial_vanishes_on_scaled_set_is_zero (Y := Y) (z := fun x => S *ᵥ θ x) ind
    fun x m s n => by simpa [mulVec_smul] using (ev (.C p) 0).1 ((Polynomial.eval₂_C _ _).trans z) x m s n) (fun p => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
      change φ.IsIntegralElem (π p)
      induction p using MvPolynomial.induction_on with
      | C a => exact (show φ (C a) = π (C a) by simp [φ, height_inv_real_le_two]) ▸ φ.isIntegralElem_map
      | add p q a b => rw [map_add]; exact a.add φ b
      | mul_X p j a => rw [map_mul]; exact a.mul φ (iX j)) (π (X (.inr ())))
  obtain ⟨Q', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := total_coeff_degree (Y := Y) (z := fun x => S *ᵥ θ x) (f := u) (k := b) monomial_to_poly fun x m s n => by
    simpa [mulVec_smul] using (ev _ _).1 m0 x m s n
  have valuation_subring_approximation_truncation := fun R (r : matrix_system_scalar S Y θ b u R) => dvd_map R ((ev R _).2 fun x m s _ => by simpa using r.scaled_matrix m s)
  obtain rfl := Polynomial.eq_of_monic_of_dvd_of_natDegree_le monomial_to_poly p1 (valuation_subring_approximation_truncation _ ⟨p1, two_pow_le_ack_three, pow_four_le_two_pow⟩) p2
  refine ⟨Q', ⟨p1, two_pow_le_ack_three, pow_four_le_two_pow⟩, Polynomial.natDegree_le_of_dvd (valuation_subring_approximation_truncation Q q) q.1.ne_zero, fun w t r => ?_⟩
  obtain ⟨ψ, e1, e⟩ := p_lifts_to_ring w t r
  have e2 : ψ.comp π = eval fun j => ψ (π (X j)) := ringHom_ext (fun a => by simpa [φ, height_inv_real_le_two] using e1 (C a)) fun _ => by simp
  refine ⟨fun j => ψ (π (X j)), fun p m => (RingHom.congr_fun e2 p).symm.trans ((congrArg ψ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans
    (map_zero _)), funext fun i => ?_, e⟩
  have := (RingHom.congr_fun e2 _).symm.trans (e1 (X i))
  simpa [height_inv_real_le_two, mulVec, dotProduct] using this

end diophantine_approximation_bounds_7.direct_sum_decomposition
