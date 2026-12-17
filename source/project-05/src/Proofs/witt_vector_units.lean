module
public import Proofs.height_bound_framework
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant MvPolynomial NumberField

namespace existence_of_lifting

variable {p : ℕ} [Fact p.Prime]

theorem witt_vector_unit_of_coprime_witt_vector_unit_commute {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) = (n : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p n).1 h0)

theorem witt_vector_product_unit_implies_each_unit {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (witt_vector_unit_of_coprime_witt_vector_unit_commute hN)

theorem map_commutes_with_discriminant_instance {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : eval_two_var_poly (map f G) 0 1 = f (eval_two_var_poly G 0 1) := by
  rw [eval_two_var_poly, eval_two_var_poly, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem to_univariate_commutes_with_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : dehomogenize_mvpoly (map f G) = Polynomial.map f (dehomogenize_mvpoly G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [dehomogenize_mvpoly]
  | add a b ha hb =>
    simp only [dehomogenize_mvpoly] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [dehomogenize_mvpoly] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end existence_of_lifting

theorem witt_vector_section_named : existence_of_lifting := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ h_delta_3 u w hq hG hΔ h_bezout hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have h_is_integral_18 : ∀ i, IsUnit (σ i Δ) := existence_of_lifting.witt_vector_product_unit_implies_each_unit σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (eval_two_var_poly G 0 1)) := fun i => by
    have h := h_is_integral_18 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_aeval_witt_jacobian : ∀ i, IsUnit (σ i h_delta_3) := fun i => by
    have h := h_is_integral_18 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [existence_of_lifting.map_commutes_with_discriminant_instance]; exact hlead i) (σ i h_delta_3) (u.map (σ i)) (w.map (σ i)) (h_aeval_witt_jacobian i)
    (by rw [existence_of_lifting.to_univariate_commutes_with_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, h_bezout, Polynomial.map_C])
  choose θ hθ h_good_set_prop using hroots
  refine ⟨⟨fun i => σ i (eval_two_var_poly G 0 1), θ, fun _ => ![(s₀ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact existence_of_lifting.witt_vector_unit_of_coprime_witt_vector_unit_commute hs
    · exact existence_of_lifting.witt_vector_unit_of_coprime_witt_vector_unit_commute hn
    · exact existence_of_lifting.witt_vector_unit_of_coprime_witt_vector_unit_commute hM
  · rw [WittVectorDataStructure.submodule_x]
    dsimp only
    rw [← existence_of_lifting.map_commutes_with_discriminant_instance]
    exact (h_good_set_prop i).symm

end bounded_height_framework.height_bound_framework
