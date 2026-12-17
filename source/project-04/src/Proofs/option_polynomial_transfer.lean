import Proofs.empty_module_15
import Proofs.valuation_height_axioms
import Proofs.polynomial_vanishing_height
import Proofs.transcendence_basis_cardinality
set_option autoImplicit false
open E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open MvPolynomial (aeval optionEquivLeft)
open scoped Classical
noncomputable section
namespace bounded_ackermann_dependence_framework.option_polynomial_transfer

variable {τ : Type}
theorem optionEquivLeft_preserves_property {c : ℕ} {H : MvPolynomial (Option τ) ℤ} (b : main_estimates_and_descent c H) : bounded_univariate_poly_of_mv c (optionEquivLeft ℤ τ H) :=
  (hilbert_function_degree_bounds.interleaved_element_construction τ τ c c 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H b
section
variable {R : Type} [CommRing R]
theorem ev (x : R) (y : τ → R) (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y).toRingHom).eval x = aeval (fun o : Option τ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.eval_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; cases i <;> simp
theorem nz {c : ℕ} {y : τ → R} (n : ¬ bounded_algebraic_dependence c y) {H : MvPolynomial (Option τ) ℤ} (h : H ≠ 0) (b : main_estimates_and_descent c H) :
    (optionEquivLeft ℤ τ H).map (aeval y).toRingHom ≠ 0 := fun o =>
  n ⟨_, Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h), (optionEquivLeft_preserves_property b).2 _,
    (Polynomial.coeff_map (aeval y).toRingHom _).symm.trans (by rw [o, Polynomial.coeff_zero])⟩
end
variable {Ω : Type} [Field Ω] [Fintype τ]
theorem encard_cover_bound {c : ℕ} {y : τ → Ω} (n : ¬ bounded_algebraic_dependence c y) :
    ∃ U : Finset Ω, U.card ≤ hilbert_function_degree_bounds.T 8 (c + card (Option τ)) * c ∧ ∀ u, bounded_dependence_with_constant c y u → u ∈ U := by
  have k := hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds.card_bound_trivial (Option τ) c
  have f := Set.finite_of_encard_le_coe k
  refine ⟨f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map (aeval y).toRingHom).roots.toFinset,
    (Finset.card_biUnion_le_card_mul _ _ c fun H h => ?_).trans (Nat.mul_le_mul_right _ ?_), fun u ⟨H, a, b, z⟩ => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (optionEquivLeft_preserves_property (f.mem_toFinset.1 h)).1))
  · rw [f.encard_eq_coe_toFinset_card] at k; exact_mod_cast k
  · exact Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 b,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (nz n a b)).2 ((ev u y H).trans z))⟩
section
end
end option_polynomial_transfer
open option_polynomial_transfer
end bounded_ackermann_dependence_framework
