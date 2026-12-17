module
public import Proofs.height_bound_framework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

namespace map_commutes_constructions

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem map_commutes_with_construction_map_commutes_constructions (G : MvPolynomial (Fin 2) R) :
    map f (subst_two_vars R r G) = subst_two_vars S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [subst_two_vars]
  | add P Q hP hQ => simp only [subst_two_vars, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [subst_two_vars, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem map_commutes_with_map_commutes_constructions_2 : map f (prod_X_pow_ex R r) = prod_X_pow_ex S r := by
  simp [prod_X_pow_ex, map_prod]

theorem map_commutes_with_map_commutes_constructions_3 : map f (prod_X_pow_ex_minus_one R r) = prod_X_pow_ex_minus_one S r := by
  simp [prod_X_pow_ex_minus_one, map_prod]

theorem map_commutes_with_map_commutes_constructions_4 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (constraint_vector R r K' G s₀ n₀ M j) = constraint_vector S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [constraint_vector, map_commutes_with_construction_map_commutes_constructions, map_commutes_with_map_commutes_constructions_2, map_commutes_with_map_commutes_constructions_3]

end map_commutes_constructions

theorem main_result_122 : map_commutes_constructions := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L group_convolution_form hconst
  funext x
  rw [polynomial_evaluation_map_height_bound_framework_4, WittVectorDataStructure.ideal_of_evaluation_map, ← MvPolynomial.eval₂_map, map_commutes_constructions.map_commutes_with_map_commutes_constructions_4, group_convolution_form, hconst]
  simp

end bounded_height_framework.height_bound_framework
