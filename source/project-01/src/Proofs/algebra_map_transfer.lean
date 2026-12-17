import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
import Proofs.kernel_prime_ideal

set_option autoImplicit false
noncomputable section
namespace parametrization_bound_main_framework.matrix_eigenvalue_lattice
end parametrization_bound_main_framework.matrix_eigenvalue_lattice
namespace effective_nullstellensatz_2.matrix_eigenvalue_lattice
open parametrization_bound_main_framework parametrization_bound_main_framework.matrix_eigenvalue_lattice
variable [height_bound_class]
open MvPolynomial effective_nullstellensatz_2.M
open transcendence_bounded_freeness (tangent_space_structure)
open hilbert_function_degree_bounds.C (main_result_6_2)
variable {M κ δ : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L] (fr : dense_implies_nonempty_extension) (σ : approx_condition_A M κ δ) (b : Fin σ.s → K)

theorem commutes_with_map_commutation_under_algebra_map_2 (P : tangent_space_structure (κ + 1) K) : polynomial_hom_add_variable (map (algebraMap K L) P) = map (algebraMap K L) (polynomial_hom_add_variable P) := by
  rw [polynomial_hom_add_variable, polynomial_hom_add_variable, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) fun j => by simp))
theorem sigma_pi_commutes_with_map (P : tangent_space_structure (κ + 1) K) : σ.π (algebraMap K L ∘ b) (map (algebraMap K L) P) = map (algebraMap K L) (σ.π b P) := by
  rw [approx_condition_A.π, approx_condition_A.π, polynomial_hom_rename_and_bind, polynomial_hom_rename_and_bind, map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun j => by simp)))
include fr
theorem G_composition {N d : ℕ} (u : bounded_poly_property N d → Fin σ.s) : main_result_6_2 ((algebraMap K L ∘ b) ∘ u) = map (algebraMap K L) (main_result_6_2 (b ∘ u)) :=
  (((fr K N d).1 _).2 L _).symm
theorem sigma_iff_under_map {P : tangent_space_structure M K} {Q} (e : Q = map (algebraMap K L) P) : σ.divisibility_condition_construction_data (algebraMap K L ∘ b) Q ↔ σ.divisibility_condition_construction_data b P := by
  simp only [e, approx_condition_A.divisibility_condition_construction_data, G_composition fr, commutes_with_map_commutation_under_algebra_map_2, ← map_bind₁, bind1_eq_zero_iff_dvd]
theorem bind1_commutes_with_map_commutation_under_algebra_map (P : tangent_space_structure M K) : bind₁ (σ.F (algebraMap K L ∘ b)) (map (algebraMap K L) P) = map (algebraMap K L) (bind₁ (σ.F b) P) := by
  rw [map_bind₁]
  exact congrArg (bind₁ · _) (_root_.funext fun i => G_composition fr σ b _)
theorem preserved_under_map_commutation_under_algebra_map (h : σ.graded_data_structure (algebraMap K L ∘ b)) : σ.graded_data_structure b where
  one := (algebraMap K L).injective (h.one.trans (map_one _).symm)
  join_adjoin_refinement := (irreducible_map_implies_prime (L := L) (by rw [← commutes_with_map_commutation_under_algebra_map_2, ← G_composition fr]; exact h.join_adjoin_refinement)).irreducible
  del := (sigma_iff_under_map fr σ b (map_X _ _).symm).not.1 h.del
  main_result_3_2 j := bind1_eq_zero_iff_dvd (L := L).1 (by simpa only [map_sub, map_mul, map_X, G_composition fr, commutes_with_map_commutation_under_algebra_map_2] using h.main_result_3_2 j)
  on := (sigma_iff_under_map fr σ b (by rw [← bind1_commutes_with_map_commutation_under_algebra_map fr, ← sigma_pi_commutes_with_map, ← G_composition fr])).1 h.on
  eq i := (sigma_iff_under_map fr σ b (by rw [← bind1_commutes_with_map_commutation_under_algebra_map fr, map_sub (map _), map_mul (map _), map_mul (map _), map_X, map_X, ← sigma_pi_commutes_with_map, ← sigma_pi_commutes_with_map, ← G_composition fr, ← G_composition fr])).1 (h.eq i)
  off := (sigma_iff_under_map fr σ b (by rw [← bind1_commutes_with_map_commutation_under_algebra_map fr, map_mul (map _), map_X, ← sigma_pi_commutes_with_map, ← G_composition fr])).not.1 h.off
  integral_dependence_property_proof i := (sigma_iff_under_map fr σ b (by simp only [approx_condition_A.number_field_discriminant_height_bounds, approx_condition_A.F, map_sub, map_pow, map_sum, map_mul, map_X, G_composition fr])).1 (h.integral_dependence_property_proof i)
theorem holds_commutation_under_algebra_map : prime_ideal_existence_main := fun M κ δ σ Ω _ _ β a_anticommutes_with_b => by
  have h := preserved_under_map_commutation_under_algebra_map fr σ β (a_anticommutes_with_b (AlgebraicClosure Ω))
  have p := h.join_adjoin_refinement.prime
  have f := fun N d u => ((fr Ω N d).1 u).1
  refine ⟨RingHom.ker (substitution_hom (polynomial_hom_add_variable (σ.H β)) fun i => polynomial_hom_add_variable (σ.A β i)), ⟨fun _ => hom, fun _ _ => kernel_homogeneous_iff_divisible⟩, fun L _ _ => ?_,
    trace_in_span_power p (fun z => σ.pos (Nat.le_zero.1 ?_)) (fun k => h.del ?_) h.main_result_3_2,
    fun P => F_maps_I_to_I p (f _ _ _) (fun _ => f _ _ _) (fun _ => f _ _ _) rfl (fun _ => rfl) rfl h.on h.eq h.off,
    fun i => (kernel_homogeneous_iff_divisible ((isHomogeneous_X_pow _ _).sub (.sum _ _ _ fun _ _ => (f _ _ _).mul (f _ _ _)))).2 (h.integral_dependence_property_proof i)⟩
  · rw [eval_kernel_map_eq_kernel_eval_mapped, ← commutes_with_map_commutation_under_algebra_map_2, ← G_composition fr]
    refine height_one_ideal (preserved_under_map_commutation_under_algebra_map (L := AlgebraicClosure L) fr σ _ ?_).join_adjoin_refinement.prime
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact a_anticommutes_with_b _
  · exact (monomial_le_degreeOf 0 (mem_support_iff.2 (((((fr Ω κ σ.d).2.2.2 _).2.1 σ.μ σ.deg).trans h.one).trans_ne one_ne_zero))).trans_eq z
  · rwa [approx_condition_A.divisibility_condition_construction_data, bind₁_X_right]

end effective_nullstellensatz_2.matrix_eigenvalue_lattice
