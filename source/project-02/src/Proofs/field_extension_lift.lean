import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

def lift_element_along_field_extension {F E : Type} [Field F] [Field E] [Algebra F dual_algebraic_closure_Q] [Algebra E dual_algebraic_closure_Q]
    (h : is_rational_over F ≤ is_rational_over E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem lift_element_respects_algebra_map {F E : Type} [Field F] [Field E] [Algebra F dual_algebraic_closure_Q] [Algebra E dual_algebraic_closure_Q]
    (h : is_rational_over F ≤ is_rational_over E) (a : F) : algebraMap E dual_algebraic_closure_Q (lift_element_along_field_extension h a) = algebraMap F dual_algebraic_closure_Q a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def field_embedding_ring_hom {F E : Type} [Field F] [Field E] [Algebra F dual_algebraic_closure_Q] [Algebra E dual_algebraic_closure_Q]
    (h : is_rational_over F ≤ is_rational_over E) : F →+* E where
  toFun := lift_element_along_field_extension h
  map_one' := (algebraMap E dual_algebraic_closure_Q).injective (by rw [lift_element_respects_algebra_map, map_one, map_one])
  map_mul' a b := (algebraMap E dual_algebraic_closure_Q).injective (by
    rw [lift_element_respects_algebra_map, map_mul, map_mul, lift_element_respects_algebra_map, lift_element_respects_algebra_map])
  map_zero' := (algebraMap E dual_algebraic_closure_Q).injective (by rw [lift_element_respects_algebra_map, map_zero, map_zero])
  map_add' a b := (algebraMap E dual_algebraic_closure_Q).injective (by
    rw [lift_element_respects_algebra_map, map_add, map_add, lift_element_respects_algebra_map, lift_element_respects_algebra_map])

theorem infinite_finite_implies_height_extension_main_approximation_theorem_3 : infinite_finite_implies_height_extension_main_approximation_theorem_2 := by
  intro limit_of_frobenius_twists evaluate_at_onepoint F _ _ _ E _ _ _ T h
  let : Algebra F E := (field_embedding_ring_hom h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have bound_monotone_exponent : ∀ a : F, algebraMap E dual_algebraic_closure_Q (algebraMap F E a) = algebraMap F dual_algebraic_closure_Q a :=
    lift_element_respects_algebra_map h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := evaluate_at_onepoint F E
  choose S hS h_finite_support_7 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F dual_algebraic_closure_Q a) = _
    rw [← bound_monotone_exponent, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F dual_algebraic_closure_Q a) = _
    rw [← bound_monotone_exponent, T.finite_homogeneous_polynomial_vanishing, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v frame_derivative_formula => (hS l v).2 frame_derivative_formula)
  · intro φ
    rw [limit_of_frobenius_twists F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v frame_derivative_formula
      have kernel_nonzero : φ (f v) ≠ 0 := right_ne_zero_of_mul frame_derivative_formula
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, kernel_nonzero, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v frame_derivative_formula => by
        rw [(hS l v).1 frame_derivative_formula]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, h_finite_support_7 l, hrank]
      ring
    · intro l _ l' _ kernel_nonzero
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact kernel_nonzero (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
