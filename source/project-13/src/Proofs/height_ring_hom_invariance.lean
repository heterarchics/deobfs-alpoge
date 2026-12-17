import Proofs.etale_point_height_bound
import Proofs.height_field_extension

namespace bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds
open NumberField Module IntermediateField
open diophantine_approximation_height_bounds (ht)

theorem height_eq_max_abs_norm {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.degree_weight_finsupp ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.degree_weight_finsupp, bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.height_eq_mul_height_height_and_lattice_definitions_2 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem height_invariant_under_ring_hom_height_absolute_value_bounds_2_3 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have boolean_component_weight : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [height_eq_max_abs_norm, height_eq_max_abs_norm, ← boolean_component_weight, bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.height_preserved_under_embedding_height_and_lattice_definitions_2 K L φ 2 ![x, 1]]

theorem height_invariant_under_minpoly_root {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have complex_sign_to_zmod2 : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (height_invariant_under_ring_hom_height_absolute_value_bounds_2_3 (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (height_invariant_under_ring_hom_height_absolute_value_bounds_2_3 ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [complex_sign_to_zmod2]

end bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds
