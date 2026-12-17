module
public import Proofs.bounded_model_cocycle
public import Proofs.trivial_size_measure
public import Proofs.p_adic_filter_trace_bound
import all Proofs.p_adic_filter_trace_bound

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.V.algebraic_independence_bounding
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem table_data.validity_conditions_ring_homomorphism_compatibility.trace_polynomial_representation_linear_recurrence_and_polynomial_bounds {u : coefficient_data s A} {t : table_data s φ A} {c : covering_data_linear_recurrence_and_polynomial_bounds s φ}
    (hu : u.validity_conditions_ring_homomorphism_compatibility) (ht : t.validity_conditions_ring_homomorphism_compatibility c u) (total_coeff_degree : t.model_bounded (trivial_size_measure A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : extended_fiber_index s.σ.g → ℕ,
      ∃ Q ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (depth_to_nat_pow p (t.curry_at_pair c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : witt_vector_ring_hom p A) (C : core_extension_data (u.pair_data_map x.reduce_element).core),
          Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(u.pair_data_map x.reduce_element).eta_map C η⟯ C.K
              (∏ l, (u.pair_data_map x.reduce_element).scalar_family_evaluation C ((t.pair_data_map x.reduce_element).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((u.pair_data_map x.reduce_element).eta_map C η))
              (Q.map (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (trivial_poly_size_eq_natDegree _).symm.trans_le (subadditive_monotone_functional.coeff_bound_via_house (trivial_size_measure A).poly_height_instance hG ((total_coeff_degree.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((trivial_poly_size_eq_natDegree _).symm.trans_le ((total_coeff_degree.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.iterate_succ_strict_growth (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have morphism_evaluation_at_points : (t.table f η).bad_prime_set ⊆ t.curry_at_pair c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_analytic_at_6 := ht f η hη
  have hn := s.s_eta_bound η
  obtain ⟨Q, hQ, h_comap_eq_4⟩ := trace_product_formula_linear_recurrence_and_polynomial_bounds_3 ((def_filtered_ring_structure p (t.curry_at_pair c u f)).polynomial_filtration 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (ghost_var_zero p)))
    (τ := fun γ => ((t.table f η).τ γ).map (ghost_var_zero p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_analytic_at_6.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_analytic_at_6.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact p_adic_map_polynomial_coeff_bound (hB₁ f η c k) (by push_cast; omega)
        fun e => morphism_evaluation_at_points (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => p_adic_map_polynomial_coeff_bound (hB₂ f η γ) (by push_cast; omega)
      fun e => morphism_evaluation_at_points (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((def_filtered_ring_structure p (t.curry_at_pair c u f)).polynomial_filtration 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((def_filtered_ring_structure p (t.curry_at_pair c u f)).polynomial_filtration 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, filter_level_implies_monomial_bound hQ', fun x C => ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x).comp (ghost_var_zero p) = x.reduce_element :=
    RingHom.ext fun _ => rfl
  have hu' : (u.pair_data_map x.reduce_element).validity_conditions_ring_homomorphism_compatibility := coefficient_data.validity_conditions_ring_homomorphism_compatibility.map (f := x.reduce_element) hu
  have hh := coefficient_data.validity_conditions_ring_homomorphism_compatibility.valuation_bound_on_evaluation_ring_homomorphism_compatibility (C := C) hu' (ht.map hu x.reduce_element f η hη)
  refine h_comap_eq_4 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, homogeneous_form_eval_diophantine_approximation_main_2]
    exact hh.eqn c'
  · rw [Polynomial.map_map, homogeneous_form_eval_diophantine_approximation_main_2]
    exact hh.trace γ

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
