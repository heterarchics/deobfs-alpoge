module
public import Proofs.core_extension_construction
public import Proofs.fiber_local_to_global_lift
public import Proofs.witt_vector_coefficients_2
public import Proofs.trace_product_recurrence

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {φ A : Type} [CommRing A]

def def_p_adic_filter (p : ℕ) [Fact p.Prime] (Z : Set A) : tree_data_witt_verschiebung_filtration_2.filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_vector_product_type p A) where
  level := witt_filter_submodule p Z
  mono _ _ h := monotone_in_subset_and_degree subset_rfl h
  one_mem := one_mem_zero_filtration
  mul_mem := mul_mem_filtration

private lemma p_adic_map_of_element_in_filter_level_one {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    lift_to_power_ring p a ∈ (def_filtered_ring_structure p Z).F 1 0 := by
  have h := (filtered_ring_F_iff (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using generator_mem_filtration_one (p := p) ha)
  simpa using h

private lemma p_adic_map_polynomial_coeff_bound {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (morphism_evaluation_at_points : ∀ e, q.coeff e ∈ Z) :
    q.map (lift_to_power_ring p) ∈ ((def_filtered_ring_structure p Z).polynomial_filtration 1).F a 0 := by
  refine ((def_filtered_ring_structure p Z).polynomial_filtration 1).mono (by push_cast; omega) le_rfl
    ((def_filtered_ring_structure p Z).bounded_degree_filtration_lift 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact p_adic_map_of_element_in_filter_level_one (morphism_evaluation_at_points e)

private lemma filter_level_implies_monomial_bound {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (witt_vector_product_type p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((def_filtered_ring_structure p Z).polynomial_filtration 1).F n 0) : Q ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (def_p_adic_filter p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (def_filtered_ring_structure p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, filtered_ring_F_iff] at h
  have h' : Q.coeff j ∈ witt_filter_submodule p Z (n - j) := by simpa using h
  exact h'

theorem table_data.validity_conditions_ring_homomorphism_compatibility.recurrence_universal_solution [Finite φ] {b : coefficient_data s A} {t : table_data s φ A}
    {c : covering_data_linear_recurrence_and_polynomial_bounds s φ} (hb : b.validity_conditions_ring_homomorphism_compatibility) (ht : t.validity_conditions_ring_homomorphism_compatibility c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : extended_fiber_index s.σ.g → ℕ,
      ∃ Q ∈ tree_data_witt_verschiebung_filtration_2.filtered_polynomial_submodule (def_p_adic_filter p (t.curry_at_pair c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : witt_vector_ring_hom p A) (C : core_extension_data (b.pair_data_map x.reduce_element).core),
          Algebra.trace (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⟮(b.pair_data_map x.reduce_element).eta_map C η⟯ C.K
              (∏ i, (b.pair_data_map x.reduce_element).scalar_family_evaluation C ((t.pair_data_map x.reduce_element).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((b.pair_data_map x.reduce_element).eta_map C η))
              (Q.map (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.extended_vertex_type × extended_fiber_index s.σ.g × Fin s.degree_bound_extended_vertex_fiber_types =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.extended_vertex_type × (extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have morphism_evaluation_at_points : (t.table f η).bad_prime_set ⊆ t.curry_at_pair c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_analytic_at_7 := ht f η hη
  have hn := s.s_eta_bound η
  obtain ⟨Q, hQ, h_comap_eq_6⟩ := trace_product_formula_linear_recurrence_and_polynomial_bounds_3 ((def_filtered_ring_structure p (t.curry_at_pair c b f)).polynomial_filtration 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (lift_to_power_ring p)))
    (τ := fun γ => ((t.table f η).τ γ).map (lift_to_power_ring p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_analytic_at_7.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_analytic_at_7.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact p_adic_map_polynomial_coeff_bound (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => morphism_evaluation_at_points (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => p_adic_map_polynomial_coeff_bound (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => morphism_evaluation_at_points (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((def_filtered_ring_structure p (t.curry_at_pair c b f)).polynomial_filtration 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((def_filtered_ring_structure p (t.curry_at_pair c b f)).polynomial_filtration 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, filter_level_implies_monomial_bound hQ', fun x C => ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x).comp (lift_to_power_ring p) = x.reduce_element :=
    RingHom.ext fun _ => rfl
  have hb' : (b.pair_data_map x.reduce_element).validity_conditions_ring_homomorphism_compatibility := coefficient_data.validity_conditions_ring_homomorphism_compatibility.map (f := x.reduce_element) hb
  have hh := coefficient_data.validity_conditions_ring_homomorphism_compatibility.valuation_bound_on_evaluation_ring_homomorphism_compatibility (C := C) hb' (ht.map hb x.reduce_element f η hη)
  refine h_comap_eq_6 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, homogeneous_form_eval_diophantine_approximation_main_2]
    exact hh.eqn c'
  · rw [Polynomial.map_map, homogeneous_form_eval_diophantine_approximation_main_2]
    exact hh.trace γ

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
