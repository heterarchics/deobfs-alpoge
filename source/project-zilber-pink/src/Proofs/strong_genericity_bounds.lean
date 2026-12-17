import Proofs.bounded_equivalence_classes
import Proofs.equivariant_pair_property

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.equivariant_pair_congruence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.W Matrix almost_complex_lattice_automorphic.L fast_growing_bounds_algebraic.K
open almost_complex_lattice_automorphic.Lie (commutator_x)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [derivation_basis_structure ℂ α] [Fintype ι] [sc_reaches_class s n 0] {x : α → vec_2 n ℂ}
theorem intersection_of_strongly_generic {S S' : valuation_subring_relation.W → α → Prop} (h : class_bounded_equivalence valuation_subring_relation s S i) (h' : class_bounded_equivalence valuation_subring_relation s S' i) : class_bounded_equivalence valuation_subring_relation s (fun w a => S w a ∧ S' w a) i :=
  (class_bounded_equivalence.tower_le_prod (h := h) (h' := h')).up
variable [h : transcendental_witness ℂ s x i]
instance linear_combination_genericity {r : α → Fin n → Matrix ι ι ℂ} [transcendental_witness ℂ s r j] : transcendental_witness ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : sc_reaches_class s (to_lex_ordering ℂ α) i := ⟨h.c⟩
  (inferInstance : transcendental_witness ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance ad_operator_genericity {L : structure_alt_jac n} [c : algebraic_element ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : transcendental_witness ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : sc_reaches_class s (to_lex_ordering ℂ α) i := ⟨h.c⟩
  have := transcendental_witness.const (α := α) (h := c)
  (linear_combination_genericity (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance matrix_vector_annihilation_genericity {A : α → sq_matrix n ℂ} [transcendental_witness ℂ s A j] : class_bounded_equivalence valuation_subring_relation s (fun _ a => x a ∈ proj_second_component (A a)) (max i j + 4) :=
  have : sc_reaches_class s (to_lex_ordering ℂ α) i := ⟨h.c⟩
  (inferInstance : class_bounded_equivalence valuation_subring_relation s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem bounded_data_is_strongly_generic (s : Sc) [class_preserves_equivalence valuation_subring_relation s] {n c₀ : ℕ} {L : structure_alt_jac n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : valuation_invariance (s.tower_10_pow_100 99) (pairing_with_nu_definition c₀ L ι) := by
  have : sc_reaches_class s n 0 := ⟨h1⟩
  have : sc_reaches_class s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → sc_reaches_class s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : algebraic_element ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (algebraic_element.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices class_bounded_equivalence valuation_subring_relation s (fun O a => pairing_with_nu_definition c₀ L ι O.1 a) 99 from this.h
  simp only [pairing_with_nu_definition]
  iterate 8 refine class_bounded_equivalence.ex (h := ?_)
  simp only [compatible_subring_structure, is_killing_subalgebra, Lie.Sub, commutator_x, commutes_with_all_tovs, good_action_structure, monotone_predicate_le, entries_in_ring, idempotent_congruence_condition, seminorm_structure, height_growth_structure, AuxiliaryDataStructure, Submodule.mem_sup, ad_trace_bilinear_form]
  repeat' refine intersection_of_strongly_generic ?_ ?_
  all_goals exact class_bounded_equivalence.up inferInstance (by decide)

theorem relation_monotone_zero_level (alternating_form : bounded_equivalence_extension_on_valuation_subrings) {F : ℕ → ℕ} (g : fast_growing_structure F) : uniform_property (iterate_99 F) := fun _ _ _ _ _ _ _ b => have := alternating_form.sc_from_growth g b; bounded_data_is_strongly_generic (sc_from_growth g b)
theorem bound_on_A_99 (alternating_form : bounded_equivalence_extension_on_valuation_subrings) : uniform_property (A 99) := fun _ _ _ _ _ _ _ b => have := alternating_form.sc_from_ack_two b; bounded_data_is_strongly_generic (sc_from_ack_two b)
theorem property_A_100 (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) (v2 : gl_lift_valuation_cover) (alternating_form : bounded_equivalence_extension_on_valuation_subrings) : bounded_degree_bound_property_equivariant_pair_congruence (A 100) :=
  (composition_satisfies_property_equivariant_pair_congruence over_morphism_component_properties v2 (lambda_slope 99) (bound_on_A_99 alternating_form)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem property_iterated (over_morphism_component_properties : cartan_criterion_group_invariant_lie_adjoint_and_bilinear_forms) (v2 : gl_lift_valuation_cover) (alternating_form : bounded_equivalence_extension_on_valuation_subrings) {F : ℕ → ℕ} (g : fast_growing_structure F) : bounded_degree_bound_property_equivariant_pair_congruence (iterate_99 (iterate_99 F)) :=
  jacobson_property_holds over_morphism_component_properties v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (relation_monotone_zero_level alternating_form g)

end fast_growing_bounds_algebraic.equivariant_pair_congruence
