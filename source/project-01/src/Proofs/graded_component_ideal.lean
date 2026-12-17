import Proofs.diophantine_implication_chains
import Proofs.homogeneous_generation
import Proofs.algebraic_integer_poly_bounds

set_option autoImplicit false
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.B ideal_saturation_main_theorems.B.homogeneous_generation_property

namespace ideal_saturation_main_theorems.D

theorem scaled_convexity_bound.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (exponential_map_posdef N K)} {G : J → exponential_map_posdef N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : span_equals_homogeneous_ideal_element D I (span_2 O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := ideal_saturation_main_theorems.E.algebraic_integer_divisibility_and_poly_bounds.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem main_implication_chain_main_implication_chain_4_3 : extended_hypotheses_bundle → homogeneous_span_and_approximation → span_implies_generating_set_property → ideal_decomposition_and_valuation_condition := by
  intro o coeff_map_sum ⟨is_eigenform_under_fixing_subgroup, _, decode_index⟩ N n d
  have k := o.toauxiliary_data_spectral_sl2_analytic.todiophantine_full_statement_extends_hypotheses.todiophantine_hypotheses
  obtain ⟨lifted_derivation, decode_index⟩ := decode_index (N + d)
  generalize is_eigenform_under_fixing_subgroup (N + d) = D at lifted_derivation decode_index
  refine ⟨D, (bounded_multi_indices N D).card, fun K _ _ T I ⟨sum_is_type_fn, cut, gt, red⟩ => ?_⟩
  have m₀ : entropy_axioms_full n d 0 0 I := ⟨cut, sum_is_type_fn.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (sum_is_type_fn.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.f_is_additive N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans lifted_derivation)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := gen_prime_and_generation k o.unit_ratio_nonvanishing ((k.gl_action_preserves_val N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => bound_span ((h f).2 p)
    obtain ⟨R, _, _, x, image_preserves_family, specialized_dimension, ge⟩ := o.good_point_exists N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, image_preserves_family, specialized_dimension, ge, gt R _ (d_dx2 k e image_preserves_family)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (coeff_map_sum N D K O (move g I)).1
    exact ⟨g, _, scaled_convexity_bound.up e, G, rfl, (decode_index N n d 0 0 K O _ le_rfl ((k.gl_action_preserves_val N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end ideal_saturation_main_theorems.D
