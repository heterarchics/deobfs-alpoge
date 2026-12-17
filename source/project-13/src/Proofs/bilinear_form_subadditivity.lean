import Proofs.bilinear_form_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

variable {A₀ : adelic_structure} {F : Type} [Field F] [NumberField F] (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F)

private theorem rel_ne_top_for_nonzero_shift (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.map_stab ℓ U) (B.map_stab ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ultrafilter_limit_completeness.rel_antimono_right _ _ le_sup_right)
  rw [B.tate_bound ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem subadditivity_of_b_function (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' u_sub : B.M.Sub Unit) :
    B.submodule_rel_value ℓ a U u_sub ≤ B.submodule_rel_value ℓ a U U' + B.submodule_rel_value ℓ a U' u_sub := by
  unfold witt_vector_structure_algebraic_number_theory_minkowski.submodule_rel_value
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.map_stab ℓ U' ⊔ o) (B.map_stab ℓ u_sub ⊔ o) ≤
      (B.pl ℓ).T.rel (B.map_stab ℓ U') (B.map_stab ℓ u_sub ⊔ o) := by
    have h := ultrafilter_limit_completeness.rel_join_le (B.pl ℓ).T.todistance_structure_entropy_decomposition_determinant (B.map_stab ℓ U') (B.map_stab ℓ u_sub ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.map_stab ℓ U) (B.map_stab ℓ u_sub ⊔ o) ≤
      (B.pl ℓ).T.rel (B.map_stab ℓ U) (B.map_stab ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.map_stab ℓ U') (B.map_stab ℓ u_sub ⊔ o) :=
    (ultrafilter_limit_completeness.rel_triangle_inequality_modular_lattice_metric_3 _ _ (B.map_stab ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (rel_ne_top_for_nonzero_shift B ℓ ha U U')
      (rel_ne_top_for_nonzero_shift B ℓ ha U' u_sub)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨rel_ne_top_for_nonzero_shift B ℓ ha U U', rel_ne_top_for_nonzero_shift B ℓ ha U' u_sub⟩) hle

theorem bilinear_form_triangle_inequality : bilinear_form_triangle_ineq_bilinear_form_box_bounds := by
  intro A q a U U' u_sub ha
  unfold witt_vector_structure_algebraic_number_theory_minkowski.prime_sum_log_relation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (subadditivity_of_b_function A.B ℓ ha U U' u_sub) (Real.log_natCast_nonneg _)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
