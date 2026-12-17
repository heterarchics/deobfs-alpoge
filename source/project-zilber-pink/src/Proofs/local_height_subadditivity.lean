import Proofs.local_height_subadditivity_2

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace ennreal_to_real_bound

theorem ennreal_toReal_sum_le_ennreal_to_real_bound {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem prime_rel_ne_top {A₀ : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] (B : structure_tate_data A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.conjugate_tau ℓ U) (B.conjugate_tau ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ le_sup_right)
  rw [B.tate_bound ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end ennreal_to_real_bound

open ennreal_to_real_bound in
theorem summable_log_times_b_implies_local_height_join_subadditivity : summable_log_times_b → ennreal_to_real_bound := by
  intro h A ℓ a U U' V ha hU hU'
  unfold structure_tate_data.submodule_rel_value structure_tate_data.prime_join_defect
  exact ennreal_toReal_sum_le_ennreal_to_real_bound (translated_relation_scaled_measure.rel_subadditivity_bound _ _ _ _)
    (prime_rel_ne_top A.B ℓ ha U V) (prime_rel_ne_top A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
