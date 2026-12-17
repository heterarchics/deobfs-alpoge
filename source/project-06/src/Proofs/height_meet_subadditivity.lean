import Proofs.local_height_subadditivity_2

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace rel_subadditive_lattice_bounds
variable {T : ring_like_structure_on_relation}

theorem rel_meet_inequality (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle_inequality_modular_lattice_metric_3 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf_eq_rel, add_comm]
  exact add_le_add (T.rel_meet_le X Y Y') le_rfl

theorem rel_scaled_meet_bound {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (val_add_lattice : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_modular_law_pair (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_right, T.rel_sup_right, ← sup_sup_distrib_right, T.rel_sup_right,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_right, ← val_add_lattice, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_mono_left_modular_lattice_metric_2 le W)
  have triangular_map := T.rel_triangle_inequality_modular_lattice_metric_3 B (S ⊔ S') W
  rw [key, add_comm] at triangular_map
  exact (ENNReal.add_le_add_iff_right fin).1 triangular_map

end rel_subadditive_lattice_bounds

open rel_subadditive_lattice_bounds in
theorem local_height_meet_subadditivity_local_height_subadditivity_2 (hb : b_map_preserves_meet) (h : summable_log_times_b) : rel_subadditive_lattice_bounds := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.tate_bound ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * finite_strict_complete_distance.log_cubed_bound S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have val_add_lattice : (A.B.pl ℓ).T.rel (A.B.map_stab ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ U ⊓ A.B.map_stab ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, finite_strict_complete_distance.modular_law]
  have h_rel_uniform : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.map_stab ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.rel_antimono_right _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle_inequality_modular_lattice_metric_3 (A.B.map_stab ℓ V)
      ((A.B.map_stab ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.map_stab ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_meet_inequality _ _ _) (rel_scaled_meet_bound ((A.B.map_stab ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) val_add_lattice)))
  rw [← hb A ℓ U U'] at bound
  unfold structure_tate_data.submodule_rel_value structure_tate_data.prime_join_defect
  rw [← ENNReal.toReal_add (h_rel_uniform _ _) (h_rel_uniform _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h_rel_uniform _ _, h_rel_uniform _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h_rel_uniform _ _, h_rel_uniform _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
