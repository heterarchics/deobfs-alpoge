import Proofs.diophantine_implication_chains
import Proofs.graded_ideal_specialization
import Proofs.homogeneous_component_divisor

open MvPolynomial Set IsLocalRing

namespace ideal_saturation_main_theorems.D

theorem radical_ideal_recovery_from_homogeneous_span : base_hypotheses_bundle → homogeneous_span_and_approximation → radical_ideal_recovery := by
  intro o coeff_map_sum N n d a b K _ _ O I equiv_fin_to_finsupp _ q D G hG e
  have hI := ((o.f_is_additive N n K I).1 d a b equiv_fin_to_finsupp).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have h_proj_onto_lie : saturation_2 I = I := by
    have e : I = saturation_2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext equiv_fin_to_finsupp.cut
    exact (congrArg saturation_2 e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := index_type_main.cubic_growth_dominance ((o.gen N _ _ (span_2 (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (h_proj_onto_lie.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := coeff_map_sum N (t + i) K O I
  refine height_bound_thue_siegel.fg_submodule_in_ideal_implies_in_H (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, height_bound_thue_siegel.poly_norm]
  exact I.mul_mem_left _ (hI _ hf i)

end ideal_saturation_main_theorems.D
