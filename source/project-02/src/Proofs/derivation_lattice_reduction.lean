import Proofs.valuation_deriv_axioms
import Proofs.valuation_reduction_map_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem derivation_add_mul_simp (f h : F) : node_image X f h = f * X.D h := rfl

theorem derivation_add_mul_preserves {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (f : F) :
    good_element_condition_growth_sequence_moments d (a + node_image X f) := fun c => by simp [ha c]

theorem derivation_smul_preserves {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : good_element_condition_growth_sequence_moments d a) (u : k) :
    good_element_condition_growth_sequence_moments (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem evaluation_of_finite_sum_of_singles {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem frame_R_characterization (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {E : divisor_data k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-E P - n * X.K P) q := by
  rw [Frame.R, cl.valuation_ring_membership]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem valuation_smul_right (cl : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {f : F} (c : k) (h : P.upper_tail_sup n f) : P.upper_tail_sup n (c • f) := by
  simpa [Algebra.smul_def] using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap cl.trivial_on_base c) h

theorem valuation_height_bounds_2.add (cl : conjecture_bundle_reduced_basis_valuation) {a a' : Derivation ℤ F F} {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} {z : valuation_subring_data_reduced_basis_valuation k F → F} {N : ℕ}
    (h : valuation_height_bounds_2 a D z N) (h' : valuation_height_bounds_2 a' D z N) : valuation_height_bounds_2 (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.multiplicative_to_additive_valuation k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.multiplicative_to_additive_valuation k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem valuation_height_bounds_2.smul (cl : conjecture_bundle_reduced_basis_valuation) {a : Derivation ℤ F F} {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} {z : valuation_subring_data_reduced_basis_valuation k F → F} {N : ℕ}
    (h : valuation_height_bounds_2 a D z N) (u : k) : valuation_height_bounds_2 (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using valuation_smul_right cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using valuation_smul_right cl u (h.2 P hP)⟩

theorem valuation_shift_by_K (co : has_valuation_axioms) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ) (w : F) :
    P.upper_tail_sup (i + X.K P) w ↔ P.upper_tail_sup i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem iff_region_membership (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} {z : valuation_subring_data_reduced_basis_valuation k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.to_fin_conversion (z P) = 1) (w : F) :
    valuation_height_bounds_2 (node_image X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [frame_R_characterization cl]
  simp only [evaluation_of_finite_sum_of_singles, valuation_height_bounds_2, derivation_add_mul_simp]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (valuation_shift_by_K co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (valuation_shift_by_K co (P.valuation_uniformizer_val cl.h_val_surjective) _ w).2 (h.2 P hP)
  · exact (valuation_shift_by_K co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (valuation_shift_by_K co (P.valuation_uniformizer_val cl.h_val_surjective) _ w).1 (by simpa [hP] using h P)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
