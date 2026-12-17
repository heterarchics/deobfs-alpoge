import Proofs.witt_vector_height_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_unit_coeff

theorem ev_witt_vector_coefficient {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : tree_truncation_data p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (map_stab p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (teichm_ller_lift p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [teichm_ller_lift, WittVector.coeff_mk]
  rw [map_stab, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_coeff_at_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem witt_vector_unit_zeroth_coeff_nonzero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end witt_vector_unit_coeff

theorem unit_witt_vector_zero_coeff_nonzero_direct : witt_vector_unit_coeff := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, witt_vector_unit_coeff.ev_witt_vector_coefficient]
  exact pow_ne_zero _ (pow_ne_zero _ (witt_vector_unit_coeff.witt_vector_unit_zeroth_coeff_nonzero ha))

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
