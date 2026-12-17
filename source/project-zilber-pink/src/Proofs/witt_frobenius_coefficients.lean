module
public import Proofs.witt_frobenius_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem coeff_zero_witt_polynomial_expansion (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    witt_frobenius_endomorphism p K ι d n c ((teichm_ller_lift p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (teichm_ller_lift p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (teichm_ller_lift p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [teichm_ller_lift]
    simp [h0]
  · have hX : (teichm_ller_lift p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : ι × Fin d => n) := by
      simp [teichm_ller_lift, hn]
      try rfl
    rw [hX, witt_frobenius_endomorphism, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem indeterminate_image_under_witt_frobenius : indeterminate_image_formula := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, conjugate_tau p (fun _ : ι × Fin d => n) K (X m) =
      (teichm_ller_lift p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [conjugate_tau, aeval_X]
  rw [hb, map_pow, coeff_zero_witt_polynomial_expansion, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, conjugate_tau, aeval_C, algebraMap_eq, map_pow]

end bounded_height_framework
