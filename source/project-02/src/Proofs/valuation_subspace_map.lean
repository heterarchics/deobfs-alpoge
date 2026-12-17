import Proofs.derivation_lattice_reduction

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F}

noncomputable def linear_map_from_div (co : has_valuation_axioms) (hz : P.to_fin_conversion z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := dual_coefficient_map X n z P i
  map_add' f g := by simp only [dual_coefficient_map, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [dual_coefficient_map, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem linear_map_apply_eq_eval_scaled_polynomial (co : has_valuation_axioms) (hz : P.to_fin_conversion z = 1) (n i : ℤ) (q : F) : linear_map_from_div X co hz n i q = dual_coefficient_map X n z P i q := rfl

theorem valuation_coefficient_vanishing_iff (co : has_valuation_axioms) (hz : P.to_fin_conversion z = 1) (n i : ℤ) (q : F) :
    P.upper_tail_sup (i - n * X.K P) q ↔ ∀ l < i, dual_coefficient_map X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem R_monotone_in_subspace (cl : conjecture_bundle_reduced_basis_valuation) (n : ℤ) {E E' : divisor_data k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  frame_rank_monotone cl.valuation_ring_membership (add_le_add_right h _)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
