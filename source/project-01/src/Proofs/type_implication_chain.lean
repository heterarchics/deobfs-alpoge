import Proofs.equiv_polynomial_axioms
import Proofs.nilpotent_matrix_minor_bounds

set_option autoImplicit false
namespace ideal_saturation_main_theorems.E
theorem chain_of_type_implications : auxiliary_data_spectral_sl2_analytic → environment_bundle → matrix_conjugation_decomposition → nonvanishing_determinant_existence_main_implication_chain_5 := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.closure_under_arithmetic_2 f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    galois_module_rank_bound.index_type_constructor o.todiophantine_full_statement_extends_hypotheses o.stable_form_prop o.unit_gl_preservation hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (galois_module_rank_bound.le_of_le_default l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end ideal_saturation_main_theorems.E
