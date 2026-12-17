module

public import Proofs.automorphism_energy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem universe_compatibility (w : main_construction_data_additive_combinatorics_sieve L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : product_finite_type → vec_mod_q w.D q') (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q) (hU : uniform_random_variable (shifted_pair X fun o k => set_mapped_x k o)) :
    uniform_random_variable (shifted_pair X fun o k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) := by
  classical
  let s : vec_mod_q w.D q' → vec_mod_q w.D q := fun x => basis_repr_to_zmod (w.basis_poly_term 1) q (-lift_vec_to_O (w.basis_poly_term 1) x)
  let e : vec_mod_q w.D q' × (κ → vec_mod_q w.D q) ≃ vec_mod_q w.D q' × (κ → vec_mod_q w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact independent_family_measure.indep_equiv_map hU e

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_family_galois_universe
