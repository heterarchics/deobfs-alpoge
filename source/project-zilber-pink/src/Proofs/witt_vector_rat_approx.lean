module
public import Proofs.galois_filtration_valuation_ext
public import Proofs.step_submodule_rank_defects
public import Mathlib.NumberTheory.NumberField.House

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem is_dense_field_ext : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def conductor_sum (y : h.W.M.F) : ℝ := -∫ a, h.normalized_degree (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.finite_step_range_condition y
  mean : y.step_mean = 0
  range : probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds y R
  ht : h.conductor_sum y ≤ B

def approximation_sequence (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

structure geometric_data where
  supp : Finset (transcendental_witness L)
  n : ∀ p : transcendental_witness L, (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X
  atom_2 : ∀ p, (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 (n p) = 0

def corrected_integral_def (ν : h.geometric_data) (y : h.W.M.F) : ℝ :=
  h.conductor_sum y - ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p)

structure matrix_family_structure (k : ℕ) extends matrix_step_filtration_foundations.matrix_step_function_data_structure h.W.M k where
  parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (parameterized_level_map v)
  one : ∀ v, (parameterized_level_map v).det = 1
  fin : ∀ v, h.finite_step_range_condition (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ H

def matrix_family_structure.matrix_family_local_compat {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.parameterized_level_map v).map p.1.ι) ∧ (∀ v, E'.z v = h.field_map p (E.z v)) ∧ E'.R = E.R

end masking_structure

end additive_combinatorics_sieve.Field
