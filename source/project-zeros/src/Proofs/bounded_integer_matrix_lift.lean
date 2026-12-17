module
public import Proofs.weighted_sum_sieve_data
public import Proofs.field_energy_height_bound

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace integer_lift_and_matrix_construction

theorem integer_entry_bounded_lift (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upper_unipotent_matrix_field_valuation_galois ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨-c, by simp [upper_unipotent_matrix_field_valuation_galois], by simp⟩
  · exact ⟨0, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩

theorem house_of_integer_embedding (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def mk_bounded_matrix (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.finite_step_range_condition (D.z v)) (hk : 1 ≤ k) :
    w.matrix_family_structure k where
  tomatrix_step_function_data_structure := D
  parameterized_level_map v := upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := integer_entry_bounded_lift (L := L) (cN v) i l
    rw [hx, house_of_integer_embedding]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end integer_lift_and_matrix_construction

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
