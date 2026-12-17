module
public import Proofs.matrix_transfer_construction
public import Proofs.cone_sum_relations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.pair_encoding_and_cone_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def pair_to_indexed_function {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def pair_to_indexed_equiv (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := pair_to_indexed_function
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [pair_to_indexed_function]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [pair_to_indexed_function]

theorem pair_uniformity_preserved_by_encoding {N : ℕ} [NeZero N] {F₁ F₂ : product_finite_type → σ → ZMod N} (h : uniform_random_variable fun o => (F₁ o, F₂ o)) :
    uniform_random_variable fun o => pair_to_indexed_function (F₁ o, F₂ o) :=
  independent_family_measure.indep_equiv_map h (pair_to_indexed_equiv N)

theorem cone_additivity_under_encoding (S : zeta_measure_structure D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α))
    {F₁ F₂ : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable fun o => (F₁ o, F₂ o)) :
    Cone.cone_module_from_family S n (fun x : σ × Fin 2 => A x.1) (fun o => pair_to_indexed_function (F₁ o, F₂ o)) =
      Cone.cone_module_from_family S n A F₁ ⊞₂ Cone.cone_module_from_family S n A F₂ := by
  have hG := pair_uniformity_preserved_by_encoding h
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun x o => pair_to_indexed_function (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, mollifier_function_construction S n (A x.1) (fun o => pair_to_indexed_function (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hA x.1))
  rw [Cone.cone_module_from_family, convex_set_exists.finset_sum_fubini hu, additive_combinatorics_sieve.Cone.Order.cone_double_sum_swap convex_set_exists _ _ fun a _ i _ => hu (a, i), modular_pair_constructions.finset_sum_split_two]
  simp [Cone.cone_module_from_family, pair_to_indexed_function]

def shear_matrix_unit (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cone_convolution_sum_identity (S : zeta_measure_structure D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α))
    {F₁ F₂ : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable fun o => (F₁ o, F₂ o)) :
    Cone.cone_module_from_family S n A F₁ ⊞₂ Cone.cone_module_from_family S n A F₂ = Cone.cone_module_from_family S n A F₁ ⊞₂ Cone.cone_module_from_family S n A (fun o => F₁ o + F₂ o) := by
  have h' : uniform_random_variable fun o => (F₁ o, F₁ o + F₂ o) :=
    independent_family_measure.indep_equiv_map h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← cone_additivity_under_encoding S hA h, ← cone_additivity_under_encoding S hA h',
    ← is_rat_approximation_projection_norm_quasirandom_bounds.product_matrix_transfer_cone_invariant S hA (shear_matrix_unit (ZMod (p ^ n))) (pair_uniformity_preserved_by_encoding h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [shear_matrix_unit, pair_to_indexed_function, Fin.sum_univ_two]

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.pair_encoding_and_cone_identities
