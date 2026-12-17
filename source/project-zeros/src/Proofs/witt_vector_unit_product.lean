module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

def recursive_unit_product {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (N : ℕ → filtration_pair M) (p D : ℕ) (t : Kˣ) : ℕ → (weighted_family M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * recursive_unit_product N p D t j

def truncated_matrix_with_powers {p : ℕ} [Fact p.Prime] (r : ℕ) (t : witt_vector_over_Zp p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p) i l else binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p) i l

theorem unit_product_commutes_with_homomorphism {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ)
    (N : ℕ → filtration_pair M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (recursive_unit_product N p D t j) = recursive_unit_product (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [recursive_unit_product]
  | succ j ih =>
    simp only [recursive_unit_product, map_mul, map_pow, ih]
    rw [filtration_pair.tor_map_naturality (N j) h p D t]

end spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
