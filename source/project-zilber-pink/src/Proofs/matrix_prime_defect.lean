module

public import Proofs.matroid_entropy_localization

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

def matrix_max_abs_entry {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def left_inclusion_matrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def right_inclusion_matrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def equivalence_permutation_matrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def row_support_log_sum {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace matroid_structure_entropy_decomposition_determinant_3
variable (A : matroid_structure_entropy_decomposition_determinant_3) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_relation_at_prime (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.conjugate_tau ℓ (S.map (matrix_map_int_to_ring ℚ t))) ((A.conjugate_tau ℓ S).map t)
def global_relation_ennreal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.local_relation_at_prime ℓ t S
def prime_join_defect (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.conjugate_tau ℓ (S ⊔ S')) (A.conjugate_tau ℓ S ⊔ A.conjugate_tau ℓ S')).toReal
variable {A}
abbrev g_S_bound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ t) S
abbrev equiv_extension_pointwise_iff (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) S
abbrev submodule_map_sum_elim_zero (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) S
abbrev perm_2 (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ e) S
abbrev finsum_is_O_of_each_is_O (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule S S'
abbrev nsmul_2 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin n => S
end matroid_structure_entropy_decomposition_determinant_3

open matroid_structure_entropy_decomposition_determinant_3 in
structure entropy_structure (A : matroid_structure_entropy_decomposition_determinant_3) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.sub_module_closure_inductive S → A.global_relation_ennreal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.sub_module_closure_inductive S → deg S ≤ 0
  sum_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
    deg (finsum_is_O_of_each_is_O S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.sub_module_closure_inductive S → deg (perm_2 e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.sub_module_closure_inductive S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.step_family, -Real.binEntropy (finite_strict_complete_distance.theta_log_map U) ≤ deg U
  g_S_bound : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.sub_module_closure_inductive S →
    Function.Injective g.mulVec →
    deg S + A.delta_i g S - finite_strict_complete_distance.theta_log_map S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g ≤ deg (matroid_structure_entropy_decomposition_determinant_3.g_S_bound g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.sub_module_closure_inductive S →
    deg S + A.delta_i (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (submodule_map_sum_elim_zero S)

end entropy_decomposition_determinant
