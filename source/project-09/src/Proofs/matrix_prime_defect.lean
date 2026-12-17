module

public import Proofs.adelic_local_measure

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

namespace adelic_structure
variable (A : adelic_structure) {ι κ : Type} [Fintype ι] [Fintype κ]
def prime_local_relation_measure (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.map_stab ℓ (S.map (matrix_map_int_to_ring ℚ t))) ((A.map_stab ℓ S).map t)
def total_log_prime_weighted_measure (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.prime_local_relation_measure ℓ t S
def prime_join_defect (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.map_stab ℓ (S ⊔ S')) (A.map_stab ℓ S ⊔ A.map_stab ℓ S')).toReal
variable {A}
abbrev mapped_sub (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_2.Sub.map (matrix_map_int_to_ring ℚ t) S
abbrev psi_bot_comap (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) S
abbrev invariant_x (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := matroid_structure_entropy_decomposition_determinant_2.Sub.map (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) S
abbrev bounded_equiv (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := matroid_structure_entropy_decomposition_determinant_2.Sub.map (equivalence_permutation_matrix ℚ e) S
abbrev sub_equiv_congr (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_sum S S'
abbrev power_two_le_n (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : Fin n => S
end adelic_structure

open adelic_structure in
structure entropy_structure (A : adelic_structure) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.sub_module_closure_inductive S → A.total_log_prime_weighted_measure t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.sub_module_closure_inductive S → deg S ≤ 0
  Sub_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
    deg (sub_equiv_congr S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.sub_module_closure_inductive S → deg (bounded_equiv e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.sub_module_closure_inductive S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.step_family, -Real.binEntropy (finite_strict_complete_distance.log_cubed_bound U) ≤ deg U
  mapped_sub : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.sub_module_closure_inductive S →
    Function.Injective g.mulVec →
    deg S + A.galois_action_hom g S - finite_strict_complete_distance.log_cubed_bound S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g ≤ deg (adelic_structure.mapped_sub g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.sub_module_closure_inductive S →
    deg S + A.galois_action_hom (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (invariant_x S)

end entropy_decomposition_determinant
