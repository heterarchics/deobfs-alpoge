module

public import Proofs.group_action_on_subspaces

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

structure rank_function_structure_entropy_decomposition_determinant_2 (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  shift_is_monotone_lattice_data_construction_3 : ∀ ϑ, Monotone (sh ϑ)
  shift_subadditive_bounds : ∀ ϑ threshold_val l, sh threshold_val (sh ϑ l) ≤ sh (ϑ + threshold_val) l ∧ sh (ϑ + threshold_val) l ≤ sh threshold_val (sh ϑ l)
  projection_zero_index : ∀ l, sh 0 l ≤ l
  nonneg_shift_ge_identity : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  eval_empty_index_matrix : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  rank_additive_in_parameter : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  eval_label_shift_invariance : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  rank_block_diagonal_additive : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  rank_matrix_product_bound : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  eval_left_multiply_inequality : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  eval_block_matrix_superadditivity : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_at_bot_zero : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def admissible_lattice_structure_entropy_decomposition_determinant_3.shifted_tail {R : Type} [CommRing R] (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.o_in_C_unit ι⟩).1
structure admissible_lattice_structure_entropy_decomposition_determinant_3.chain_and_tails_property {R : Type} [CommRing R] (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.shifted_tail (-φ) ι) + N.rel (N.shifted_tail φ ι) A) atTop (𝓝 0)

structure admissible_lattice_structure_entropy_decomposition_determinant_3.matroid_isomorphism {R : Type} [CommRing R] (N N' : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.o_in_C_unit ι⟩ = ⟨_, N'.o_in_C_unit ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), surjective_pair_condition t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  inf_map_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.Q_preserved_under_inf_preimage t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.preimage_2 t
  sum_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.sum_submodule_mem A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.sum_submodule (e κ B).1

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

structure integer_matroid_realization where
  N : strict_complete_distance.{0} ℤ
  U : T → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure chain_matroid_realization where
  N : admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ
  to_witness : N.chain_and_tails_property
  U : T → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit
  mono : Monotone U
  h_shift_eq : ∀ φ, U (τ.sh (-φ) τ.o) = N.shifted_tail φ Unit
  gen : N.span_relation_cone_pairing_decomposition fun p : T × ℝ => U p.1 ⊔ N.shifted_tail p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.shifted_tail (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => U (l i)) ⊔ N.shifted_tail φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : ring_like_structure_on_relation
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  h_shift_eq : U τ.o = C.o
  shift_power_identity : ∀ ϑ l, U (τ.sh ϑ l) = C.power_2 (-ϑ) (U l)
  gen : C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_relation_cone_pairing_decomposition fun p : T × ℝ => C.shift_join p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (C.shift_join φ (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
