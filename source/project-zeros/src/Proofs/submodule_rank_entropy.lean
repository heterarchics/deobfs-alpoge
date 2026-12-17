module
public import Proofs.submodule_matrix_rank_properties

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def sub_mod_rank (A : M.Sub ι) : ℝ := is_pow_of_succ (⊤ : M.Sub ι) - is_pow_of_succ A

theorem rank_antitone {A B : M.Sub ι} (h : A ≤ B) : sub_mod_rank B ≤ sub_mod_rank A :=
  sub_le_sub_left (finite_strict_complete_distance.val_strictMono_x.monotone h) _

theorem rank_kernel_formula (t : Matrix κ ι K) (B : M.Sub κ) :
    sub_mod_rank (M := M) (B.preimage_2 t) = sub_mod_rank B - sub_mod_rank (M := M) (map t ⊤ ⊔ B) := by
  have h := congrArg ENNReal.toReal (M.rel_map t ⊤ B)
  rw [finite_strict_complete_distance.rel_toReal_eq_rel, finite_strict_complete_distance.rel_toReal_eq_rel] at h
  simp only [valued_lattice.rel, val_unfold, inf_of_le_right (le_sup_right : B ≤ map t ⊤ ⊔ B), top_inf_eq] at h
  simp only [sub_mod_rank]
  linarith

private theorem rank_map_le_projective_line_submodule_rank (J : Matrix κ' κ K) (curry_factorizes_through_a : map J (⊤ : M.Sub κ) = ⊤) (C : M.Sub κ) :
    sub_mod_rank (C.map J) ≤ sub_mod_rank C := by
  have h1 := finite_strict_complete_distance.rank_map_decomposition J (⊤ : M.Sub κ)
  have h2 := finite_strict_complete_distance.rank_map_decomposition J C
  have h3 := finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 J (⊥ : M.Sub κ')) (le_top (a := C)))
  rw [curry_factorizes_through_a] at h1
  simp only [sub_mod_rank]
  linarith

theorem rank_difference_inequality {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (curry_factorizes_through_a : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    sub_mod_rank B' - sub_mod_rank (M := M) (B'.preimage_2 t') ≤ sub_mod_rank B - sub_mod_rank (M := M) (B.preimage_2 t) := by
  have hC : map J (map t ⊤ ⊔ B) ≤ map t' ⊤ ⊔ B' := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
    exact sup_le_sup ht hB
  have := (rank_antitone hC).trans (rank_map_le_projective_line_submodule_rank J curry_factorizes_through_a _)
  rw [rank_kernel_formula t B, rank_kernel_formula t' B']
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem rank_of_bijective_dependent_sum (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    sub_mod_rank (cocycle_rotation_degree_bounds.indexed_comap_iInf f A) = ∑ j, sub_mod_rank (A j) := by
  have htop : cocycle_rotation_degree_bounds.indexed_comap_iInf f (fun j => (⊤ : M.Sub (τ j))) = ⊤ := by
    simp only [cocycle_rotation_degree_bounds.indexed_comap_iInf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, iInf_top]
  have h := cocycle_rotation_degree_bounds.rank_lift_eq_sum hf fun j => (⊤ : M.Sub (τ j))
  rw [htop] at h
  simp only [sub_mod_rank, Finset.sum_sub_distrib, h, cocycle_rotation_degree_bounds.rank_lift_eq_sum hf A]

theorem rank_of_pi_submodule (A : J → M.Sub ι) : sub_mod_rank (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) = ∑ j, sub_mod_rank (A j) := by
  simp only [sub_mod_rank, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank, Finset.sum_sub_distrib, finite_strict_complete_distance.rank_top_formula, Fintype.card_prod, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring
end Blocks

theorem entropy_sum_le_global_entropy {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, sub_mod_rank (B x v) - sub_mod_rank (⨅ v, B x v)) ≤ ∑ l, sub_mod_rank (E l) - sub_mod_rank (⨅ l, E l) := by
  classical
  let J' : Matrix ((τ × V) × X) (ι × L) K :=
    Matrix.of fun q p => if p.2 = ℓ q.2 q.1.2 then J q.2 q.1.1 p.1 else 0
  let S' : Matrix (ι × L) ((τ × V) × X) K :=
    Matrix.of fun p q => if p.2 = ℓ q.2 q.1.2 then S q.2 p.1 q.1.1 else 0
  have hJ' : ∀ z s v x,
      base_tag_true M.W J' z ((s, v), x) = base_tag_true M.W (J x) (fun i => z (i, ℓ x v)) s := by
    intro z s v x
    simp only [mulVec_apply_x, J', Matrix.of_apply, Fintype.sum_prod_type, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h_smooth_perturbation : J' * S' = 1 := by
    ext ⟨⟨s, v⟩, x⟩ ⟨⟨s', v'⟩, x'⟩
    simp only [J', S', Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Matrix.mul_apply, hS, Matrix.one_apply]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true, (hℓ x).eq_iff, Matrix.one_apply, Prod.mk.injEq, and_true]
      split_ifs <;> simp_all
    · simp [hx]
  have curry_factorizes_through_a : map J' (⊤ : M.Sub (ι × L)) = ⊤ :=
    top_unique (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun y _ => ⟨base_tag_true M.W S' y, trivial, by rw [matrix_to_linear_map_mul_apply, h_smooth_perturbation, matrix_vec_mul_one]⟩)
  have ht : map J' (map (ite_choice K Prod.fst) (⊤ : M.Sub ι)) ≤ map (ite_choice K fun q : (τ × V) × X => (q.1.1, q.2)) ⊤ := by
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    refine ⟨fun p => base_tag_true M.W (J p.2) w p.1, trivial, funext fun ⟨⟨s, v⟩, x⟩ => ?_⟩
    simp only [reindex_map_apply_eq_comp, hJ', Function.comp_apply]
  have hB' : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x E).map J' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun x => matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (B x) := by
    rintro _ ⟨z, hz, rfl⟩
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun x => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun v => ?_
    have := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (hB x v) ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hz (ℓ x v), rfl⟩
    simpa only [hJ'] using this
  have h1 : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x E).preimage_2 (ite_choice K Prod.fst) = ⨅ l, E l := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun z => by
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, cocycle_rotation_degree_bounds.mem_iinf_iff, Function.comp_apply]
  have h2 : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun x => matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (B x)).preimage_2 (ite_choice K fun q : (τ × V) × X => (q.1.1, q.2)) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun x => ⨅ v, B x v := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun z => by
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, cocycle_rotation_degree_bounds.mem_iinf_iff, Function.comp_apply]
  have key := rank_difference_inequality curry_factorizes_through_a ht hB'
  rw [h1, h2] at key
  simp only [rank_of_pi_submodule] at key
  rw [Finset.sum_sub_distrib]
  linarith

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
