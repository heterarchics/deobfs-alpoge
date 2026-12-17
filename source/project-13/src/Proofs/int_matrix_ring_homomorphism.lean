module

public import Proofs.matrix_right_inverse
public import Proofs.empty_module_6

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace closed_sub_lattice_presentation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ μ ι' κ' : Type}

theorem map_preserves_integer_matrix (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℤ t = t := by ext; simp
theorem rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem map_preserves_zero_closed_sub_lattice_presentation : matrix_map_int_to_ring R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem map_preserves_negation (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (-t) = -matrix_map_int_to_ring R t := by ext; simp
theorem change_ring_map_index (f : κ → ι) : matrix_map_int_to_ring R (if_then_pick ℤ f) = if_then_pick R f := reindex_map_ring_hom (Int.castRingHom R) f
theorem map_mul_multiplicative_matrix_product_submodule_identities [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem int_to_ring_map_fromRows (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    matrix_map_int_to_ring R (fromRows s t) = fromRows (matrix_map_int_to_ring R s) (matrix_map_int_to_ring R t) := fromRows_map ..
theorem int_to_ring_map_fromCols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    matrix_map_int_to_ring R (fromCols s t) = fromCols (matrix_map_int_to_ring R s) (matrix_map_int_to_ring R t) := fromCols_map ..
theorem int_to_ring_map_fromBlocks (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    matrix_map_int_to_ring R (fromBlocks s 0 0 t) = fromBlocks (matrix_map_int_to_ring R s) 0 0 (matrix_map_int_to_ring R t) := by
  rw [matrix_map_int_to_ring, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem rational_matrix_scalar_integer [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrix_map_int_to_ring ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem kernel_of_from_rows (s : Matrix κ ι R) (t : Matrix μ ι R) :
    reindex_T (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = reindex_T s ⊥ ⊓ reindex_T t ⊥ :=
  sub_ext_iff_mem fun x => by simp [matrix_toLin_fromRows, funext_iff]

theorem matrix_span_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    matrix_image v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (sub_map_mono _ ((h i).trans (sub_pow_unit_eq_id V).ge)).trans (sub_pow_map_le _ V)

theorem from_cols_decomp (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (fromCols v v') (Sum.elim U U') = matrix_image v U ⊔ matrix_image v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [matrix_image, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem columnSpace_fromBlocks (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (fromBlocks v 0 0 v') (Sum.elim U U') = (matrix_image v U).Sub_sum (matrix_image v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.sub_map_one (Sub.Sub_sum _ _), e, sub_map_fromCols, matrix_image_map_mul, matrix_image_map_mul, ← from_cols_decomp, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem sub_as_columnSpace (U : κ → M.Sub Unit) : Sub.Sub_prod U = matrix_image (if_then_pick R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => if_then_pick R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [if_then_pick, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [matrix_image_eq_map, e, Sub.sub_map_one]

theorem kernel_map_fromRows_fromBlocks_identity (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.Sub_sum X' ⊓ reindex_T (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ reindex_T k ⊥).map p ⊓ (X' ⊓ reindex_T k' ⊥).map p' := by
  refine sub_ext_iff_mem fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [kernel_of_from_rows, mem_sub_map, mem_submodule_inf_iff, mem_sub_sup, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromBlocks, matrix_toLin_fromCols, mulVec_zero_2,
    matrix_toLin_neg_apply, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure presentation_data_closed_sub_lattice_presentation (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [h_lift_growth_bound : Fintype ρ]
  [h_fintype_kappa : Fintype κ]
  [h_fintype : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] presentation_data_closed_sub_lattice_presentation.h_lift_growth_bound presentation_data_closed_sub_lattice_presentation.h_fintype_kappa presentation_data_closed_sub_lattice_presentation.h_fintype

namespace presentation_data_closed_sub_lattice_presentation
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

def eval (d : presentation_data_closed_sub_lattice_presentation A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (matrix_image (matrix_map_int_to_ring R d.v) (fun i => U (d.a i)) ⊓ reindex_T (matrix_map_int_to_ring R d.k) ⊥).map (matrix_map_int_to_ring R d.p)

def gen (a : A) : presentation_data_closed_sub_lattice_presentation A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : presentation_data_closed_sub_lattice_presentation A ι) : presentation_data_closed_sub_lattice_presentation A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def combine_x (d d' : presentation_data_closed_sub_lattice_presentation A ι) : presentation_data_closed_sub_lattice_presentation A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem eval_gen_eq_U (a : A) : (gen a).eval U = U a := by
  change (matrix_image (matrix_map_int_to_ring R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ reindex_T (matrix_map_int_to_ring R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (matrix_map_int_to_ring R (1 : Matrix Unit Unit ℤ)) = U a
  rw [rank_one_eq_one, map_preserves_zero_closed_sub_lattice_presentation, sub_comap_zero, inf_top_eq, Sub.sub_map_one, matrix_image, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.sub_map_one _

theorem eval_map_determinant (t : Matrix κ ι ℤ) (d : presentation_data_closed_sub_lattice_presentation A ι) : (d.map t).eval U = (d.eval U).map (matrix_map_int_to_ring R t) := by
  rw [eval, eval, Sub.sub_map_map, ← map_mul_multiplicative_matrix_product_submodule_identities]; rfl

theorem eval_inf (d d' : presentation_data_closed_sub_lattice_presentation A ι) : (d.combine_x d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← kernel_map_fromRows_fromBlocks_identity, ← columnSpace_fromBlocks, ← e, ← int_to_ring_map_fromBlocks, ← int_to_ring_map_fromBlocks, ← map_preserves_negation,
    ← int_to_ring_map_fromCols, ← int_to_ring_map_fromRows, ← map_preserves_zero_closed_sub_lattice_presentation, ← int_to_ring_map_fromCols]
  rfl

theorem exists_divisor_eval_eq {M : matroid_structure_entropy_decomposition_determinant_2.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : sub_module_closure_inductive (Set.range U) ι S) : ∃ d : presentation_data_closed_sub_lattice_presentation A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.normal_form
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := rational_matrix_scalar_integer k
  obtain ⟨c', p', hc', rfl⟩ := rational_matrix_scalar_integer p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, if_then_pick ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [submodule_map_smul_matrix_eq hc', submodule_comap_smul_matrix_eq hc, sub_as_columnSpace, ← funext ha, ← change_ring_map_index (R := ℚ)]
  rfl

theorem rank_eval_formula {M : finite_strict_complete_distance.{u} R} (U : A → M.Sub Unit) (d : presentation_data_closed_sub_lattice_presentation A ι) : finite_strict_complete_distance.log_cubed_bound (M := M) (d.eval U) =
    finite_strict_complete_distance.log_cubed_bound (M := M) (matrix_image (matrix_map_int_to_ring R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      finite_strict_complete_distance.log_cubed_bound (M := M) (matrix_image (matrix_map_int_to_ring R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := matrix_image (matrix_map_int_to_ring R d.v) fun i => U (d.a i)
  have h₁ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring R d.k) X
  have h₂ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring R (fromRows d.k d.p)) X
  have h₃ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring R d.p) (X ⊓ reindex_T (matrix_map_int_to_ring R d.k) ⊥)
  rw [inf_assoc, ← kernel_of_from_rows, ← int_to_ring_map_fromRows] at h₃
  rw [map_mul_multiplicative_matrix_product_submodule_identities, map_mul_multiplicative_matrix_product_submodule_identities, ← matrix_image_map_mul, ← matrix_image_map_mul, eval]
  linarith
end presentation_data_closed_sub_lattice_presentation

end closed_sub_lattice_presentation
end entropy_decomposition_determinant
