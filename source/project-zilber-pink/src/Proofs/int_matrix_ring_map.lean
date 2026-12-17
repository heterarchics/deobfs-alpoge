module
public import Proofs.matrix_right_invertibility
public import Proofs.empty_module_7

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace closed_sub_lattice_presentation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
universe u

private theorem sum_elim_zero_iff_submodule_constructions {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ ι' κ' : Type}

theorem id_matrix (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℤ t = t := by ext; simp
theorem rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem map_preserves_zero_closed_sub_lattice_presentation : matrix_map_int_to_ring R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem map_neg_closed_sub_lattice_presentation (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (-t) = -matrix_map_int_to_ring R t := Matrix.map_neg _ Int.cast_neg t
theorem change_ring_map_index (f : κ → ι) : matrix_map_int_to_ring R (ite_choice ℤ f) = ite_choice R f := diagonal_matrix_map (Int.castRingHom R) f
theorem map_matrix_mul_is_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (s * t) =
    matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem map_fromRows (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    matrix_map_int_to_ring R (fromRows s t) = fromRows (matrix_map_int_to_ring R s) (matrix_map_int_to_ring R t) := by ext (i | i) j <;> rfl
theorem map_fromCols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    matrix_map_int_to_ring R (fromCols s t) = fromCols (matrix_map_int_to_ring R s) (matrix_map_int_to_ring R t) := by ext i (j | j) <;> rfl
theorem map_fromBlocks (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    matrix_map_int_to_ring R (fromBlocks s 0 0 t) = fromBlocks (matrix_map_int_to_ring R s) 0 0 (matrix_map_int_to_ring R t) := by
  ext (i | i) (j | j) <;> simp
theorem rational_matrix_is_unit_scalar_integer [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrix_map_int_to_ring ℚ t' := by
  let D := ∏ k, ∏ i, (t k i).den
  have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <| Finset.prod_ne_zero_iff.2 fun k _ =>
    Finset.prod_ne_zero_iff.2 fun i _ => (t k i).den_ne_zero
  have key : ∀ q : ℚ, q.den ∣ D → ((q.num * (D / q.den : ℕ) : ℤ) : ℚ) = q * D := by
    rintro q ⟨e, he⟩
    rw [he, Nat.mul_div_cancel_left _ q.den_pos]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  refine ⟨(D : ℚ)⁻¹, Matrix.of fun k i => (t k i).num * (D / (t k i).den : ℕ),
      (inv_ne_zero hD).isUnit, ?_⟩
  ext k i
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [key _ ((Finset.dvd_prod_of_mem (fun i => (t k i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ i, (t k i).den) (Finset.mem_univ k)))]
  field_simp

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem fromRows_bot_inter (s : Matrix κ ι R) (t : Matrix μ ι R) :
    preimage_2 (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = preimage_2 s ⊥ ⊓ preimage_2 t ⊥ :=
  Sub.sub_ext_submodule_lattice_operations fun x => by simp only [Sub.submodule_inf_membership, Sub.mem_preimage_iff_x, Sub.mem_bot_iff_x, matrix_toLin_fromRows,
      sum_elim_zero_iff_submodule_constructions]

theorem matrix_sub_le_pow (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    matrix_image v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := Sub.pow_map_le_pow_interval_module_maps (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [Sub.sub_pow_unit_eq_id] at this
  exact this.trans fun _ hx => Sub.mem_sub_pow.2 fun j => h i (Sub.mem_sub_pow.1 hx j)

theorem from_cols_span_eq_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (fromCols v v') (Sum.elim U U') = matrix_image v U ⊔ matrix_image v' U' := by
  simp only [Sub.matrix_image]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem column_span_from_blocks (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrix_image (fromBlocks v 0 0 v') (Sum.elim U U') = (matrix_image v U).sum_submodule (matrix_image v' U') := by
  classical
  have hl : matrix_image (fromRows v (0 : Matrix ι' κ R)) U =
      (matrix_image v U).map (fromRows (1 : Matrix ι ι R) 0) := by
    rw [Sub.sub_map_composition, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hr : matrix_image (fromRows (0 : Matrix ι κ' R) v') U' =
      (matrix_image v' U').map (fromRows (0 : Matrix ι ι' R) 1) := by
    rw [Sub.sub_map_composition, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [← fromCols_fromRows_eq_fromBlocks, from_cols_span_eq_sup, hl, hr, ← Sub.sub_map_fromCols_eq_sup,
    fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.map_one_eq_self]

theorem sub_prod_snd_eq_column_span (U : κ → M.Sub Unit) : Sub.iInf_mem_x U = matrix_image (ite_choice R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => ite_choice R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [ite_choice, one_apply, eq_comm]
  rw [Sub.sub_as_map_composition, e, Sub.map_one_eq_self]

theorem block_kernel_intersection_map (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.sum_submodule X' ⊓ preimage_2 (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ preimage_2 k ⊥).map p ⊓ (X' ⊓ preimage_2 k' ⊥).map p' := Sub.sub_ext_submodule_lattice_operations fun y => by
  simp only [Sub.mem_map_iff_exists, Sub.submodule_inf_membership, Sub.mem_sub_sup, Sub.mem_preimage_iff_x, Sub.mem_bot_iff_x, matrix_toLin_fromRows,
      block_diag_matrix_vec,
    matrix_vec_mul_fromCols, graded_map_preserves_zero, action_neg_invariant, add_zero, zero_add, sum_elim_zero_iff_submodule_constructions, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
end Calculus

structure presentation_data_closed_sub_lattice_presentation (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [h_lift_growth_bound : Fintype ρ]
  [h_fintype_kappa : Fintype κ]
  [h_fintype_2 : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] presentation_data_closed_sub_lattice_presentation.h_lift_growth_bound presentation_data_closed_sub_lattice_presentation.h_fintype_kappa presentation_data_closed_sub_lattice_presentation.h_fintype_2

namespace presentation_data_closed_sub_lattice_presentation
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

def eval (d : presentation_data_closed_sub_lattice_presentation A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (matrix_image (matrix_map_int_to_ring R d.v) (fun i => U (d.a i)) ⊓ preimage_2 (matrix_map_int_to_ring R d.k) ⊥).map (matrix_map_int_to_ring R d.p)

def gen (a : A) : presentation_data_closed_sub_lattice_presentation A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : presentation_data_closed_sub_lattice_presentation A ι) : presentation_data_closed_sub_lattice_presentation A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def good_map_inter (d d' : presentation_data_closed_sub_lattice_presentation A ι) : presentation_data_closed_sub_lattice_presentation A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem gen_eval_eq_U (a : A) : (gen a).eval U = U a := by
  have h0 : preimage_2 (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (matrix_map_int_to_ring R (1 : Matrix Unit Unit ℤ))
      (matrix_image (matrix_map_int_to_ring R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ preimage_2 (matrix_map_int_to_ring R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, rank_one_eq_one, map_preserves_zero_closed_sub_lattice_presentation, h0, inf_top_eq, Sub.map_one_eq_self]
  simp only [Sub.matrix_image, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, Sub.map_one_eq_self]

theorem divisibility_map_eval_commutes (t : Matrix κ ι ℤ) (d : presentation_data_closed_sub_lattice_presentation A ι) :
    (d.map t).eval U = (d.eval U).map (matrix_map_int_to_ring R t) := by
  unfold eval
  rw [Sub.sub_map_map_comp, ← map_matrix_mul_is_mul]
  rfl

theorem eval_inf (d d' : presentation_data_closed_sub_lattice_presentation A ι) : (d.good_map_inter d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (matrix_map_int_to_ring R (fromCols d.p 0)) (matrix_image (matrix_map_int_to_ring R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ preimage_2 (matrix_map_int_to_ring R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, map_fromCols, map_fromBlocks, map_fromRows, map_fromBlocks, map_fromCols,
      map_neg_closed_sub_lattice_presentation, map_preserves_zero_closed_sub_lattice_presentation,
    column_span_from_blocks, block_kernel_intersection_map]
  rfl

theorem exists_divisibility_representing_submodule {M : matroid_structure_entropy_decomposition_determinant_4.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : sub_module_closure_inductive (Set.range U) ι S) : ∃ d : presentation_data_closed_sub_lattice_presentation A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (matroid_structure_entropy_decomposition_determinant_4.range_eval_iff_submodule U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.normal_form_exists
  obtain ⟨c, k', hc, rfl⟩ := rational_matrix_is_unit_scalar_integer k
  obtain ⟨c', p', hc', rfl⟩ := rational_matrix_is_unit_scalar_integer p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, ite_choice ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, Sub.map_smul_eq_map hc', Sub.comap_smul_eq_comap hc]
  show Sub.map _ (matrix_image (matrix_map_int_to_ring ℚ (ite_choice ℤ Prod.snd)) (fun j => U ((a j).elim a₀ id)) ⊓ _) = _
  rw [change_ring_map_index, ← sub_prod_snd_eq_column_span, e]

theorem divisibility_length_formula {M : finite_strict_complete_distance.{u} R} (U : A → M.Sub Unit) (d : presentation_data_closed_sub_lattice_presentation A ι) : finite_strict_complete_distance.theta_log_map (M := M) (d.eval U) =
    finite_strict_complete_distance.theta_log_map (M := M) (matrix_image (matrix_map_int_to_ring R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      finite_strict_complete_distance.theta_log_map (M := M) (matrix_image (matrix_map_int_to_ring R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, map_matrix_mul_is_mul, map_matrix_mul_is_mul, map_fromRows, ← Sub.sub_map_composition, ← Sub.sub_map_composition]
  have h1 := finite_strict_complete_distance.rank_map_decomposition (M := M) (matrix_map_int_to_ring R d.p) ((matrix_image (matrix_map_int_to_ring R d.v) fun i => U (d.a i)) ⊓ preimage_2 (matrix_map_int_to_ring R d.k) ⊥)
  have h2 := finite_strict_complete_distance.rank_map_decomposition (M := M) (matrix_map_int_to_ring R d.k) (matrix_image (matrix_map_int_to_ring R d.v) fun i => U (d.a i))
  have h3 := finite_strict_complete_distance.rank_map_decomposition (M := M) (fromRows (matrix_map_int_to_ring R d.k) (matrix_map_int_to_ring R d.p)) (matrix_image (matrix_map_int_to_ring R d.v) fun i => U (d.a i))
  rw [fromRows_bot_inter, ← inf_assoc] at h3
  linarith
end presentation_data_closed_sub_lattice_presentation

end closed_sub_lattice_presentation
end entropy_decomposition_determinant
