import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.power_subgroup_lift
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem pow_rho_is_block_diagonal_profinite_integer_matrix_evaluation (L : complex_torus_lattice.graded_system Γ ι) (s : Γ) : (L.pow ι).ρ s = blockDiagonal fun _ => L.ρ s := rfl
theorem pow_j_is_block_diagonal_profinite_integer_matrix_evaluation (L : complex_torus_lattice.graded_system Γ ι) : (L.pow ι).j = blockDiagonal fun _ => L.j := rfl

def ev (n : ℕ+) : complex_torus_lattice.modular_family_torsion →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp complex_torus_lattice.modular_family_torsion.subtype

theorem eval_map_matrix (n : ℕ+) {κ μ : Type} (u : Matrix κ μ complex_torus_lattice.modular_family_torsion) : complex_torus_lattice.decode_index n u = u.map (ev n) := rfl

theorem mod_reduction_mul (n : ℕ+) (a b : Matrix ι ι complex_torus_lattice.modular_family_torsion) : complex_torus_lattice.decode_index n (a * b) = complex_torus_lattice.decode_index n a * complex_torus_lattice.decode_index n b := by
  rw [eval_map_matrix, eval_map_matrix, eval_map_matrix, Matrix.map_mul]

theorem eval_preserves_one (n : ℕ+) : complex_torus_lattice.decode_index n (1 : Matrix ι ι complex_torus_lattice.modular_family_torsion) = 1 := by
  rw [eval_map_matrix, Matrix.map_one _ (map_zero _) (map_one _)]

theorem eval_commutes_block_diagonal (n : ℕ+) (a : Matrix ι ι complex_torus_lattice.modular_family_torsion) :
    complex_torus_lattice.decode_index n (blockDiagonal fun _ : ι => a) = blockDiagonal fun _ : ι => complex_torus_lattice.decode_index n a := by
  rw [eval_map_matrix, eval_map_matrix, blockDiagonal_map _ _ (map_zero _)]

section
variable {R : Type} [Ring R]

theorem submatrix_mul_block_diagonal_right (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (A * blockDiagonal fun _ : ι => D).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      A.submatrix (fun i => (i, k)) (fun i => (i, k')) * D := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem submatrix_block_diagonal_mul_left (A : Matrix (ι × ι) (ι × ι) R) (D : Matrix ι ι R) (k k' : ι) :
    (blockDiagonal (fun _ : ι => D) * A).submatrix (fun i => (i, k)) (fun i => (i, k')) =
      D * A.submatrix (fun i => (i, k)) (fun i => (i, k')) := by
  ext i i'
  simp [mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]
end

theorem submatrix_of_hom_power_in_hom (L : complex_torus_lattice.graded_system Γ ι) {u : Matrix (ι × ι) (ι × ι) ℤ}
    (hu : u ∈ complex_torus_lattice.Hom (L.pow ι) (L.pow ι) ⊤) (k k' : ι) :
    u.submatrix (fun i => (i, k)) (fun i => (i, k')) ∈ complex_torus_lattice.Hom L L ⊤ := by
  have hu' : _ ∧ _ := hu
  refine (show _ ∧ _ from ⟨?_, fun s _ => ?_⟩)
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k'))) hu'.1
    simp only [pow_j_is_block_diagonal_profinite_integer_matrix_evaluation, submatrix_mul_block_diagonal_right, submatrix_block_diagonal_mul_left] at h
    exact h
  · have h := congrArg (fun A => A.submatrix (fun i : ι => (i, k)) (fun i : ι => (i, k')))
      (hu'.2 s trivial)
    simp only [pow_rho_is_block_diagonal_profinite_integer_matrix_evaluation, submatrix_mul_block_diagonal_right, submatrix_block_diagonal_mul_left] at h
    exact h

theorem independent_family_Z (L : complex_torus_lattice.graded_system Γ ι) (n : ℕ+) (φ : Matrix ι ι (ZMod n))
    (hφ : ∀ u ∈ complex_torus_lattice.Hom L L ⊤, φ * complex_torus_lattice.integer_matrix_cocycle (ZMod n) u = complex_torus_lattice.integer_matrix_cocycle (ZMod n) u * φ)
    {u : Matrix (ι × ι) (ι × ι) ℤ} (hu : u ∈ complex_torus_lattice.Hom (L.pow ι) (L.pow ι) ⊤) :
    blockDiagonal (fun _ : ι => φ) * complex_torus_lattice.integer_matrix_cocycle (ZMod n) u =
      complex_torus_lattice.integer_matrix_cocycle (ZMod n) u * blockDiagonal (fun _ : ι => φ) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun (hφ _ (submatrix_of_hom_power_in_hom L hu k k')) i) i'
  have e1 := congrFun (congrFun (submatrix_block_diagonal_mul_left (complex_torus_lattice.integer_matrix_cocycle (ZMod n) u) φ k k') i) i'
  have e2 := congrFun (congrFun (submatrix_mul_block_diagonal_right (complex_torus_lattice.integer_matrix_cocycle (ZMod n) u) φ k k') i) i'
  simp only [submatrix_apply] at e1 e2
  rw [e1, e2]
  exact h

def value_group_invariant_under_reindexing (n : ℕ+) : (ι × ι → ZMod n) →+ Matrix ι ι (ZMod n) where
  toFun p := Matrix.of fun i k => p (i, k)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pair_to_matrix_apply (n : ℕ+) (p : ι × ι → ZMod n) (i k : ι) : value_group_invariant_under_reindexing n p i k = p (i, k) := rfl

theorem pair_to_matrix_block_diagonal_mul_vec (n : ℕ+) (D : Matrix ι ι (ZMod n)) (p : ι × ι → ZMod n) :
    value_group_invariant_under_reindexing n (blockDiagonal (fun _ : ι => D) *ᵥ p) = D * value_group_invariant_under_reindexing n p := by
  ext i k
  simp [pair_to_matrix_apply, mulVec, dotProduct, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

theorem piecewise_formula (n : ℕ+) (x : Matrix ι ι (ZMod n)) : -x = ((n : ℕ) - 1) • x := by
  have h : (n : ℕ) • x = 0 := by ext i j; simp
  rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n.ne_zero), h]

theorem matrix_mul_list_sum_distributes (n : ℕ+) (a : Matrix ι ι (ZMod n)) (f : Γ → Matrix ι ι (ZMod n)) (l : List Γ) :
    a * (l.map f).sum = (l.map fun s => a * f s).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

def S (L : complex_torus_lattice.graded_system Γ ι) (n : ℕ+) : AddSubgroup (ι × ι → ZMod n) where
  carrier := {p | ∃ l : List Γ, value_group_invariant_under_reindexing n p = (l.map fun s => complex_torus_lattice.decode_index n (L.ρ s)).sum}
  zero_mem' := ⟨[], by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l ++ l', by simp [map_add, hl, hl']⟩
  neg_mem' := by
    rintro a ⟨l, hl⟩
    refine ⟨(List.replicate ((n : ℕ) - 1) l).flatten, ?_⟩
    rw [map_neg, hl, piecewise_formula]
    simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

theorem stab_u (L : complex_torus_lattice.graded_system Γ ι) (n : ℕ+) : complex_torus_lattice.Stab (L.pow ι) n (S L n) := by
  rintro t p ⟨l, hl⟩
  refine ⟨l.map (t * ·), ?_⟩
  rw [pow_rho_is_block_diagonal_profinite_integer_matrix_evaluation, eval_commutes_block_diagonal, pair_to_matrix_block_diagonal_mul_vec, hl, matrix_mul_list_sum_distributes, List.map_map]
  simp [Function.comp_def, map_mul, mod_reduction_mul]

theorem from_avg (L : complex_torus_lattice.graded_system Γ ι) (X : ℕ) (h : complex_torus_lattice.Sub (L.pow ι) X) : complex_torus_lattice.structure_dominance_transitive_closure L X := by
  intro n
  obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := h n (S L n) (stab_u L n)
  refine ⟨N, hN, hNX, fun φ hφ => ?_⟩
  let v : ι × ι → ZMod n := fun p => (1 : Matrix ι ι (ZMod n)) p.1 p.2
  have hv1 : value_group_invariant_under_reindexing n v = 1 := by ext i k; rfl
  have ratio_le_sum_cross : v ∈ S L n := ⟨[1], by rw [hv1]; simp [eval_preserves_one]⟩
  obtain ⟨q, hq⟩ := h2 v ratio_le_sum_cross
  have hc := independent_family_Z L n φ hφ hu
  have key : N • (blockDiagonal (fun _ : ι => φ) *ᵥ v) ∈ S L n := by
    rw [← mulVec_smul, ← hq, mulVec_mulVec, hc, ← mulVec_mulVec]
    exact h1 _
  obtain ⟨l, hl⟩ := key
  refine ⟨l, ?_⟩
  rw [← hl, map_nsmul, pair_to_matrix_block_diagonal_mul_vec, hv1, mul_one]

end complex_torus_lattice.P.power_subgroup_lift

theorem complex_torus_lattice.P.mapped_sub : complex_torus_lattice.power_subgroup_lift := by
  intro Γ ι _ _ _ L X h
  exact complex_torus_lattice.P.power_subgroup_lift.from_avg L X h
