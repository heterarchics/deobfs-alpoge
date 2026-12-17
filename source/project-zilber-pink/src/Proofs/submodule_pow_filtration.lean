module
public import Proofs.matroid_realization_struct
public import Proofs.submodule_relation_properties
public import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.coeff_ratio_eq
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

theorem unit_submodule_pow_eq_sup (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun j _ => by
    simpa only [sub_pow_unit_eq_id] using pow_map_le_pow_interval_module_maps (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j).transpose U)
  have h : U.pow ι ≤ Finset.univ.inf fun j : ι => U.preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j) :=
    fun x hx => submodule_inf_mem_iff_submodule_lattice_operations_4.2 fun j _ => sub_map_pi_iff.2 (mem_sub_pow.1 hx j)
  exact h.trans (inf_preimage_le_of_partition _ _ (sum_singleton_indicator_eq_one R ι) fun j =>
    Finset.le_sup (f := fun j : ι => U.map (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j).transpose) (Finset.mem_univ j))

theorem coproduct_map_sup [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.sum_submodule B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← sub_map_fromCols_eq_sup, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.map_one_eq_self]

theorem from_cols_span_eq_sup (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrix_image (Matrix.fromCols v v') U = matrix_image v (fun i => U (.inl i)) ⊔ matrix_image v' fun i => U (.inr i) := by
  delta Sub.matrix_image
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem equiv_preserves_matrix_sup_join (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (matrix_image v fun i => U i ⊔ V i) = matrix_image v U ⊔ matrix_image v V := by
  delta Sub.matrix_image
  simp only [vec_single_of_vanishing, Sub.l_modular_identity]
  exact Finset.sup_sup (f := fun i => (U i).map (Matrix.of fun j (_ : Unit) => v j i))
    (g := fun i => (V i).map (Matrix.of fun j (_ : Unit) => v j i))

theorem sub_vector_le_pow (v : ι → R) (U : M.Sub Unit) : U.vec_single_of_vanishing v ≤ U.pow ι := by
  have h := pow_map_le_pow_interval_module_maps (Matrix.of fun i (_ : Unit) => v i) U
  rwa [sub_pow_unit_eq_id] at h

omit [Fintype ι] in
theorem right_invertible_iff_exists_right_inverse_filtration_submodule_transfer [DecidableEq ι] {v : Matrix ι κ R} : surjective_pair_condition v ↔ ∃ s : Matrix κ ι R, v * s = 1 :=
  exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => by rw [h, Matrix.one_apply]; congr,
    fun h j j' => by rw [h, Matrix.one_apply]; congr⟩

theorem is_unit_from_cols_identity [DecidableEq ι] (t : Matrix ι κ R) : surjective_pair_condition (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  right_invertible_iff_exists_right_inverse_filtration_submodule_transfer.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R}

theorem rel_C_L_finite (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite A B

private theorem rel_nonneg_filtration_submodule_transfer (A B : N.L ι) : 0 ≤ valued_lattice.rel A B :=
  sub_nonneg.2 (valued_lattice.strict.monotone inf_le_left)

theorem rel_toReal_eq_rel (A B : N.L ι) : (N.rel A.1 B.1).toReal = valued_lattice.rel A B := by
  rw [admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel, ENNReal.toReal_ofReal (rel_nonneg_filtration_submodule_transfer A B)]

theorem ofReal_symmetric_rel_sum (A B : N.L ι) : ENNReal.ofReal (valued_lattice.D1_lt_d A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel, admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel, ← ENNReal.ofReal_add (rel_nonneg_filtration_submodule_transfer A B) (rel_nonneg_filtration_submodule_transfer B A)]
  congr 1
  have := valued_lattice.val_add_modular A B
  simp only [valued_lattice.D1_lt_d, valued_lattice.rel, inf_comm B A]
  linarith

theorem existence_of_phi_good_function_structure (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := N.complete.existence_of_phi_good_function_structure (fun n => (a n).1) fun ε hε => (h ε hε).imp
    fun _ hk m hm n hn => (le_self_add).trans (hk m hm n hn).le
  exact ⟨⟨B, N.closed _ B (fun n => (a n).2) hB⟩, hB⟩

theorem exists_inf_of_dense_pair {a : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := N.complete.down a anti (ne_top_of_le_ne_top (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite ⟨a 0, ha 0⟩ c)
    (iSup_le fun n => N.rel_antitone_right_submodule_relation_properties _ (hc n)))
  exact ⟨B, N.closed a B ha (by simpa only [h0, add_zero] using hB), fun n => N.strict (h0 n), hB⟩

theorem shift_zero_eq_id_lattice_rank_shift_3 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, zero_add])

def shifted_element (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.o_in_C_unit ι⟩

@[simp] theorem shifted_element_val (φ : ℝ) : (shifted_element N φ ι).1 = N.shifted_tail φ ι := rfl

theorem mem_L (φ : ℝ) : N.shifted_tail φ ι ∈ N.L ι := (shifted_element N φ ι).2

theorem shift_zero_eq_o : N.shifted_tail 0 ι = N.o.pow ι := by
  delta admissible_lattice_structure_entropy_decomposition_determinant_3.shifted_tail
  rw [neg_zero, shift_zero_eq_id_lattice_rank_shift_3]

theorem shift_of_shift (s φ : ℝ) : N.shift s ι (shifted_element N φ ι) = shifted_element N (φ - s) ι := by
  rw [shifted_element, shifted_element, ← N.shift_add, show s + -φ = -(φ - s) by ring]

theorem shift_antitone_filtration_submodule_transfer : Antitone fun φ => N.shifted_tail φ ι := fun φ φ' h => by
  have e : N.shift (-φ) ι ⟨_, N.o_in_C_unit ι⟩ = N.shift (-φ') ι (N.shift (φ' - φ) ι ⟨_, N.o_in_C_unit ι⟩) := by
    rw [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring]
  show (N.shift (-φ') ι ⟨_, N.o_in_C_unit ι⟩).1 ≤ (N.shift (-φ) ι ⟨_, N.o_in_C_unit ι⟩).1
  rw [e]
  exact (N.shift (-φ') ι).monotone (N.shift_bound _ ι (sub_nonneg.2 h)).1

theorem shift_map_le (t : Matrix κ ι R) (φ : ℝ) : (N.shifted_tail φ ι).map t ≤ N.shifted_tail φ κ := by
  have h := N.shift_commutes_with_ring_map (-φ) t ⟨_, N.o_in_C_unit ι⟩ ⟨_, N.o_in_C_unit κ⟩
  simp only [sup_eq_right.2 (pow_map_le_pow_interval_module_maps t N.o)] at h
  delta admissible_lattice_structure_entropy_decomposition_determinant_3.shifted_tail
  rw [h]
  exact le_sup_left

theorem shift_pow_unit_eq (φ : ℝ) : (N.shifted_tail φ Unit).pow ι = N.shifted_tail φ ι := by
  refine le_antisymm ?_ fun x hx => mem_sub_pow.2 fun j => ?_
  · rw [unit_submodule_pow_eq_sup]
    exact Finset.sup_le fun j _ => shift_map_le _ φ
  · have := shift_map_le (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j) φ ⟨x, hx, rfl⟩
    rwa [indicator_matrix_mulVec] at this

theorem shift_sup_decomposition_filtration_submodule_transfer_3 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shifted_element N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shifted_tail (φ - s) ι := by
  rw [(N.shift s ι).map_sup, Sublattice.coe_sup, shift_of_shift, shifted_element_val]

end entropy_decomposition_determinant.coeff_ratio_eq
