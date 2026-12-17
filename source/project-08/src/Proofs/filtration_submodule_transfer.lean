module

public import Proofs.matroid_realization_struct
public import Proofs.submodule_rel_tendsto
public import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.filtration_submodule_transfer
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

theorem pow_eq_sup_of_map (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (indicator_matrix_entropy_decomposition_determinant_2 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => sub_comap_pi_mem_iff.2 (mem_sub_pow.1 hx j))
    (sub_iInf_le_of_partition _ _ (indicator_matrix_singleton_partition R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (indicator_matrix_entropy_decomposition_determinant_2 R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [sub_pow_unit_eq_id] using sub_pow_map_le (indicator_matrix_entropy_decomposition_determinant_2 R fun _ : Unit => j).transpose U

theorem coproduct_map_sup [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.Sub_sum B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← sub_map_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.sub_map_one]

theorem from_cols_decomp (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrix_image (Matrix.fromCols v v') U = matrix_image v (fun i => U (.inl i)) ⊔ matrix_image v' fun i => U (.inr i) := by
  classical
  simp only [matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_sup_x (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (matrix_image v fun i => U i ⊔ V i) = matrix_image v U ⊔ matrix_image v V := by
  simp only [matrix_image, Sub_scaled, Sub.map_sup_2]
  exact Finset.sup_sup

theorem valuation_le_pow_mixed_sub_approximation_convergence (v : ι → R) (U : M.Sub Unit) : U.Sub_scaled v ≤ U.pow ι := by
  have h := sub_pow_map_le (Matrix.of fun i (_ : Unit) => v i) U
  rwa [sub_pow_unit_eq_id] at h

omit [Fintype ι] in
theorem iff_right_inverse [DecidableEq ι] {v : Matrix ι κ R} : surjective_pair_condition v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem is_unit_from_cols_identity [DecidableEq ι] (t : Matrix ι κ R) : surjective_pair_condition (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  iff_right_inverse.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : norm_structure_entropy_decomposition_determinant.{u} R}

theorem rank_relation_finite (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)

theorem rel_toReal (A B : N.L ι) : (N.rel A.1 B.1).toReal = valued_lattice.rel A B := by
  let O : N.L ι := ⟨_, N.T_o_in_C_unit ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf_eq_rel C.1, ← N.rel_inf_eq_rel A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf_eq_rel O.1 C.1, ← N.rel_inf_eq_rel O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (rank_relation_finite _ _) (rank_relation_finite _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (rank_relation_finite _ _) (rank_relation_finite _ _)] at h₁'
  rw [← N.rel_inf_eq_rel]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem rel_symmetrized_eq_sum (A B : N.L ι) : ENNReal.ofReal (valued_lattice.join_meet_val_diff A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [valued_lattice.symmetric_rel_decomposition, ← rel_toReal, ← rel_toReal, ← ENNReal.toReal_add (rank_relation_finite _ _) (rank_relation_finite _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨rank_relation_finite _ _, rank_relation_finite _ _⟩)]

theorem full_limit_construction (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := valued_lattice.full_limit_construction a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (rel_symmetrized_eq_sum (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [rel_symmetrized_eq_sum, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem exists_upper_inf {a : ℕ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (rank_relation_finite ⟨_, ha 0⟩ c) (iSup_le fun n => N.rel_antimono_right _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem shift_zero_is_id (A : N.L ι) : N.shift 0 ι A = A := shifted_valued_lattice.shift_zero_is_id A

def shifted_element (N : norm_structure_entropy_decomposition_determinant.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.T_o_in_C_unit ι⟩

@[simp] theorem shifted_element_val (φ : ℝ) : (shifted_element N φ ι).1 = N.shifted_tail φ ι := rfl

theorem mem_L (φ : ℝ) : N.shifted_tail φ ι ∈ N.L ι := (shifted_element N φ ι).2

theorem zero_eq_pow : N.shifted_tail 0 ι = N.o.pow ι := by rw [norm_structure_entropy_decomposition_determinant.shifted_tail, neg_zero, shift_zero_is_id]

theorem shift_compose_shifted (s φ : ℝ) : N.shift s ι (shifted_element N φ ι) = shifted_element N (φ - s) ι := by
  rw [shifted_element, shifted_element, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem antitone_filtration_submodule_transfer_2 : Antitone fun φ => N.shifted_tail φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.T_o_in_C_unit ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.T_o_in_C_unit ι⟩ from
    (N.shift_bound (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem map_le_filtration_submodule_transfer (t : Matrix κ ι R) (φ : ℝ) : (N.shifted_tail φ ι).map t ≤ N.shifted_tail φ κ := by
  have h := N.shift_commutes_with_ring_map (-φ) t ⟨_, N.T_o_in_C_unit ι⟩ ⟨_, N.T_o_in_C_unit κ⟩
  simp only [sup_eq_right.2 (sub_pow_map_le t N.o)] at h
  exact le_sup_left.trans h.ge

theorem unit_pow_eq (φ : ℝ) : (N.shifted_tail φ Unit).pow ι = N.shifted_tail φ ι := by
  refine le_antisymm ?_ fun x hx => mem_sub_pow.2 fun j => ?_
  · rw [pow_eq_sup_of_map]
    exact Finset.sup_le fun j _ => map_le_filtration_submodule_transfer _ φ
  · exact sub_comap_pi_mem_iff.1 (sub_map_le_iff_le_comap.1 (map_le_filtration_submodule_transfer (indicator_matrix_entropy_decomposition_determinant_2 R fun _ : Unit => j) φ) hx)

theorem shift_sup_shifted (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ shifted_element N φ ι)).1 = (N.shift s ι A).1 ⊔ N.shifted_tail (φ - s) ι := by
  rw [OrderIso.map_sup, shift_compose_shifted]
  rfl

end entropy_decomposition_determinant.filtration_submodule_transfer
