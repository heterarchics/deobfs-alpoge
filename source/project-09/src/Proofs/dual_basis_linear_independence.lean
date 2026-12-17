import Proofs.growth_tower_bounds

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open Height

namespace dual_basis_reindex_sum_decomposition

variable {κ τ F : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]

theorem exists_equiv_fin_starting_at_element {α : Type} [Fintype α] (a : α) : ∃ (q : ℕ) (s : Fin (q + 1) ≃ α), s 0 = a := by
  have hc : Fintype.card α = Fintype.card α - 1 + 1 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let e : Fin (Fintype.card α - 1 + 1) ≃ α := (finCongr hc.symm).trans (Fintype.equivFin α).symm
  exact ⟨Fintype.card α - 1, (Equiv.swap 0 (e.symm a)).trans e, by simp⟩

theorem sum_right_filter_eq_subtype (D : Finset (κ ⊕ τ)) (f : κ ⊕ τ → F) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∉ D ∧ Sum.isLeft s = false), f s =
      ∑ t : {t : τ // Sum.inr t ∉ D}, f (Sum.inr t.1) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, and_false, and_true, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {c : κ → F} {z : τ → F} {n : ℕ} {v : κ ⊕ τ → κ ⊕ τ → F}

theorem z_as_dual_matrix_product (h_dual_result_2 : dual_support_property) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v) (t : τ) :
    z t = ∑ a : {t : τ // Sum.inr t ∉ S.D}, z a * v (Sum.inr a) (Sum.inr t) := by
  have h := (h_dual_result_2 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v boolean_component_weight).2 (Sum.inr t) rfl
  rw [sum_right_filter_eq_subtype] at h
  simpa using h

theorem dual_vanishes_on_left (h_dual_result_2 : dual_support_property) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v)
    (a : {t : τ // Sum.inr t ∉ S.D}) (k : κ) : v (Sum.inr a) (Sum.inl k) = 0 :=
  (h_dual_result_2 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v boolean_component_weight).1 _ a.2 rfl _ rfl

theorem z_nonzero_witness (h_dual_result_2 : dual_support_property) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v)
    (hz : z ≠ 0) : ∃ a : {t : τ // Sum.inr t ∉ S.D}, z a ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  funext t
  rw [z_as_dual_matrix_product h_dual_result_2 S boolean_component_weight t]
  simp [h]

theorem dual_basis_orthonormal (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (a b : Fin (q + 1)) :
    v (Sum.inr (s a)) (Sum.inr (s b)) = if a = b then 1 else 0 := by
  rw [(boolean_component_weight _ (s a).2).1 _ (s b).2]
  simp [Subtype.ext_iff.symm, s.injective.eq_iff]

theorem linear_independent_cons (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (h0 : z (s 0) ≠ 0) :
    LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ b, g 0 * z (s b) + ∑ j : Fin q, g j.succ * (if j.succ = b then 1 else 0) = 0 := by
    intro b
    have h := congrFun hg (s b)
    simpa [Fin.sum_univ_succ, dual_basis_orthonormal S boolean_component_weight s] using h
  have hg0 : g 0 = 0 := by
    have h := homogeneous_form_eval_diophantine_approximation_main_2 0
    simp only [Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h0
  intro i
  refine Fin.cases hg0 (fun k => ?_) i
  have h := homogeneous_form_eval_diophantine_approximation_main_2 k.succ
  simpa [hg0, Fin.succ_inj] using h

variable {D : Finset (κ ⊕ τ)} {q : ℕ}

def subtype_equiv_sum (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) :
    {l // l ∉ D} ≃ {k : κ // Sum.inl k ∉ D} ⊕ Fin (q + 1) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) s.symm)

def cast_succ_2 (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (l : {l // l ∉ D}) : κ ⊕ τ :=
  Sum.elim (fun k => Sum.inl k.1) (fun a => Sum.inr (I a)) (subtype_equiv_sum D s l)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem equiv_symm_inl_fst (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (k : {k : κ // Sum.inl k ∉ D}) :
    ((subtype_equiv_sum D s).symm (Sum.inl k)).1 = Sum.inl k.1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem equiv_symm_inr_fst (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (a : Fin (q + 1)) :
    ((subtype_equiv_sum D s).symm (Sum.inr a)).1 = Sum.inr (s a).1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem reindex_map_inl (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (k : {k : κ // Sum.inl k ∉ D}) : cast_succ_2 D s I ((subtype_equiv_sum D s).symm (Sum.inl k)) = Sum.inl k.1 := by
  simp [cast_succ_2]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem reindex_map_inr (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) (a : Fin (q + 1)) :
    cast_succ_2 D s I ((subtype_equiv_sum D s).symm (Sum.inr a)) = Sum.inr (I a) := by
  simp [cast_succ_2]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem reindex_map_preserves_is_left (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) :
    Sum.isLeft ∘ cast_succ_2 D s I = Sum.isLeft ∘ Subtype.val := by
  funext l
  obtain ⟨l | l, h⟩ := l <;> rfl

theorem det_reindex_eq (h_dual_result_2 : dual_support_property) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (cast_succ_2 S.D s I b)).det =
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  rw [← Matrix.det_submatrix_equiv_self (subtype_equiv_sum S.D s).symm]
  set M := (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (cast_succ_2 S.D s I b)).submatrix
    (subtype_equiv_sum S.D s).symm (subtype_equiv_sum S.D s).symm with hM
  have h_reindex_equiv : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))) := by
    ext (i | i) (j | j)
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, equiv_symm_inl_fst, reindex_map_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [(boolean_component_weight _ i.2).1 _ j.2]
      simp [Subtype.ext_iff]
    · rfl
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, equiv_symm_inr_fst, reindex_map_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact dual_vanishes_on_left h_dual_result_2 S boolean_component_weight (s i) j
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, equiv_symm_inr_fst, reindex_map_inr,
        Matrix.fromBlocks_apply₂₂]
  rw [h_reindex_equiv, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
theorem product_ratio_reindex (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I J : Fin (q + 1) → τ) (Λ : Set τ) :
    (∏ b : {l // l ∉ D}, if cast_succ_2 D s I b ∈ Sum.inr '' Λ then
        Sum.elim c z (cast_succ_2 D s J b) / Sum.elim c z (cast_succ_2 D s I b) else 1) =
      ∏ b : Fin (q + 1), if I b ∈ Λ then z (J b) / z (I b) else 1 := by
  rw [← (subtype_equiv_sum D s).symm.prod_comp, Fintype.prod_sum_type]
  simp [reindex_map_inl, reindex_map_inr]

theorem det_factor_z_s0 (h_dual_result_2 : dual_support_property) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) a
        (I b)).det = z (s 0) * (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    Matrix.of (Fin.cons (fun b => z (s b)) fun j b => if j.succ = b then 1 else 0) with hA
  have hmul : (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr :
      Fin (q + 1) → τ → F) a (I b)) = A * Matrix.of fun a b => v (Sum.inr (s a)) (Sum.inr (I b)) := by
    ext a b
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [hA, Matrix.of_apply, Fin.cons_zero]
      rw [z_as_dual_matrix_product h_dual_result_2 S boolean_component_weight (I b)]
      exact (s.sum_comp fun a => z a * v (Sum.inr a) (Sum.inr (I b))).symm
    · simp [hA]
  have det_bound_divisibility : A.det = z (s 0) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ, hA]
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k => simp [hA, (show j < k.succ from hij).ne']
  rw [hmul, Matrix.det_mul, det_bound_divisibility]

theorem dual_sum_decomposition_identity (h_dual_result_2 : dual_support_property) (S : galois_descent_data_galois_descent_heights Sum.isLeft (Sum.elim c z) n) (boolean_component_weight : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (Λ : Set τ) (I J : Fin (q + 1) → τ) :
    weighted_minor_determinant Λ z (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) I J =
      z (s 0) * weighted_minor_determinant (Sum.inr '' Λ) (Sum.elim c z) (fun l : {l // l ∉ S.D} => v l.1)
        (cast_succ_2 S.D s I) (cast_succ_2 S.D s J) := by
  unfold weighted_minor_determinant
  rw [det_reindex_eq h_dual_result_2 S boolean_component_weight s I, product_ratio_reindex s I J Λ, det_factor_z_s0 h_dual_result_2 S boolean_component_weight s I, mul_assoc]

end dual_basis_reindex_sum_decomposition

theorem alias_of_main_theorem : dual_basis_reindex_sum_decomposition := by
  intro h_dual_result_2 κ τ F _ _ _ _ _ _ c z n S v Λ boolean_component_weight hz
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := dual_basis_reindex_sum_decomposition.z_nonzero_witness h_dual_result_2 S boolean_component_weight hz
  obtain ⟨q, s, hs0⟩ := dual_basis_reindex_sum_decomposition.exists_equiv_fin_starting_at_element t0
  have h0 : z (s 0) ≠ 0 := hs0 ▸ height_of_finite_family_nonneg
  refine ⟨q, s, h0, dual_basis_reindex_sum_decomposition.linear_independent_cons S boolean_component_weight s h0, ?_⟩
  refine le_trans (le_of_eq ?_) (logHeight_comp_le (fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    (⟨(dual_basis_reindex_sum_decomposition.cast_succ_2 S.D s p.1, dual_basis_reindex_sum_decomposition.cast_succ_2 S.D s p.2), dual_basis_reindex_sum_decomposition.reindex_map_preserves_is_left s p.1,
      dual_basis_reindex_sum_decomposition.reindex_map_preserves_is_left s p.2⟩ : {p : ({l // l ∉ S.D} → κ ⊕ τ) × ({l // l ∉ S.D} → κ ⊕ τ) //
        Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val})) _)
  refine Eq.trans ?_ (logHeight_smul_eq_logHeight _ h0)
  unfold auxiliary_log_height_bound
  congr 1
  funext p
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact dual_basis_reindex_sum_decomposition.dual_sum_decomposition_identity h_dual_result_2 S boolean_component_weight s Λ p.1 p.2

end bounded_height_framework.decomposition_data_divisor_weight_renamings
