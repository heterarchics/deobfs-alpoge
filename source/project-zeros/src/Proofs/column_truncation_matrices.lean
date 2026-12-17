module

public import Proofs.submodule_vertex_polynomial
public import Proofs.relation_measure_decomposition
public import Proofs.incidence_matrix_rank

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace column_truncation_submodule

attribute [-instance] AddCommGroup.toIntModule

variable {T : ring_like_structure_on_relation}

def pair_shift (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def truncation_diagonal_matrix (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem column_matrix_apply (j : Fin k) (y : ι → T.tomatroid_structure_entropy_decomposition_determinant_4.W) (p : ι × Fin k) :
    base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (pair_shift ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [mulVec_apply_x]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [pair_shift, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.tomatroid_structure_entropy_decomposition_determinant_4.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [pair_shift, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.tomatroid_structure_entropy_decomposition_determinant_4.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pair_shift, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.tomatroid_structure_entropy_decomposition_determinant_4.mod.zero_smul _

theorem truncation_matrix_apply (n : ℕ) (x : ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W)
    (p : ι × Fin k) : base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (truncation_diagonal_matrix ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [mulVec_apply_x, Finset.sum_eq_single p (fun q _ hq => by
      rw [truncation_diagonal_matrix, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.tomatroid_structure_entropy_decomposition_determinant_4.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), truncation_diagonal_matrix,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.tomatroid_structure_entropy_decomposition_determinant_4.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.tomatroid_structure_entropy_decomposition_determinant_4.mod.zero_smul _

theorem sum_column_embeddings_eq_id (x : ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    ∑ j, base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (pair_shift ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [column_matrix_apply]

omit [Fintype ι] in
theorem low_eq_truncation_matrix (m : Fin k) : low ι m = truncation_diagonal_matrix ι k m := by
  unfold low truncation_diagonal_matrix
  congr 1

theorem mem_sub_iSup (J : Fin k → T.Sub ι) (x : ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup

theorem product_sub_as_sup_of_mapped (J : Fin k → T.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J = Finset.univ.sup fun j => (J j).map (pair_shift ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J).1 ≤ (Finset.univ.sup fun j => (J j).map (pair_shift ι j)).1
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.finset_sup_carrier]
    intro x hx
    rw [← sum_column_embeddings_eq_id x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (pair_shift ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((mem_sub_iSup J x).1 hx j))
  · show ((J j).map (pair_shift ι j)).1 ≤ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (mem_sub_iSup J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (pair_shift ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [column_matrix_apply]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (pair_shift ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [column_matrix_apply, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem kernel_truncation_membership (n : ℕ) (x : ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (truncation_diagonal_matrix ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [truncation_matrix_apply]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem kernel_column_membership (m : Fin k) (x : ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (column_selector_matrix ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show base_tag_true T.tomatroid_structure_entropy_decomposition_determinant_4.W (column_selector_matrix ι m) x ∈ (⊥ : Submodule ℤ (ι → T.tomatroid_structure_entropy_decomposition_determinant_4.W)) ↔ _
  rw [Submodule.mem_bot, column_selector_matrix, reindex_map_apply_eq_comp, funext_iff]
  exact Iff.rfl

theorem truncation_zero_is_top (S : T.Sub (ι × Fin k)) :
    S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [kernel_truncation_membership]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem truncation_full_is_bot : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [kernel_truncation_membership]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.tomatroid_structure_entropy_decomposition_determinant_4.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem kernel_intersection_decomposition (m : Fin k) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (column_selector_matrix ι m) (⊥ : T.Sub ι) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (column_selector_matrix ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, kernel_truncation_membership, kernel_column_membership, kernel_truncation_membership]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem product_sub_projection_bound (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J) : S.map (column_selector_matrix ι m) ≤ J m := by
  have hS' : S.1 ≤ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J).1 := hS
  show (S.map (column_selector_matrix ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (mem_sub_iSup J x).1 (hS' hx) m
  rwa [column_selector_matrix, reindex_map_apply_eq_comp]

end column_truncation_submodule

open column_truncation_submodule

theorem product_sub_in_category (T : ring_like_structure_on_relation) (J : Fin k → T.Sub ι) (left_kernel_of_one_minus_eps : ∀ v, J v ∈ T.C ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J ∈ T.C (ι × Fin k) := by
  rw [product_sub_as_sup_of_mapped]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.map_preserves _ _ (left_kernel_of_one_minus_eps j)

theorem rel_sup_bound_by_sum (T : ring_like_structure_on_relation) (J : Fin k → T.Sub ι) (left_kernel_of_one_minus_eps : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (h_bound_cj : B ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (low ι m) ⊥).map (column_selector_matrix ι m)) :
    T.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k n) ⊥)
        (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (truncation_zero_is_top _),
        inf_eq_left.2 (truncation_zero_is_top _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.inf_map_2 _ _ (product_sub_in_category T J left_kernel_of_one_minus_eps) _ (T.bot_mem' _)
      have hB' : B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.inf_map_2 _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) ⊥ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) ⊥ :=
        inf_le_inf_right _ h_bound_cj
      have split := rel_decomposition_map T hA hB' hle (column_selector_matrix ι m)
      rw [inf_assoc, inf_assoc, kernel_intersection_decomposition] at split
      have h_int_structure := hW m
      rw [low_eq_truncation_matrix] at h_int_structure
      have is_unit_preserved_under_ring_map : T.rel ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x J ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) ⊥).map (column_selector_matrix ι m))
          ((B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (truncation_diagonal_matrix ι k m) ⊥).map (column_selector_matrix ι m)) ≤ T.rel (J m) (W m) :=
        (rank_submodule_and_taylor_bounds.rel_monotone_left T (product_sub_projection_bound J m inf_le_left)).trans
          (rank_submodule_and_taylor_bounds.rel_antitone_right_submodule_relation_properties T h_int_structure)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add is_unit_preserved_under_ring_map le_rfl)
  have hk := key k le_rfl
  rw [truncation_full_is_bot, inf_bot_eq, inf_bot_eq, T.rel_zero_of_le (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound
