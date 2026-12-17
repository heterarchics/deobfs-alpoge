module

public import Proofs.matroid_scaling_product
public import Proofs.submodule_pow_relations

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_of_sup_equals_sum_of_ranks {J : Type} [Fintype J] (X : J → M.Sub ι) :
    r_log_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod X) = ∑ j, r_log_bound (X j) := by
  classical
  have key : ∀ s : Finset J, r_log_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, r_log_bound (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [val_bot_eq_zero_matroid_filtration_valuation]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, entropy_map_add_comap (if_then_pick R fun i => (i, j))]
      congr 2
      · refine sub_ext_iff_mem fun y => ?_
        simp only [sub_map_of_linearMap_mem, mem_sub_iSup]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine sub_ext_iff_mem fun x => ?_
        simp only [mem_submodule_inf_iff, mem_sub_iSup, sub_comap_of_linearMap_mem, mem_submodule_bot_iff]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, mem_submodule_bot_iff] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem rank_invariant_under_equiv_reindexing (e : κ ≃ ι) (X : M.Sub κ) : r_log_bound (M := M) (X.reindex_T (if_then_pick R e)) = r_log_bound X := by
  rw [entropy_map_add_comap (if_then_pick R e)]
  have h₁ : (X.reindex_T (if_then_pick R e)).map (if_then_pick R e) = X := sub_ext_iff_mem fun y => by
    simp only [sub_map_of_linearMap_mem, sub_comap_of_linearMap_mem]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.reindex_T (if_then_pick R e) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (if_then_pick R e) ⊥ = ⊥ := bot_unique fun x hx => mem_submodule_bot_iff.2 <| by
    have : x ∘ e = 0 := mem_submodule_bot_iff.1 (sub_comap_of_linearMap_mem.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

namespace filtration_x
variable (C : M.filtration_x)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι (C.c j.succ)
theorem chain_low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := submodule_unit_pow_mono (C.anti j.castSucc_lt_succ.le)

def stab_sup_pi (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem chain_truncate_ge_low (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.stab_sup_pi j S := le_sup_right
theorem chain_truncate_le_up (j : Fin C.n) (S : M.Sub ι) : C.stab_sup_pi j S ≤ C.up ι j := sup_le inf_le_right (C.chain_low_le_up j)
theorem cell_monotone_ae (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.stab_sup_pi j S ≤ C.stab_sup_pi j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem chain_truncate_id_between_bounds {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.stab_sup_pi j S = S := by
  rw [stab_sup_pi, inf_eq_left.2 h', sup_eq_left.2 h]
theorem chain_truncate_idempotent (j : Fin C.n) (S : M.Sub ι) : C.stab_sup_pi j (C.stab_sup_pi j S) = C.stab_sup_pi j S :=
  C.chain_truncate_id_between_bounds (C.chain_truncate_ge_low j S) (C.chain_truncate_le_up j S)
theorem chain_truncate_above_up_gives_up {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.stab_sup_pi j S = C.up ι j := by
  rw [stab_sup_pi, inf_eq_right.2 h, sup_eq_left.2 (C.chain_low_le_up j)]
theorem chain_truncate_below_low_gives_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.stab_sup_pi j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem measure_cell_eq_real_measure (j : Fin C.n) (S : M.Sub ι) :
    r_log_bound (C.stab_sup_pi j S) - r_log_bound (C.low ι j) = r_log_bound (S ⊓ C.up ι j) - r_log_bound (S ⊓ C.low ι j) := by
  have := modular_law (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.chain_low_le_up j)] at this
  rw [stab_sup_pi]; linarith

abbrev step_integral : Type u := (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.castSucc).1
def mk_word (ι : Type) : (ι → C.step_integral) →ₗ[R] (ι → C.subring_of_pairs.W) :=
  LinearMap.compLeft ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def main_existence_theorem_homogeneous_approximation_4 (ι : Type) (j : Fin C.n) : (ι → C.step_integral) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem lifted_map_surjective : Function.Surjective (C.mk_word ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem component_in_upper_submodule (x : ι → C.step_integral) (j : Fin C.n) : C.main_existence_theorem_homogeneous_approximation_4 ι j x ∈ (C.up ι j).1 :=
  mem_sub_pow.2 fun i => mem_sub_iSup.1 (x i).2 j
theorem indep_exists_block (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.main_existence_theorem_homogeneous_approximation_4 ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, mem_sub_iSup.2 fun j => mem_sub_pow.1 (hy j) i⟩, fun _ => rfl⟩
theorem mk_word_eq_iff (x x' : ι → C.step_integral) :
    C.mk_word ι x = C.mk_word ι x' ↔ ∀ j, C.main_existence_theorem_homogeneous_approximation_4 ι j x - C.main_existence_theorem_homogeneous_approximation_4 ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, mem_sub_pow]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact mem_sub_iSup
omit [Fintype κ] in
theorem lifted_map_naturality (t : Matrix κ ι R) (x : ι → C.step_integral) : C.mk_word κ (H_det_one C.step_integral t x) = H_det_one C.subring_of_pairs.W t (C.mk_word ι x) := by
  funext k
  simp only [mulVec_apply_x]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem component_map_naturality (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.step_integral) :
    C.main_existence_theorem_homogeneous_approximation_4 κ j (H_det_one C.step_integral t x) = H_det_one M.W t (C.main_existence_theorem_homogeneous_approximation_4 ι j x) := by
  funext k
  simp [main_existence_theorem_homogeneous_approximation_4, mulVec_apply_x]

def constrained_submodule_filtration_chain_constructions (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.subring_of_pairs.W) :=
  (⨅ j, (C.stab_sup_pi j (S j)).1.comap (C.main_existence_theorem_homogeneous_approximation_4 ι j)).map (C.mk_word ι)
theorem constrained_submodule_membership_filtration_chain_constructions (S : Fin C.n → M.Sub ι) (x : ι → C.step_integral) :
    C.mk_word ι x ∈ C.constrained_submodule_filtration_chain_constructions S ↔ ∀ j, C.main_existence_theorem_homogeneous_approximation_4 ι j x ∈ (C.stab_sup_pi j (S j)).1 := by
  simp only [constrained_submodule_filtration_chain_constructions, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.chain_truncate_ge_low j (S j) ((C.mk_word_eq_iff x' x).1 e j))
def top_index (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem constrained_submodule_as_sub (S : Fin C.n → M.Sub ι) : matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (C.constrained_submodule_filtration_chain_constructions S) =
    ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => C.stab_sup_pi j (S j)).reindex_T (if_then_pick R (C.top_index ι))).1 := by
  ext x
  rw [sub_comap_of_linearMap_mem, mem_sub_iSup]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.constrained_submodule_membership_filtration_chain_constructions S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_sub_iSup.2 fun j => mem_sub_pow.1 (C.chain_truncate_le_up j _ (hx j)) i
    exact ⟨h, (C.constrained_submodule_membership_filtration_chain_constructions S fun i => ⟨_, h i⟩).2 hx⟩
theorem constrained_submodule_in_family (S : Fin C.n → M.Sub ι) : C.constrained_submodule_filtration_chain_constructions S ∈ C.subring_of_pairs.D ι := by
  change matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (C.constrained_submodule_filtration_chain_constructions S) ∈ M.D _
  rw [constrained_submodule_as_sub]
  exact Subtype.property _
def canonical_chain (S : Fin C.n → M.Sub ι) : C.subring_of_pairs.Sub ι := ⟨C.constrained_submodule_filtration_chain_constructions S, C.constrained_submodule_in_family S⟩
theorem ghost_box_membership_iff {S : Fin C.n → M.Sub ι} {x : ι → C.step_integral} :
    C.mk_word ι x ∈ (C.canonical_chain S).1 ↔ ∀ j, C.main_existence_theorem_homogeneous_approximation_4 ι j x ∈ (C.stab_sup_pi j (S j)).1 := C.constrained_submodule_membership_filtration_chain_constructions S x
theorem sub_le_of_mem_imp {A B : C.subring_of_pairs.Sub ι} (h : ∀ x, C.mk_word ι x ∈ A.1 → C.mk_word ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.lifted_map_surjective z
  exact h x hz
theorem sub_eq_of_mem_iff {A B : C.subring_of_pairs.Sub ι} (h : ∀ x, C.mk_word ι x ∈ A.1 ↔ C.mk_word ι x ∈ B.1) : A = B :=
  le_antisymm (C.sub_le_of_mem_imp fun x => (h x).1) (C.sub_le_of_mem_imp fun x => (h x).2)

theorem prod_mono_2 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.stab_sup_pi j (S j) ≤ C.stab_sup_pi j (S' j)) :
    C.canonical_chain S ≤ C.canonical_chain S' := C.sub_le_of_mem_imp fun _ hx => C.ghost_box_membership_iff.2 fun j => h j (C.ghost_box_membership_iff.1 hx j)
theorem prod_congr_2 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.stab_sup_pi j (S j) = C.stab_sup_pi j (S' j)) :
    C.canonical_chain S = C.canonical_chain S' := le_antisymm (C.prod_mono_2 fun j => (h j).le) (C.prod_mono_2 fun j => (h j).ge)
theorem prod_id_x (S : Fin C.n → M.Sub ι) : C.canonical_chain (fun j => C.stab_sup_pi j (S j)) = C.canonical_chain S :=
  C.prod_congr_2 fun j => C.chain_truncate_idempotent j _
theorem prod_top_of_univ {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.canonical_chain S = ⊤ :=
  top_unique (C.sub_le_of_mem_imp fun x _ => C.ghost_box_membership_iff.2 fun j => C.chain_truncate_above_up_gives_up (h j) ▸ C.component_in_upper_submodule x j)
theorem prod_bot_of_low {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.canonical_chain S = ⊥ :=
  bot_unique (C.sub_le_of_mem_imp fun x hx => mem_submodule_bot_iff.2 <| by
    rw [← (C.mk_word ι).map_zero, mk_word_eq_iff]
    intro j
    simpa [C.chain_truncate_below_low_gives_low (h j)] using C.ghost_box_membership_iff.1 hx j)

theorem diag_eq_prod_const (S : M.Sub ι) : C.filtration_order_embedding ι S = C.canonical_chain fun _ => S := C.sub_eq_of_mem_iff fun x => by
  have h := (C.exists_order_embedding_filtration ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [ghost_box_membership_iff]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem rank_prod_formula (S : Fin C.n → M.Sub ι) :
    r_log_bound (M := C.subring_of_pairs) (C.canonical_chain S) = ∑ j, (r_log_bound (C.stab_sup_pi j (S j)) - r_log_bound (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (C.canonical_chain T).1, (C.canonical_chain T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => C.stab_sup_pi j (T j)).reindex_T (if_then_pick R (C.top_index ι)) := fun T => Subtype.ext (C.constrained_submodule_as_sub T)
  rw [r_log_bound, ← C.prod_bot_of_low (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (C.canonical_chain S).1, (C.canonical_chain S).2⟩
    ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (C.canonical_chain (C.low ι)).1, (C.canonical_chain (C.low ι)).2⟩).toReal = _
  simp only [e, C.chain_truncate_below_low_gives_low le_rfl]
  rw [rel_toReal_eq_rank_sub (sub_comap_mono _ (submodule_iinf_mono fun j => C.chain_truncate_ge_low j _)), rank_invariant_under_equiv_reindexing, rank_invariant_under_equiv_reindexing,
    rank_of_sup_equals_sum_of_ranks, rank_of_sup_equals_sum_of_ranks, Finset.sum_sub_distrib]

theorem prod_inf_x (S S' : Fin C.n → M.Sub ι) :
    C.canonical_chain S ⊓ C.canonical_chain S' = C.canonical_chain fun j => C.stab_sup_pi j (S j) ⊓ C.stab_sup_pi j (S' j) := C.sub_eq_of_mem_iff fun x => by
  have e : ∀ j, C.stab_sup_pi j (C.stab_sup_pi j (S j) ⊓ C.stab_sup_pi j (S' j)) = C.stab_sup_pi j (S j) ⊓ C.stab_sup_pi j (S' j) := fun j =>
    C.chain_truncate_id_between_bounds (le_inf (C.chain_truncate_ge_low _ _) (C.chain_truncate_ge_low _ _)) (inf_le_left.trans (C.chain_truncate_le_up _ _))
  simp only [mem_submodule_inf_iff, ghost_box_membership_iff, e, forall_and]

theorem prod_sup_x (S S' : Fin C.n → M.Sub ι) :
    C.canonical_chain S ⊔ C.canonical_chain S' = C.canonical_chain fun j => C.stab_sup_pi j (S j) ⊔ C.stab_sup_pi j (S' j) := by
  have e : ∀ j, C.stab_sup_pi j (C.stab_sup_pi j (S j) ⊔ C.stab_sup_pi j (S' j)) = C.stab_sup_pi j (S j) ⊔ C.stab_sup_pi j (S' j) := fun j =>
    C.chain_truncate_id_between_bounds ((C.chain_truncate_ge_low _ _).trans le_sup_left) (sup_le (C.chain_truncate_le_up _ _) (C.chain_truncate_le_up _ _))
  refine le_antisymm (sup_le (C.prod_mono_2 fun j => (e j).symm ▸ le_sup_left)
    (C.prod_mono_2 fun j => (e j).symm ▸ le_sup_right)) (C.sub_le_of_mem_imp fun x hx => ?_)
  simp only [ghost_box_membership_iff, e, submodule_sup_mem_iff] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.indep_exists_block y fun j => C.chain_truncate_le_up j _ (hy j)
  refine submodule_sup_mem_iff.2 ⟨C.mk_word ι y', C.ghost_box_membership_iff.2 fun j => hy' j ▸ hy j, C.mk_word ι (x - y'), C.ghost_box_membership_iff.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem prod_map_2 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.canonical_chain S).map t = C.canonical_chain fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.stab_sup_pi j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [stab_sup_pi, inf_eq_left.2 ((sub_map_mono t inf_le_right).trans (sub_pow_map_le t _))]
  refine le_antisymm (sub_map_le_iff_le_comap.2 (C.sub_le_of_mem_imp fun x hx => ?_)) (C.sub_le_of_mem_imp fun x hx => ?_)
  · rw [mem_sub_comap, ← lifted_map_naturality, ghost_box_membership_iff]
    intro j
    have : (C.stab_sup_pi j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [stab_sup_pi, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2]
      exact sup_le_sup_left (sub_pow_map_le t _) _
    rw [component_map_naturality, e]
    exact this ⟨_, C.ghost_box_membership_iff.1 hx j, rfl⟩
  · simp only [ghost_box_membership_iff, e, submodule_sup_mem_iff, sigma_iff_under_map] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.indep_exists_block w fun j => (hw j).2
    refine ⟨C.mk_word ι w', C.ghost_box_membership_iff.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.stab_sup_pi j (S j)) (hw j), ?_⟩
    rw [← lifted_map_naturality, eq_comm, mk_word_eq_iff]
    intro j
    rw [component_map_naturality, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem prod_comap (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.canonical_chain S).reindex_T t = C.canonical_chain fun j => (C.stab_sup_pi j (S j)).reindex_T t := C.sub_eq_of_mem_iff fun x => by
  rw [mem_sub_comap, ← lifted_map_naturality, ghost_box_membership_iff, ghost_box_membership_iff]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.stab_sup_pi j (S j)).reindex_T t := sub_map_le_iff_le_comap.1 ((sub_pow_map_le t _).trans (C.chain_truncate_ge_low j _))
  have e : C.stab_sup_pi j ((C.stab_sup_pi j (S j)).reindex_T t) = (C.stab_sup_pi j (S j)).reindex_T t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.chain_low_le_up j))
  rw [component_map_naturality, e]
  exact ⟨fun h => ⟨h, C.component_in_upper_submodule x j⟩, fun h => h.1⟩

theorem proj_smul_comm (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.stab_sup_pi j (S.Sub_sum T) = (C.stab_sup_pi j S).Sub_sum (C.stab_sup_pi j T) := by
  simp only [stab_sup_pi, up, low, pow_add_sub, submodule_prod_inf_distrib, residual_sup_sup]

def tensor_product_instance : submodule_morphism M C.subring_of_pairs where
  subring_of_pairs ι _ := C.filtration_order_embedding ι
  length_preserved_by_graded ι _ := (C.exists_order_embedding_filtration ι).choose_spec.1
  map_top_is_top ι _ := (C.exists_order_embedding_filtration ι).choose_spec.2.1
  map_le t A := by
    rw [diag_eq_prod_const, diag_eq_prod_const, prod_map_2]
    exact C.prod_mono_2 fun j => C.cell_monotone_ae j (sub_map_mono t inf_le_left)
  le_comap t B := by
    rw [diag_eq_prod_const, diag_eq_prod_const, prod_comap]
    refine C.prod_mono_2 fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (sub_map_le_iff_le_comap.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((sub_map_mono t inf_le_left).trans (sub_comap_map_le_submodule_lattice_operations t B))
      ((sub_map_mono t inf_le_right).trans (sub_pow_map_le t _)))
  mul_commutes_graded_component_idempotent_decomposition_3 A B := C.sub_eq_of_mem_iff fun x => by
    rw [diag_eq_prod_const, diag_eq_prod_const, diag_eq_prod_const, mem_sub_sup, ghost_box_membership_iff]
    simp only [proj_smul_comm, mem_sub_sup, forall_and]
    exact and_congr (C.ghost_box_membership_iff (x := fun i => x (.inl i))).symm (C.ghost_box_membership_iff (x := fun i => x (.inr i))).symm

theorem rank_diag_eq (S : M.Sub ι) : r_log_bound (M := C.subring_of_pairs) (C.filtration_order_embedding ι S) = r_log_bound S := (C.exists_order_embedding_filtration ι).choose_spec.1 S
theorem closure_top_is_top : C.filtration_order_embedding ι ⊤ = ⊤ := (C.exists_order_embedding_filtration ι).choose_spec.2.1
theorem closure_bot_is_bot : C.filtration_order_embedding ι ⊥ = ⊥ := by rw [diag_eq_prod_const]; exact C.prod_bot_of_low fun _ => bot_le
theorem carrier_eq_module_map : C.subring_of_pairs.top_val = M.top_val := by rw [top_val, ← closure_top_is_top, rank_diag_eq, top_val]

end filtration_x
end finite_strict_complete_distance
end entropy_decomposition_determinant
