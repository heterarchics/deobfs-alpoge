module
public import Proofs.submodule_step_truncation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

namespace pad_reindex_submodule_split

def pad_vector_with_zeros (h : masking_structure L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem pad_to_length_eq_matrix (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    entropy_decomposition_determinant.base_tag_true h.W.M.W (toF (𝔽 := L) (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ q : (𝓞 L)[X]) (r - q) r)) x = pad_vector_with_zeros h q x := by
  funext j
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  simp only [toF, Matrix.map_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
  unfold pad_vector_with_zeros
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem polynomial_map_trivial {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    entropy_decomposition_determinant.base_tag_true h.W.M.W (toF (𝔽 := L) (matrix_step_filtration_foundations.crt_push_filter (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  simp only [toF, Matrix.map_apply, matrix_step_filtration_foundations.crt_push_filter]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem membership_shift_iff {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (sub_truncate h q G).1 ↔ pad_vector_with_zeros h q x ∈ G.1 := by
  unfold sub_truncate
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, pad_to_length_eq_matrix]

theorem membership_unit_iff {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (chain_equals h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold chain_equals
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [membership_shift_iff] at hx
    refine ⟨pad_vector_with_zeros h i x, hx, fun j hj => ?_, ?_⟩
    · simp [pad_vector_with_zeros, not_le.mpr hj]
    · rw [polynomial_map_trivial (by omega)]
      simp [pad_vector_with_zeros]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [membership_shift_iff]
      convert hg using 1
      funext j
      unfold pad_vector_with_zeros
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [polynomial_map_trivial (by omega)]
      funext u
      simpa using hc

theorem equiv_reindex_apply {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    entropy_decomposition_determinant.base_tag_true h.W.M.W (equivalence_permutation_matrix L σ) x = x ∘ σ.symm := by
  funext k'
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single (σ.symm k')]
  · simp [equivalence_permutation_matrix]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [equivalence_permutation_matrix, this]
  · simp

theorem mem_reindex_iff_comp {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (equivalence_permutation_matrix L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [equiv_reindex_apply]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [equiv_reindex_apply]
    funext k'
    simp

theorem sum_elim_inl_zero {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    entropy_decomposition_determinant.base_tag_true h.W.M.W ((right_inclusion_matrix κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  rcases j with i | k'
  · simp [right_inclusion_matrix]
  · simp [right_inclusion_matrix]

theorem sum_inl_reindex_eq_inl_comp {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    entropy_decomposition_determinant.base_tag_true h.W.M.W ((left_inclusion_matrix κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [entropy_decomposition_determinant.mulVec_apply_x, Fintype.sum_sum_type]
  simp [left_inclusion_matrix]

theorem mem_comap_sum_map_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.preimage_2 ((right_inclusion_matrix κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, sum_elim_inl_zero]

theorem sub_sum_inl_mem_iff {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((left_inclusion_matrix κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [sum_inl_reindex_eq_inl_comp, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [sum_inl_reindex_eq_inl_comp]; rfl⟩

def fin_sum_equiv_additive_combinatorics_sieve (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem fin_sum_equiv_inl_additive_combinatorics_sieve {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    fin_sum_equiv_additive_combinatorics_sieve a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [fin_sum_equiv_additive_combinatorics_sieve]

theorem fin_sum_fin_equiv_inr {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    fin_sum_equiv_additive_combinatorics_sieve a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [fin_sum_equiv_additive_combinatorics_sieve]

theorem fin_sum_fin_equiv_symm_inl {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (fin_sum_equiv_additive_combinatorics_sieve a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, fin_sum_equiv_inl_additive_combinatorics_sieve]

theorem map_comap_eq_split {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve a r ha).symm)).preimage_2 ((right_inclusion_matrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      sub_truncate h a G := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_
  rw [mem_comap_sum_map_iff, mem_reindex_iff_comp, membership_shift_iff]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (fin_sum_equiv_additive_combinatorics_sieve a r ha).symm) = pad_vector_with_zeros h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (fin_sum_equiv_additive_combinatorics_sieve a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [fin_sum_equiv_inl_additive_combinatorics_sieve, pad_vector_with_zeros]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [fin_sum_fin_equiv_inr, pad_vector_with_zeros]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem slice_equiv_symm_sub {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    chain_equals h i ((G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve a r ha).symm)).map ((left_inclusion_matrix (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = chain_equals h i G := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun c => ?_
  rw [membership_unit_iff hi, membership_unit_iff (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [sub_sum_inl_mem_iff] at hg
    obtain ⟨z, hz⟩ := hg
    rw [mem_reindex_iff_comp] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, fin_sum_fin_equiv_symm_inl ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_fin_equiv_symm_inl ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ fin_sum_equiv_additive_combinatorics_sieve a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [sub_sum_inl_mem_iff]
      refine ⟨g ∘ fin_sum_equiv_additive_combinatorics_sieve a r ha ∘ Sum.inr, ?_⟩
      rw [mem_reindex_iff_comp]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (fin_sum_equiv_additive_combinatorics_sieve a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, fin_sum_equiv_inl_additive_combinatorics_sieve]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_equiv_inl_additive_combinatorics_sieve]
      exact hc

theorem slice_shift_index {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    chain_equals h j (sub_truncate h a G) = chain_equals h (a + j) G := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun c => ?_
  rw [membership_unit_iff hj, membership_unit_iff (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [membership_shift_iff] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold pad_vector_with_zeros
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold pad_vector_with_zeros
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [membership_shift_iff]
      convert hg using 1
      funext t
      unfold pad_vector_with_zeros
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem slice_zero_fin_one (G : h.W.M.Sub (Fin 1)) : chain_equals h 0 G = G.map (equivalence_permutation_matrix L finOneEquiv) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun c => ?_
  rw [membership_unit_iff (by norm_num), mem_reindex_iff_comp]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem entropy_subadditivity_sum {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.sub_module_closure_inductive S) :
    h.normalized_degree S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalized_degree (S.preimage_2 ((right_inclusion_matrix κ κ').map (Int.castRingHom L))) +
        h.normalized_degree (S.map ((left_inclusion_matrix κ κ').map (Int.castRingHom L))) := by
  have hc := h.height_summation_inequality S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.normalized_degree S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalized_degree S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem entropy_coordinate_lower_bound {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.sub_module_closure_inductive G) :
    h.normalized_degree G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.normalized_degree (chain_equals h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.nonpositive_under_condition G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [slice_zero_fin_one, h.submodule_rank_map_invariant _ _            hG]
  · set a := (r + 1) / 2 with ha
    have ball_image_subset : a ≤ r := by omega
    have imaginary_part_inequality : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.sub_module_closure_inductive (G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm)) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hG
    have total_coeff_degree : h.normalized_degree (G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm)) = h.normalized_degree G := h.submodule_rank_map_invariant _ _ hG
    have h_k_g_snd := entropy_subadditivity_sum _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' ball_image_subset]
    rw [map_comap_eq_split, total_coeff_degree, hcard] at h_k_g_snd
    have h1 := ih a imaginary_part_inequality (G := (G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm)).map
      ((left_inclusion_matrix (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hG')
    have h2 := ih (r - a) hb1 (G := sub_truncate h a G) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.normalized_degree (chain_equals h i ((G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm)).map
        ((left_inclusion_matrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.normalized_degree (chain_equals h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [slice_equiv_symm_sub ball_image_subset (Finset.mem_range.1 hi)]
    have pfaffian_as_determinant_of_submatrix : ∑ j ∈ Finset.range (r - a), h.normalized_degree (chain_equals h j (sub_truncate h a G)) =
        ∑ j ∈ Finset.range (r - a), h.normalized_degree (chain_equals h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [slice_shift_index ball_image_subset (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.normalized_degree (chain_equals h i G)) a (r - a)
    rw [Nat.add_sub_cancel' ball_image_subset] at hsplit
    rw [hs1] at h1
    rw [pfaffian_as_determinant_of_submatrix] at h2
    rw [hsplit]
    have log_norm_sub_log_two : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have h_clog_le : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_hab_result : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub ball_image_subset]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast h_clog_le
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have exp_nilpotent_intertiner : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [log_norm_sub_log_two]
      push_cast
      rw [h_hab_result]
      ring
    linarith

end pad_reindex_submodule_split

open pad_reindex_submodule_split in
theorem entropy_partial_coordinate_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.sub_module_closure_inductive G →
    h.normalized_degree G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.normalized_degree (chain_equals h i G) + h.normalized_degree (sub_truncate h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.sub_module_closure_inductive (G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm)) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hG
  have total_coeff_degree : h.normalized_degree (G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm)) = h.normalized_degree G := h.submodule_rank_map_invariant _ _ hG
  have h_k_g_snd := entropy_subadditivity_sum _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [map_comap_eq_split, total_coeff_degree, hcard] at h_k_g_snd
  have h1 := entropy_coordinate_lower_bound (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map ((left_inclusion_matrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.normalized_degree (chain_equals h i ((G.map (equivalence_permutation_matrix L (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm)).map
      ((left_inclusion_matrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.normalized_degree (chain_equals h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [slice_equiv_symm_sub hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log_norm_sub_log_two : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have k_nonneg : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr log_norm_sub_log_two k_nonneg (Nat.cast_nonneg _)) hL.le
  have exp_nilpotent_intertiner : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
