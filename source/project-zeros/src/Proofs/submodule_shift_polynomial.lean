module

public import Proofs.entropy_step_convolution
public import Proofs.convex_cone_partial_sums
public import Proofs.submodule_reindex_membership
public import Proofs.submodule_coloring_predicate

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

open Polynomial in
def sub_truncate {A : matroid_structure_entropy_decomposition_determinant_3} (q : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub (Fin (r - q)) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ q : ℤ[X]) (r - q) r)) G

def chain_equals {A : matroid_structure_entropy_decomposition_determinant_3} (i : ℕ) {r : ℕ} (G : A.M.Sub (Fin r)) : A.M.Sub Unit :=
  matroid_structure_entropy_decomposition_determinant_3.g_S_bound (matrix_step_filtration_foundations.crt_push_filter ℤ (r - i) 0) (sub_truncate i G)

variable {A : matroid_structure_entropy_decomposition_determinant_3}

def pad_vector_with_zeros (q : ℕ) {r : ℕ} (x : Fin (r - q) → A.M.W) : Fin r → A.M.W :=
  fun j => if h : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

theorem pad_to_length_eq_matrix (q r : ℕ) (x : Fin (r - q) → A.M.W) :
    entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ q : Polynomial ℤ) (r - q) r)) x = pad_vector_with_zeros q x := by
  funext j
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  simp only [matrix_map_int_to_ring, Matrix.map_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
  unfold pad_vector_with_zeros
  split_ifs with h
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

theorem polynomial_map_trivial {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (matrix_step_filtration_foundations.crt_push_filter ℤ e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [entropy_decomposition_determinant.mulVec_apply_x]
  simp only [matrix_map_int_to_ring, Matrix.map_apply, matrix_step_filtration_foundations.crt_push_filter]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem membership_shift_iff {q r : ℕ} {G : A.M.Sub (Fin r)} {x : Fin (r - q) → A.M.W} :
    x ∈ (sub_truncate q G).1 ↔ pad_vector_with_zeros q x ∈ G.1 := by
  unfold sub_truncate
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, pad_to_length_eq_matrix]

theorem membership_unit_iff {i r : ℕ} (hi : i < r) {G : A.M.Sub (Fin r)} {c : Unit → A.M.W} :
    c ∈ (chain_equals i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold chain_equals matroid_structure_entropy_decomposition_determinant_3.g_S_bound
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [membership_shift_iff] at hx
    refine ⟨pad_vector_with_zeros i x, hx, fun j hj => ?_, ?_⟩
    · simp [pad_vector_with_zeros, not_le.mpr hj]
    · rw [polynomial_map_trivial (by omega)]
      simp [pad_vector_with_zeros]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [membership_shift_iff]
      convert hg using 1
      funext j
      unfold pad_vector_with_zeros
      split_ifs with h
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [polynomial_map_trivial (by omega)]
      funext u
      simpa using hc

def fin_sum_equiv_additive_combinatorics_sieve (a r : ℕ) (h : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem fin_sum_equiv_inl_additive_combinatorics_sieve {a r : ℕ} (h : a ≤ r) (i : Fin a) :
    fin_sum_equiv_additive_combinatorics_sieve a r h (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [fin_sum_equiv_additive_combinatorics_sieve]

theorem fin_sum_fin_equiv_inr {a r : ℕ} (h : a ≤ r) (k : Fin (r - a)) :
    fin_sum_equiv_additive_combinatorics_sieve a r h (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [fin_sum_equiv_additive_combinatorics_sieve]

theorem fin_sum_fin_equiv_symm_inl {a r : ℕ} (h : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (fin_sum_equiv_additive_combinatorics_sieve a r h).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, fin_sum_equiv_inl_additive_combinatorics_sieve]

theorem map_comap_eq_split {a r : ℕ} (h : a ≤ r) (G : A.M.Sub (Fin r)) :
    matroid_structure_entropy_decomposition_determinant_3.flat (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r h).symm G) = sub_truncate a G := by
  refine matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.submodule_extensionality fun x => ?_
  rw [matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.mem_comap_sum_map_iff, matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.mem_reindex_iff_comp, membership_shift_iff]
  suffices e : (Sum.elim (0 : Fin a → A.M.W) x ∘ (fin_sum_equiv_additive_combinatorics_sieve a r h).symm) = pad_vector_with_zeros a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (fin_sum_equiv_additive_combinatorics_sieve a r h).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [fin_sum_equiv_inl_additive_combinatorics_sieve, pad_vector_with_zeros]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [fin_sum_fin_equiv_inr, pad_vector_with_zeros]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem slice_equiv_symm_sub {a r i : ℕ} (h : a ≤ r) (hi : i < a) (G : A.M.Sub (Fin r)) :
    chain_equals i (matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r h).symm G)) = chain_equals i G := by
  refine matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.submodule_extensionality fun c => ?_
  rw [membership_unit_iff hi, membership_unit_iff (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.sub_sum_inl_mem_iff] at hg
    obtain ⟨z, hz⟩ := hg
    rw [matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.mem_reindex_iff_comp] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, fin_sum_fin_equiv_symm_inl h j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_fin_equiv_symm_inl h ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ fin_sum_equiv_additive_combinatorics_sieve a r h ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.sub_sum_inl_mem_iff]
      refine ⟨g ∘ fin_sum_equiv_additive_combinatorics_sieve a r h ∘ Sum.inr, ?_⟩
      rw [matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.mem_reindex_iff_comp]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (fin_sum_equiv_additive_combinatorics_sieve a r h).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, fin_sum_equiv_inl_additive_combinatorics_sieve]
      exact h0 _ hj
    · simp only [Function.comp_apply, fin_sum_equiv_inl_additive_combinatorics_sieve]
      exact hc

theorem slice_shift_index {a r j : ℕ} (h : a ≤ r) (hj : j < r - a) (G : A.M.Sub (Fin r)) :
    chain_equals j (sub_truncate a G) = chain_equals (a + j) G := by
  refine matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.submodule_extensionality fun c => ?_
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

theorem slice_zero_fin_one (G : A.M.Sub (Fin 1)) : chain_equals 0 G = matroid_structure_entropy_decomposition_determinant_3.equiv_index finOneEquiv G := by
  refine matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.submodule_extensionality fun c => ?_
  rw [membership_unit_iff (by norm_num), matroid_structure_entropy_decomposition_determinant_3.submodule_reindex_membership.mem_reindex_iff_comp]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem matrix_sub_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.delta_i t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem degree_sum_lower_bound {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {r : ℕ} {G : A.M.Sub (Fin r)} (hG : A.sub_module_closure_inductive G) :
    d.deg G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, d.deg (chain_equals i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using d.nonpos G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [slice_zero_fin_one, d.reindex _ _ hG]
  · set a := (r + 1) / 2 with ha
    have ball_image_subset : a ≤ r := by omega
    have imaginary_part_inequality : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm G) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hG
    have total_coeff_degree : d.deg (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm G) = d.deg G := d.reindex _ _ hG
    have h_k_g_snd := d.cut _ hG'
    have h_measure_bound_3 := matrix_sub_nonneg (A := A) (left_inclusion_matrix (Fin a) (Fin (r - a))) (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm G)
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' ball_image_subset]
    rw [map_comap_eq_split, total_coeff_degree, hcard] at h_k_g_snd
    have h1 := ih a imaginary_part_inequality (G := matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm G))
      (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (matrix_map_int_to_ring ℚ (left_inclusion_matrix (Fin a) (Fin (r - a)))) hG')
    have h2 := ih (r - a) hb1 (G := sub_truncate a G) (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_preimage _ hG)
    have hs1 : ∑ i ∈ Finset.range a, d.deg (chain_equals i (matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve a r ball_image_subset).symm G))) =
        ∑ i ∈ Finset.range a, d.deg (chain_equals i G) :=
      Finset.sum_congr rfl fun i hi => by rw [slice_equiv_symm_sub ball_image_subset (Finset.mem_range.1 hi)]
    have pfaffian_as_determinant_of_submatrix : ∑ j ∈ Finset.range (r - a), d.deg (chain_equals j (sub_truncate a G)) =
        ∑ j ∈ Finset.range (r - a), d.deg (chain_equals (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [slice_shift_index ball_image_subset (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => d.deg (chain_equals i G)) a (r - a)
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

theorem degree_partial_sum_lower_bound {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {r q : ℕ} (hq : q ≤ r) {G : A.M.Sub (Fin r)}
    (hG : A.sub_module_closure_inductive G) :
    d.deg G - r * (1 + Nat.clog 2 r) * Real.log 2 ≤
      ∑ i ∈ Finset.range q, d.deg (chain_equals i G) + d.deg (sub_truncate q G) := by
  have hG' : A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm G) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ hG
  have total_coeff_degree : d.deg (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm G) = d.deg G := d.reindex _ _ hG
  have h_k_g_snd := d.cut _ hG'
  have h_measure_bound_3 := matrix_sub_nonneg (A := A) (left_inclusion_matrix (Fin q) (Fin (r - q))) (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm G)
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [map_comap_eq_split, total_coeff_degree, hcard] at h_k_g_snd
  have h1 := degree_sum_lower_bound d (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map (matrix_map_int_to_ring ℚ (left_inclusion_matrix (Fin q) (Fin (r - q)))) hG')
  have hs1 : ∑ i ∈ Finset.range q, d.deg (chain_equals i (matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero (matroid_structure_entropy_decomposition_determinant_3.equiv_index (fin_sum_equiv_additive_combinatorics_sieve q r hq).symm G))) =
      ∑ i ∈ Finset.range q, d.deg (chain_equals i G) :=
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

end additive_combinatorics_sieve
