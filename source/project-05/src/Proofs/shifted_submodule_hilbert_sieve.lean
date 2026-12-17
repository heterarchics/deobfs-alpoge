module

public import Proofs.shifted_submodule_truncation

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def ones_matrix (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem ones_matrix_sum_eq {n : ℕ} (x : Fin n → M.W) : base_tag_true M.W (ones_matrix K n) x () = ∑ i, x i := by
  simp only [mulVec_apply_x, ones_matrix, one_smul]

variable (c : pair_with_step_bound M) (n : ℕ) (N : ℤ)

def const_map_witt_vector_valuation_filtration_2 : M.Sub (Fin n) := shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ shift_join (step_at_integer c.z) n (N + 1)) ⊓ const_map_witt_vector_valuation_filtration_2 c n N).map (ones_matrix K n)

def weighted_sum_shifted_submodule_hilbert_sieve (x : Fin n → M.W) : M.W := ∑ i : Fin n, probability_x c (N - i) (x i)

variable {c n N}

theorem weighted_sum_component (x : Fin n → M.W) (i : Fin n) : probability_x c (N - i) (weighted_sum_shifted_submodule_hilbert_sieve c n N x) = probability_x c (N - i) (x i) := by
  rw [weighted_sum_shifted_submodule_hilbert_sieve, map_sum, Finset.sum_eq_single i (fun k _ hk => component_map_orthogonal c (by omega) _) (by simp), component_map_idempotent]

theorem lead_monotone_shifted_submodule_hilbert_sieve_2 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  sub_map_mono _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem span_membership_char {x : Fin n → M.W} :
    x ∈ (shift_join (step_at_integer c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (step_at_integer c.z (N - i + 1)).submodule_of_sub := by
  simp only [shifted_submodule_membership, add_sub_right_comm]

private theorem graded_piece_idempotent {d : Fin n → M.W} (hd : d ∈ (const_map_witt_vector_valuation_filtration_2 c n N).1) (i : Fin n) :
    probability_x c (N - i) (d i) = d i := involution_fixes_common_element (shifted_submodule_membership.1 hd i).1 (shifted_submodule_membership.1 hd i).2

private theorem graded_piece_closure (x : Fin n → M.W) : (fun i : Fin n => probability_x c (N - i) (x i)) ∈ (const_map_witt_vector_valuation_filtration_2 c n N).1 :=
  shifted_submodule_membership.2 fun _ => mem_inf_iff_mem_both.2 ⟨component_in_z_filter c _ _, component_in_zprime_filter c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ shift_join (step_at_integer c.z) n N)
include hS

theorem lead_membership_char {w : M.W} : w ∈ (lead c n N S).submodule_of_sub ↔ ∃ x ∈ S.1, weighted_sum_shifted_submodule_hilbert_sieve c n N x = w := by
  simp only [lead, mem_map_iff_submodule_lattice_operations, ones_matrix_sum_eq]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := submodule_sup_mem_iff.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← graded_piece_idempotent hd' i, Pi.add_apply, map_add, z_filter_characterization.1 (span_membership_char.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨submodule_sup_mem_iff.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, graded_piece_closure x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (span_membership_char.2 fun i => subtract_component_advances_z_filter (shifted_submodule_membership.1 (hS hx) i))

theorem lead_dim_formula : finite_strict_complete_distance.log_cubed_bound (lead c n N S) = finite_strict_complete_distance.log_cubed_bound S - finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ shift_join (step_at_integer c.z) n (N + 1)) := by
  set P := shift_join (step_at_integer c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ const_map_witt_vector_valuation_filtration_2 c n N ⊓ Sub.reindex_T (ones_matrix K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : weighted_sum_shifted_submodule_hilbert_sieve c n N d = 0 := by
      have := congrFun (mem_submodule_bot_iff.1 (mem_sub_comap.1 hd.2)) ()
      rw [ones_matrix_sum_eq] at this
      exact (Finset.sum_congr rfl fun i _ => graded_piece_idempotent hd.1.2 i).trans this
    refine mem_submodule_bot_iff.2 (funext fun i => ?_)
    rw [← graded_piece_idempotent hd.1.2 i, ← weighted_sum_component, h₀, map_zero, Pi.zero_apply]
  have disjoint_spans_preserved : (S ⊔ P) ⊓ const_map_witt_vector_valuation_filtration_2 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    mem_submodule_bot_iff.2 (funext fun i => intersecting_filters_implies_zero (span_membership_char.1 hd.2 i) (shifted_submodule_membership.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ const_map_witt_vector_valuation_filtration_2 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => probability_x c (N - i) (x i)) ∈ P.1 :=
      span_membership_char.2 fun i => subtract_component_advances_z_filter (shifted_submodule_membership.1 (hS hx) i)
    refine submodule_sup_mem_iff.2 ⟨_, ⟨submodule_sup_mem_iff.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, graded_piece_closure x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := finite_strict_complete_distance.entropy_map_add_comap (ones_matrix K n) ((S ⊔ P) ⊓ const_map_witt_vector_valuation_filtration_2 c n N)
  have h₂ := finite_strict_complete_distance.modular_law ((S ⊔ P) ⊓ const_map_witt_vector_valuation_filtration_2 c n N) P
  have h₃ := finite_strict_complete_distance.modular_law S P
  rw [ker, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation] at h₁
  rw [disjoint_spans_preserved, span, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : integral_element_structure M)

def lead_from_matrix (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem lead_from_matrix_dim (c : pair_with_step_bound M) : finite_strict_complete_distance.log_cubed_bound (lead_from_matrix 𝔟 g c) = 𝔟.rank_in_subset := by
  rw [lead_from_matrix, lead_dim_formula (hilbert_sieve_le_sieve _ _), ← hilbert_sieve_degree_difference 𝔟 (step_at_integer c.z) hg (N := c.R) (n := 2 * c.R)
    (step_at_integer_eq_bot_for_large_m c.int (by omega)) (step_at_integer_eq_top_for_small_m c.int (by omega)), submodule_map_by_matrix, inf_assoc,
    inf_eq_right.2 (shifted_submodule_antitone_decreasing (step_at_integer_antitone _) _ _), submodule_map_by_matrix]

private theorem lead_step_up_N (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g (n + 1) (N + 1)) = lead c n N (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, weighted_sum_shifted_submodule_hilbert_sieve c (n + 1) (N + 1) (Fin.cons 0 x) = weighted_sum_shifted_submodule_hilbert_sieve c n N x := fun x => by
    simp [weighted_sum_shifted_submodule_hilbert_sieve, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [mem_iff_eval_at_unit, mem_iff_eval_at_unit, lead_membership_char (hilbert_sieve_le_sieve _ _), lead_membership_char (hilbert_sieve_le_sieve _ _),
    hilbert_sieve_succ_eq_map 𝔟 _ hg (step_at_integer_eq_bot_for_large_m c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, cons_embedding_eval, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, cons_embedding_eval, cons]⟩

private theorem lead_step_up_n (h : N - n < -c.R) :
    lead c (n + 1) N (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g (n + 1) N) = lead c n N (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, weighted_sum_shifted_submodule_hilbert_sieve c (n + 1) N x = weighted_sum_shifted_submodule_hilbert_sieve c n N (base_tag_true M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [trunc_cast_le_explicit n.le_succ, weighted_sum_shifted_submodule_hilbert_sieve, Fin.sum_univ_castSucc, Fin.val_last, component_vanishes_below_neg_R h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [mem_iff_eval_at_unit, mem_iff_eval_at_unit, lead_membership_char (hilbert_sieve_le_sieve _ _), lead_membership_char (hilbert_sieve_le_sieve _ _),
    ← hilbert_sieve_trunc_eq 𝔟 _ hg (step_at_integer_eq_top_for_small_m c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem lead_stabilizes (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (submodule_map_by_matrix 𝔟 (step_at_integer c.z) g n N) = lead_from_matrix 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, lead_step_up_n 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [lead_from_matrix, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← lead_step_up_N 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
