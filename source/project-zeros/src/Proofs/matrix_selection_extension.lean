module
public import Proofs.matrix_map_submodule_elimination
public import Proofs.matrix_action_split_selection
public import Proofs.entropy_matrix_bounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace diophantine_sieve_existence
open matroid_structure_entropy_decomposition_determinant_3

section section_block
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def selection_matrix_matrix_split_and_selection : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def extended_vector_map (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def unit_selection_matrix : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem eval_none_eq_one (v : ι' → ℤ) : extended_vector_map e v (e none) = 1 := by simp [extended_vector_map]
theorem eval_some_eq_value (v : ι' → ℤ) (j : ι') : extended_vector_map e v (e (some j)) = v j := by simp [extended_vector_map]

variable [Fintype ι']
theorem mulVec_none_eq_zero_matrix_split_and_selection_3 (u : ι' → ℤ) : (selection_matrix_matrix_split_and_selection e).mulVec u (e none) = 0 := by simp [selection_matrix_matrix_split_and_selection, Matrix.mulVec, dotProduct]
theorem mulVec_some_eq_component (u : ι' → ℤ) (j : ι') : (selection_matrix_matrix_split_and_selection e).mulVec u (e (some j)) = u j := by
  simp only [selection_matrix_matrix_split_and_selection, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [e.injective.eq_iff, Ne.symm hi]) (by simp)]
  simp

def extend_matrix_matrix_split_and_selection {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (extended_vector_map e v k) fun i => (selection_matrix_matrix_split_and_selection e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem extend_matrix_first_col (k : ι) : extend_matrix_matrix_split_and_selection e v w k 0 = extended_vector_map e v k := rfl
theorem as_mulVec (k : ι) (i : Fin n) :
    extend_matrix_matrix_split_and_selection e v w k i.succ = (selection_matrix_matrix_split_and_selection e).mulVec (fun j => w j i) k := by simp [extend_matrix_matrix_split_and_selection]

theorem extend_det_none : symmetric_convexity_bound (extend_matrix_matrix_split_and_selection e v w) (e none) = 1 := by
  simp [symmetric_convexity_bound, Fin.sum_univ_succ, extend_matrix_first_col, as_mulVec, eval_none_eq_one, mulVec_none_eq_zero_matrix_split_and_selection_3]
theorem recurrence_matrix_split_and_selection (j : ι') :
    symmetric_convexity_bound (extend_matrix_matrix_split_and_selection e v w) (e (some j)) = (if v j = 0 then 0 else 1) + symmetric_convexity_bound w j := by
  simp only [symmetric_convexity_bound, Fin.sum_univ_succ, extend_matrix_first_col, as_mulVec, eval_some_eq_value, mulVec_some_eq_component]

theorem sum_split_none_some [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end section_block

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.stab_preserved_under ℓ S') (A.stab_preserved_under ℓ S ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled v (A.pl ℓ).T.o)

theorem step_zero_bound (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.stab_preserved_under ℓ S ≤ (A.pl ℓ).T.o.pow ι :=
  matroid_structure_entropy_decomposition_determinant_3.top_equals_T_o (A := A) (ι := ι) ℓ ▸ (A.stab_preserved_under ℓ).monotone le_top

theorem image_intersection (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.stab_preserved_under ℓ (T.preimage_2 (matrix_map_int_to_ring ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.stab_preserved_under ℓ T).preimage_2 s := by
  simpa [matroid_structure_entropy_decomposition_determinant_3.top_equals_T_o] using A.image_intersection ℓ s ⊤ T

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : matrix_split_data s r c d)
include h

theorem matrix_split_data.index_eq (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((g_S_bound s S).preimage_2 (matrix_map_int_to_ring ℚ s)) S c = A.prime_local_relation_measure ℓ s S := by
  rw [index, image_intersection, ← h.sub_comap_map_eq _ (step_zero_bound ℓ S)]
  exact h.rel_preserved_under_comap _ _ (step_zero_bound ℓ _) _

theorem matrix_split_data.index_preservation_under_map (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.preimage_2 (matrix_map_int_to_ring ℚ s)) (T.preimage_2 (matrix_map_int_to_ring ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index, image_intersection, image_intersection, ← h.comap_distrib_over_sup]
  exact h.rel_preserved_under_comap _ _ (step_zero_bound ℓ _) _

theorem matrix_split_data.image_decomposition_matrix_split_and_selection (S : A.M.Sub ι) :
    (g_S_bound s S).preimage_2 (matrix_map_int_to_ring ℚ s) = S ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => (c k : ℚ)) ⊤ := by
  have := (h.map_ring_hom_matrix_split_properties (Int.castRingHom ℚ)).sub_comap_map_eq (M := A.M.tomatroid_structure_entropy_decomposition_determinant_4) ⊤ (Z := S) (by rw [top_pow_eq_top_matrix_split_and_selection_3]; exact le_top)
  rwa [top_pow_eq_top_matrix_split_and_selection_3, top_inf_eq] at this

theorem matrix_split_data.join_image_under_matrix_map (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun j => (u j : ℚ)) ⊤).preimage_2 (matrix_map_int_to_ring ℚ s) =
      T.preimage_2 (matrix_map_int_to_ring ℚ s) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.map_ring_hom_matrix_split_properties (Int.castRingHom ℚ)).comap_distrib_over_sup (M := A.M.tomatroid_structure_entropy_decomposition_determinant_4) ⊤ T fun j => (u j : ℚ)
  rw [top_pow_eq_top_matrix_split_and_selection_3, top_inf_eq, top_inf_eq] at this
  convert this using 3
  ext k; simp [Matrix.mulVec, dotProduct]

theorem matrix_split_data.increments_by_one (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    finite_strict_complete_distance.is_pow_of_succ (M := A.M) (T.preimage_2 (matrix_map_int_to_ring ℚ s)) = finite_strict_complete_distance.is_pow_of_succ T + 1 := by
  rw [← A.mass]; exact (h.map_ring_hom_matrix_split_properties (Int.castRingHom ℚ)).rank_complement_identity A.M hc T

end Step

structure filtration_data_matrix_split_and_selection (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  energy_functional : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (finite_strict_complete_distance.is_pow_of_succ (T (i + 1)) - finite_strict_complete_distance.is_pow_of_succ (T i)) -
    ∑ j, Real.log (c j + symmetric_convexity_bound v j : ℕ)

omit [Fintype ι] in
theorem sub_empty_index_unique [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  submodule_extensionality fun x => by simp [Subsingleton.elim x 0, zero_mem]

theorem filtration_data_matrix_split_and_selection.sub_base_case [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    filtration_data_matrix_split_and_selection S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, sub_empty_index_unique _ _, fun _ i => i.elim0, by simp, by simp⟩

theorem filtration_data_matrix_split_and_selection.sub_inductive_step [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : matrix_split_data s (selection_matrix_matrix_split_and_selection e) (extended_vector_map e u) (unit_selection_matrix e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : filtration_data_matrix_split_and_selection (g_S_bound s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    filtration_data_matrix_split_and_selection S a c (A.total_log_prime_weighted_measure s S + X) (y + a (e none) * (finite_strict_complete_distance.is_pow_of_succ S - finite_strict_complete_distance.is_pow_of_succ (g_S_bound s S)) - Real.log (1 + c (e none)))
      (extend_matrix_matrix_split_and_selection e u v) (fun i => i.rec S fun i _ => (T i).preimage_2 (matrix_map_int_to_ring ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hc : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_option, Fintype.card_congr e]
  have log_cubed_increases (k : ℕ) : finite_strict_complete_distance.is_pow_of_succ (M := A.M) ((T k).preimage_2 (matrix_map_int_to_ring ℚ s)) = finite_strict_complete_distance.is_pow_of_succ (T k) + 1 := hs.increments_by_one hc _
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, extend_matrix_first_col]
      exact h.first ▸ hs.image_decomposition_matrix_split_and_selection S
    · simp only [Fin.val_succ, as_mulVec]
      exact (congrArg _ (h.next i)).trans (hs.join_image_under_matrix_map _ _)
  · show (T n).preimage_2 (matrix_map_int_to_ring ℚ s) = ⊤
    rw [h.last, sub_comap_top]
  · obtain ⟨o, rfl⟩ := e.surjective j
    refine Fin.cases (fun hji => ?_) (fun i hji => ?_) i hji
    · rw [extend_matrix_first_col] at hji ⊢
      cases o with
      | none => simp [eval_none_eq_one]
      | some j => rw [eval_some_eq_value] at hji ⊢; exact hu j hji
    · rw [as_mulVec] at hji ⊢
      cases o with
      | none => exact absurd (mulVec_none_eq_zero_matrix_split_and_selection_3 e _) hji
      | some j => rw [mulVec_some_eq_component] at hji ⊢; exact h.energy_functional j i hji
  · rw [h.ind, matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · simp only [Fin.val_zero, extend_matrix_first_col]
      exact (h.first ▸ hs.index_eq ℓ S).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, as_mulVec]
      exact (hs.index_preservation_under_map ℓ _ _ _).symm
  · have hm (j : κ) : ((c (e (some j)) + symmetric_convexity_bound (extend_matrix_matrix_split_and_selection e u v) (e (some j)) : ℕ) : ℝ) =
        ((c (e (some j)) + if u j = 0 then 0 else 1) + symmetric_convexity_bound v j : ℕ) := by
      rw [recurrence_matrix_split_and_selection, add_assoc]
    rw [sum_split_none_some e a, sum_split_none_some e, Fin.sum_univ_succ, extend_det_none]
    simp only [hm, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, log_cubed_increases, Nat.rec_zero]
    rw [h.first, h.score, add_comm (c (e none))]
    push_cast; simp only [add_sub_add_right_eq_sub]; ring

theorem filtration_data_matrix_split_and_selection.unit_submodule_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.step_family) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : filtration_data_matrix_split_and_selection (matrix_step_filtration_foundations.singletons_iInf U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * finite_strict_complete_distance.is_pow_of_succ (U j) + Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.unit_sub_matrix n U v T hU h.first h.next h.last
  replace hX : X ≤ ENNReal.ofReal (entropy_like_sum (Matrix.fromCols 1 v) w) := by rw [h.ind]; exact hX
  have hX' : X.toReal ≤ entropy_like_sum (Matrix.fromCols 1 v) w := ENNReal.toReal_le_of_le_ofReal (nonneg_matrix_split_and_selection hw) hX
  have hc := cost_function_bounded_above hw h.energy_functional c
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp only [Finset.sum_add_distrib] at hc ⊢
  linarith

end diophantine_sieve_existence
end entropy_decomposition_determinant
