module

public import Proofs.matrix_map_lattice_preservation
public import Proofs.matrix_mulvec_properties
public import Proofs.entropy_matrix_weight_bounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace diophantine_sieve_existence
open adelic_structure

section section_block_2
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def selection_matrix_matrix_split_and_selection : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def extended_vector_map (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def unit_selection_matrix : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem eval_none_eq_one (v : ι' → ℤ) : extended_vector_map e v (e none) = 1 := by simp [extended_vector_map]
theorem eval_some_eq_value (v : ι' → ℤ) (j : ι') : extended_vector_map e v (e (some j)) = v j := by simp [extended_vector_map]

variable [Fintype ι']
theorem mulVec_none_eq_zero_matrix_split_and_selection_2 (u : ι' → ℤ) : (selection_matrix_matrix_split_and_selection e).mulVec u (e none) = 0 := by
  simp [selection_matrix_matrix_split_and_selection, Matrix.mulVec, dotProduct]
theorem mulVec_some_eq_identity (u : ι' → ℤ) (j : ι') : (selection_matrix_matrix_split_and_selection e).mulVec u (e (some j)) = u j := by
  classical
  simp [selection_matrix_matrix_split_and_selection, Matrix.mulVec, dotProduct]

def extend_matrix_matrix_split_and_selection {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (extended_vector_map e v k) fun i => (selection_matrix_matrix_split_and_selection e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem extend_matrix_first_col (k : ι) : extend_matrix_matrix_split_and_selection e v w k 0 = extended_vector_map e v k := rfl
theorem extend_matrix_succ_col (k : ι) (i : Fin n) :
    extend_matrix_matrix_split_and_selection e v w k i.succ = (selection_matrix_matrix_split_and_selection e).mulVec (fun j => w j i) k := rfl

theorem extend_det_none : symmetric_approximation_existence (extend_matrix_matrix_split_and_selection e v w) (e none) = 1 := by
  simp [symmetric_approximation_existence, Fin.sum_univ_succ, extend_matrix_first_col, extend_matrix_succ_col, eval_none_eq_one, mulVec_none_eq_zero_matrix_split_and_selection_2]
theorem extend_det_some (j : ι') :
    symmetric_approximation_existence (extend_matrix_matrix_split_and_selection e v w) (e (some j)) = (if v j = 0 then 0 else 1) + symmetric_approximation_existence w j := by
  simp [symmetric_approximation_existence, Fin.sum_univ_succ, extend_matrix_first_col, extend_matrix_succ_col, eval_some_eq_value, mulVec_some_eq_identity]

theorem sum_split_none_some [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end section_block_2

variable {A : adelic_structure} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.map_stab ℓ S') (A.map_stab ℓ S ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled v (A.pl ℓ).T.o)

theorem step_bound_at_zero (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.map_stab ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.approx_dual_basis ℓ S).1.2.1

theorem index_map_matrix (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.map_stab ℓ (T.reindex_T (matrix_map_int_to_ring ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.map_stab ℓ T).reindex_T s := by
  have := A.index_map_matrix ℓ s ⊤ T
  rwa [top_inf_eq, map_top_is_identity] at this

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : matrix_split_data s r c d)
include h

theorem matrix_split_data.index_eq (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((mapped_sub s S).reindex_T (matrix_map_int_to_ring ℚ s)) S c = A.prime_local_relation_measure ℓ s S := by
  rw [index, index_map_matrix, ← h.sub_comap_map _ (step_bound_at_zero ℓ S)]
  exact h.rel_inf_comul_eq_rel _ _ (step_bound_at_zero ℓ _) _

theorem matrix_split_data.index_invariant_under_mulVec (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.reindex_T (matrix_map_int_to_ring ℚ s)) (T.reindex_T (matrix_map_int_to_ring ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index_map_matrix, index_map_matrix, ← h.inf_sup_comul_shift]
  exact h.rel_inf_comul_eq_rel _ _ (step_bound_at_zero ℓ _) _

theorem matrix_split_data.image_submodule_decomposition (S : A.M.Sub ι) :
    (mapped_sub s S).reindex_T (matrix_map_int_to_ring ℚ s) = S ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => (c k : ℚ)) ⊤ := by
  have := (h.matrix_split_data_map (Int.castRingHom ℚ)).sub_comap_map ⊤ (Z := S) (le_top.trans top_pow_eq_top_matrix_split_and_selection_2.ge)
  rwa [top_pow_eq_top_matrix_split_and_selection_2, top_inf_eq] at this

theorem matrix_split_data.sup_map_eq_map_sup (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => (u j : ℚ)) ⊤).reindex_T (matrix_map_int_to_ring ℚ s) =
      T.reindex_T (matrix_map_int_to_ring ℚ s) ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.matrix_split_data_map (Int.castRingHom ℚ)).inf_sup_comul_shift ⊤ T fun j => (u j : ℚ)
  rw [top_pow_eq_top_matrix_split_and_selection_2, top_inf_eq, top_inf_eq] at this
  have hcast : (fun k => (r.mulVec u k : ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j : ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this

theorem matrix_split_data.rank_increases_by_one (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    finite_strict_complete_distance.log_cubed_bound (M := A.M) (T.reindex_T (matrix_map_int_to_ring ℚ s)) = finite_strict_complete_distance.log_cubed_bound T + 1 := by
  rw [← A.mass]
  exact (h.matrix_split_data_map (Int.castRingHom ℚ)).comul_rank_add_one A.M hc T

end Step

structure filtration_data_matrix_split_and_selection (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  energy_functional : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (finite_strict_complete_distance.log_cubed_bound (T (i + 1)) - finite_strict_complete_distance.log_cubed_bound (T i)) -
    ∑ j, Real.log (c j + symmetric_approximation_existence v j : ℕ)

omit [Fintype ι] in
theorem submodule_unique_if_empty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  sub_ext_of_mem_iff fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem filtration_data_matrix_split_and_selection.valuation_trivial [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    filtration_data_matrix_split_and_selection S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := submodule_unique_if_empty _ _
  energy_functional _ i := i.elim0
  ind := by simp
  score := by simp

theorem filtration_data_matrix_split_and_selection.fin_succ_convolution [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : matrix_split_data s (selection_matrix_matrix_split_and_selection e) (extended_vector_map e u) (unit_selection_matrix e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : filtration_data_matrix_split_and_selection (mapped_sub s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    filtration_data_matrix_split_and_selection S a c (A.total_log_prime_weighted_measure s S + X) (y + a (e none) * (finite_strict_complete_distance.log_cubed_bound S - finite_strict_complete_distance.log_cubed_bound (mapped_sub s S)) - Real.log (1 + c (e none)))
      (extend_matrix_matrix_split_and_selection e u v) (fun i => i.rec S fun i _ => (T i).reindex_T (matrix_map_int_to_ring ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).reindex_T (matrix_map_int_to_ring ℚ s) = _
      rw [h.first]
      exact hs.image_submodule_decomposition S
    · change (T (i + 1)).reindex_T (matrix_map_int_to_ring ℚ s) = _
      rw [h.next i]
      exact hs.sup_map_eq_map_sup _ _
  · change (T n).reindex_T (matrix_map_int_to_ring ℚ s) = ⊤
    rw [h.last]
    exact sub_comap_top _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [extend_matrix_first_col, extend_matrix_succ_col, eval_none_eq_one, mulVec_none_eq_zero_matrix_split_and_selection_2]
    | some j =>
      simp only [extend_matrix_first_col, extend_matrix_succ_col, eval_some_eq_value, mulVec_some_eq_identity, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.energy_functional j i
  · rw [h.ind, total_log_prime_weighted_measure, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.index_eq ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.index_invariant_under_mulVec ℓ _ _ _).symm
  · rw [h.score, sum_split_none_some e, sum_split_none_some e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.rank_increases_by_one hcard, h.first,
      extend_det_none, extend_det_some, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none) : ℝ)]
    ring

theorem filtration_data_matrix_split_and_selection.sub_elimination_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.step_family) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : filtration_data_matrix_split_and_selection (matrix_step_filtration_foundations.singletons_iInf U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * finite_strict_complete_distance.log_cubed_bound (U j) + Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.unit_sub_matrix n U v T hU h.first h.next h.last
  have hX : X ≤ ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (entropy_nonneg_under_doubly_stochastic_constraint hw) hX
  have h2 := matrix_log_det_bound hw h.energy_functional c
  rw [h.score]
  linarith

end diophantine_sieve_existence
end entropy_decomposition_determinant
