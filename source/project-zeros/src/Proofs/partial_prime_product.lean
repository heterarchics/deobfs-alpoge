module
public import Proofs.spectral_frame_parameters

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace partial_prime_product

variable {m : ℕ}

def pp (Q : Fin m → Nat.Primes) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < j), (Q i : ℕ)

theorem pp_eq_filter_product (Q : Fin m → Nat.Primes) (j : Fin m) :
    ∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) = pp Q j := by
  unfold pp
  congr 1

theorem pp_pos (Q : Fin m → Nat.Primes) (j : ℕ) : 0 < pp Q j :=
  Finset.prod_pos fun i _ => (Q i).2.pos

theorem pp_monotone_partial_prime_product (Q : Fin m → Nat.Primes) {i j : ℕ} (h : i ≤ j) : pp Q i ≤ pp Q j := by
  unfold pp
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k _ _
    exact (Q k).2.one_lt.le

theorem pp_succ (Q : Fin m → Nat.Primes) {j : ℕ} (hj : j < m) :
    pp Q (j + 1) = pp Q j * (Q ⟨j, hj⟩ : ℕ) := by
  unfold pp
  have h := Finset.prod_insert (f := fun i : Fin m => (Q i : ℕ))
    (s := Finset.univ.filter (fun i : Fin m => (i : ℕ) < j)) (a := ⟨j, hj⟩) (by simp)
  rw [mul_comm, ← h]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem pp_full_product (Q : Fin m → Nat.Primes) : pp Q m = ∏ i, (Q i : ℕ) := by
  unfold pp
  congr 1
  ext i
  simp

theorem pp_snoc_truncation (Q : Fin m → Nat.Primes) (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    pp (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = pp Q j := by
  have hj' : ¬ m < j := not_lt.2 hj
  simp only [pp, Finset.prod_filter, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.val_last, hj', ↓reduceIte, mul_one]

theorem pp_log_lower_bound (Q : Fin m → Nat.Primes) (hQ : ∀ i, 1 ≤ Real.log ((Q i : ℕ) : ℝ)) :
    ∀ j ≤ m, (j : ℝ) ≤ Real.log (pp Q j) := by
  intro j
  induction j with
  | zero => intro _; simp [pp]
  | succ j ih =>
    intro hj
    have hlt : j < m := hj
    rw [pp_succ Q hlt, Nat.cast_mul, Real.log_mul (by exact_mod_cast (pp_pos Q j).ne')
      (by exact_mod_cast (Q ⟨j, hlt⟩).2.pos.ne'), Nat.cast_succ]
    linarith [ih hlt.le, hQ ⟨j, hlt⟩]

theorem prime_in_interval_bounds {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (h : P ∈ primes_in_interval_additive_combinatorics_sieve x y) :
    x ≤ (P : ℝ) ∧ (P : ℝ) ≤ y := by
  rw [primes_in_interval_additive_combinatorics_sieve, Finset.mem_filter] at h
  refine ⟨h.2, ?_⟩
  have h1 := h.1
  have h2 : (P : ℕ) ∈ Finset.range (⌊y⌋₊ + 1) := Finset.mem_subtype.1 h1
  exact (Nat.le_floor_iff hy).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2))

theorem product_lower_bound_partial_prime_product {a T q' u : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hq' : 1 ≤ q') (hu : 1 ≤ u) :
    a * T ≤ a * T * q' * u := by
  have h0 : 0 ≤ a * T := mul_nonneg ha hT
  have h1 : a * T ≤ a * T * q' := le_mul_of_one_le_right h0 hq'
  exact h1.trans (le_mul_of_one_le_right (h0.trans h1) hu)

def filter_by_product_bound {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes) (j : ℕ) :
    Finset σ :=
  ch.filter fun α => (pp Q j : ℝ) * T * q' α * u ≤ q α

theorem filter_invariant_under_snoc {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes)
    (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    filter_by_product_bound ch T u q q' (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = filter_by_product_bound ch T u q q' Q j := by
  unfold filter_by_product_bound
  rw [pp_snoc_truncation Q P hj]

structure good_function_structure_probabilistic_independence_bounds {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (G : Nat.Primes → Finset σ → Prop)
    (Q : Fin m → Nat.Primes) : Prop where
  inj : Function.Injective Q
  mem : ∀ j, Q j ∈ primes_in_interval_additive_combinatorics_sieve (T / 4) T
  defect_term : ∀ j : Fin m, G (Q j) (filter_by_product_bound ch T u q q' Q j)
  ne : ∀ j : Fin m, (filter_by_product_bound ch T u q q' Q j).Nonempty

theorem log_bound_from_filter {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (valuation_subring_integral : 0 < T)
    (cumulative_implication : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u) (hq' : ∀ α, 1 ≤ q' α)
    (h_log_inverse_eq : ∀ α, Real.log (q α) ≤ z) {Q : Fin m → Nat.Primes} (hQ : ∀ j, Q j ∈ primes_in_interval_additive_combinatorics_sieve (T / 4) T)
    {j : ℕ} (hj : j ≤ m) {α : σ} (hα : α ∈ filter_by_product_bound ch T u q q' Q j) :
    (j : ℝ) + Real.log T ≤ z := by
  have hα' := (Finset.mem_filter.1 hα).2
  have hp0 : (0 : ℝ) < pp Q j := by exact_mod_cast pp_pos Q j
  have hle : (pp Q j : ℝ) * T ≤ q α :=
    (product_lower_bound_partial_prime_product hp0.le valuation_subring_integral.le (by exact_mod_cast hq' α) hu).trans hα'
  have nonvanishing_log_representation := Real.log_le_log (mul_pos hp0 valuation_subring_integral) hle
  rw [Real.log_mul hp0.ne' valuation_subring_integral.ne'] at nonvanishing_log_representation
  have hj' := pp_log_lower_bound Q (fun i => cumulative_implication.trans
    (Real.log_le_log (by linarith) (prime_in_interval_bounds valuation_subring_integral.le (hQ i)).1)) j hj
  linarith [h_log_inverse_eq α]

theorem product_log_bound_partial_prime_product {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (valuation_subring_integral : 0 ≤ T) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (h_log_inverse_eq : ∀ α, Real.log (q α) ≤ z) (hz : 0 ≤ z) {Q : Fin m → Nat.Primes}
    (pair_second_component : ∀ j, ((Q j : ℕ) : ℝ) ≤ T) (kernel_nonzero_2 : ∀ j : Fin m, (filter_by_product_bound ch T u q q' Q j).Nonempty) :
    Real.log (pp Q m) ≤ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pp, hz]
  · obtain ⟨α, hα⟩ := kernel_nonzero_2 ⟨m - 1, by omega⟩
    have hα' := (Finset.mem_filter.1 hα).2
    have hsucc := pp_succ Q (j := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at hsucc
    have hp0 : (0 : ℝ) < pp Q (m - 1) := by exact_mod_cast pp_pos Q _
    have hle : (pp Q m : ℝ) ≤ q α := by
      rw [hsucc, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (pair_second_component _) hp0.le).trans
        ((product_lower_bound_partial_prime_product hp0.le valuation_subring_integral (by exact_mod_cast hq' α) hu).trans hα')
    have hpos : (0 : ℝ) < pp Q m := by exact_mod_cast pp_pos Q m
    exact (Real.log_le_log hpos hle).trans (h_log_inverse_eq α)

theorem choice_exists_for_large_eprime {σ : Type} (ch : Finset σ) (T u z S : ℝ) (q q' : σ → ℕ)
    (G : Nat.Primes → Finset σ → Prop) (valuation_subring_integral : 0 < T) (cumulative_implication : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (h_log_inverse_eq : ∀ α, Real.log (q α) ≤ z) (h_witness_3 : z ≤ S)
    (hS : S * Real.log T ≤ T / 8)
    (top_val_eq : ∀ E : Finset Nat.Primes, (E.card : ℝ) * Real.log T ≤ T / 8 →
      T / 8 ≤ ∑ P ∈ primes_in_interval_additive_combinatorics_sieve (T / 4) T \ E, Real.log P)
    (hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ primes_in_interval_additive_combinatorics_sieve (T / 4) T →
      T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, G P A) :
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes), good_function_structure_probabilistic_independence_bounds ch T u q q' G Q ∧
      ∀ α ∈ ch, ¬ ((pp Q m : ℝ) * T * q' α * u ≤ q α) := by
  classical
  have h_log_bound_139 : 1 ≤ Real.log T := cumulative_implication.trans (Real.log_le_log (by linarith) (by linarith))
  let Pm : ℕ → Prop := fun k => ∃ Q : Fin k → Nat.Primes, good_function_structure_probabilistic_independence_bounds ch T u q q' G Q
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ k, Pm k → k ≤ ⌊z⌋₊ := by
    rintro k ⟨Q, hQ⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · obtain ⟨α, hα⟩ := hQ.ne ⟨k - 1, by omega⟩
      have hb := log_bound_from_filter valuation_subring_integral cumulative_implication hu hq' h_log_inverse_eq hQ.mem (j := k - 1) (by omega) hα
      have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
      exact Nat.le_floor (by linarith)
  have h0 : Pm 0 := ⟨Fin.elim0, ⟨Function.injective_of_subsingleton _, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hspec := Nat.findGreatest_spec (P := Pm) (Nat.zero_le ⌊z⌋₊) h0
  have hgr : ∀ k', Nat.findGreatest Pm ⌊z⌋₊ < k' → k' ≤ ⌊z⌋₊ → ¬ Pm k' :=
    fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest Pm ⌊z⌋₊ = k at hspec hgr
  obtain ⟨Q, hQ⟩ := hspec
  refine ⟨k, Q, hQ, fun α hα hF => ?_⟩
  have norm_bound_2 : α ∈ filter_by_product_bound ch T u q q' Q k := Finset.mem_filter.2 ⟨hα, hF⟩
  have hb := log_bound_from_filter valuation_subring_integral cumulative_implication hu hq' h_log_inverse_eq hQ.mem le_rfl norm_bound_2
  have from_membership : k + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  apply hgr (k + 1) (Nat.lt_succ_self k) from_membership
  let E : Finset Nat.Primes := Finset.univ.image Q
  have hE : (E.card : ℝ) * Real.log T ≤ T / 8 := by
    have h1 : (E.card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans (by simp)
    calc (E.card : ℝ) * Real.log T ≤ S * Real.log T :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ T / 8 := hS
  obtain ⟨P, hPs, hPG⟩ := hG (filter_by_product_bound ch T u q q' Q k) (primes_in_interval_additive_combinatorics_sieve (T / 4) T \ E) Finset.sdiff_subset
    (top_val_eq E hE)
  obtain ⟨hP, h_one_le_prod_2⟩ := Finset.mem_sdiff.1 hPs
  refine ⟨Fin.snoc (α := fun _ => Nat.Primes) Q P, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hij.symm⟩) h_one_le_prod_2
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hij⟩) h_one_le_prod_2
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        rw [hQ.inj hij]
  · intro j
    induction j using Fin.lastCases with
    | last => simpa using hP
    | cast j => simpa using hQ.mem j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.val_last]
      rw [filter_invariant_under_snoc _ _ _ _ _ _ _ le_rfl]
      exact hPG
    | cast j =>
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      rw [filter_invariant_under_snoc _ _ _ _ _ _ _ j.2.le]
      exact hQ.defect_term j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [filter_invariant_under_snoc _ _ _ _ _ _ _ le_rfl]
      exact ⟨α, norm_bound_2⟩
    | cast j =>
      simp only [Fin.val_castSucc]
      rw [filter_invariant_under_snoc _ _ _ _ _ _ _ j.2.le]
      exact hQ.ne j

end partial_prime_product

end spectral_character_approximation
