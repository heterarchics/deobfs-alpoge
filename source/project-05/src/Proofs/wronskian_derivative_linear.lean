module
public import Proofs.bivariate_poly_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

namespace wronskian_linear_combination

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def derivation_sub_linear_combination {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem matrix_mulvec_eq_linear_combination {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = derivation_sub_linear_combination D φ j c := by
  simp [Matrix.mulVec, dotProduct, derivation_sub_linear_combination, mul_comm]

theorem derivative_of_linear_combination_wronskian_linear_combination {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (derivation_sub_linear_combination D φ j c) =
      derivation_sub_linear_combination D φ j (fun i => D (c i)) + derivation_sub_linear_combination D φ (j + 1) c := by
  simp only [derivation_sub_linear_combination, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem scalar_mul_linear_combination {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    derivation_sub_linear_combination D φ j (fun i => a * c i) = a * derivation_sub_linear_combination D φ j c := by
  simp only [derivation_sub_linear_combination, Finset.mul_sum, mul_assoc]

theorem split_last_index_linear_combination {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    derivation_sub_linear_combination D φ j c =
      derivation_sub_linear_combination D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [derivation_sub_linear_combination, Fin.sum_univ_castSucc]

theorem constant_coefficients_zero_sum_implies_zero_derivative_sum {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : derivation_sub_linear_combination D φ j c = 0 := by
  induction j with
  | zero => simpa [derivation_sub_linear_combination] using h
  | succ j ih =>
    have := derivative_of_linear_combination_wronskian_linear_combination D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [derivation_sub_linear_combination] using this.symm

theorem singular_wronskian_gives_constant_relation : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, kernel_nonzero⟩ := singular_wronskian_gives_constant_relation n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => kernel_nonzero (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, derivation_sub_linear_combination D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [matrix_mulvec_eq_linear_combination D]
          simpa [split_last_index_linear_combination, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, derivation_sub_linear_combination D φ j v = 0 := fun j hj => by
        have := congr_fun boolean_component_weight ⟨j, hj⟩
        rwa [matrix_mulvec_eq_linear_combination D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        cons_le_sum_pairs (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with h_c_def_3
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, derivation_sub_linear_combination D φ j c = 0 := fun j hj => by
        rw [h_c_def_3, scalar_mul_linear_combination, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := derivative_of_linear_combination_wronskian_linear_combination D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [derivation_sub_linear_combination] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end wronskian_linear_combination

open wronskian_linear_combination in
theorem derivation_wronskian_nonsingularity_result : wronskian_linear_combination := by
  intro K _ _ D n φ
  constructor
  · intro h det_bound_divisibility
    obtain ⟨c, hc, hsum, kernel_nonzero⟩ := singular_wronskian_gives_constant_relation D n φ det_bound_divisibility
    exact kernel_nonzero (h c hc hsum)
  · intro det_bound_divisibility c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility (funext fun j => ?_)
    rw [matrix_mulvec_eq_linear_combination D]
    exact constant_coefficients_zero_sum_implies_zero_derivative_sum D φ c hc hsum j

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
