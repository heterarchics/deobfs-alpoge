module

public import Proofs.graded_ring_sl2_structure
public import Proofs.stabilizer_subalgebra

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_2
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem linear_independence_of_powers_probabilistic_independence_bounds [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure quantum_group_data (G : orthogonal_decomposition_probabilistic_independence_bounds M) (ε : ℤ) (U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (u : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  main_existence_theorem_homogeneous_approximation_4 : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem graded_ring_structure_probabilistic_independence_bounds.positive_sign_instance (S : graded_ring_structure_probabilistic_independence_bounds M) : quantum_group_data S.toorthogonal_decomposition_probabilistic_independence_bounds 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.natDegree_le_bound]
  main_existence_theorem_homogeneous_approximation_4 α i l := by rw [one_mul, S.pi_mul_u_pi]
  off α i j h := S.update_preserves_domain α i j (by omega)
  add := S.unit_val_mul

theorem graded_ring_structure_probabilistic_independence_bounds.negative_sign_instance (S : graded_ring_structure_probabilistic_independence_bounds M) : quantum_group_data S.toorthogonal_decomposition_probabilistic_independence_bounds (-1) S.V S.v where
  sign := .inr rfl
  zero := S.V_at_zero_is_zero_cone_energy_and_norm_expansion
  deg i l := by simpa using S.pi_commute (i + -1 * l) l
  main_existence_theorem_homogeneous_approximation_4 α i l := by simpa using S.pi_mul_v_pi_eq α (i + -1 * l) l
  off α i j h := S.h_cross_term_zero α i j (by omega)
  add := S.additive_2

namespace quantum_group_data
variable {G : orthogonal_decomposition_probabilistic_independence_bounds M} {ε : ℤ} {U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {u : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : quantum_group_data G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | independent_on_Z
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg independent_on_Z]
    rcases h.sign with rfl | rfl <;> ring

theorem const_map_witt_vector_valuation_filtration_2 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.main_existence_theorem_homogeneous_approximation_4 α i 0

theorem additive_pair_u_zero : u 0 = 1 := by
  refine G.cancel_pi_left_right fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.greedy_orthogonal_outside i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.const_map_witt_vector_valuation_filtration_2, G.idem]
    · rw [h.main_existence_theorem_homogeneous_approximation_4, zero_pow l.succ_ne_zero, zero_smul, G.greedy_orthogonal_outside]
      rcases h.sign with rfl | rfl <;> omega

def mem_and_inv_mem_implies_reduction_nonzero (α : K) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.additive_pair_u_zero]
  inv_val := by rw [← h.add, neg_add_cancel, h.additive_pair_u_zero]

theorem unit_of_embedding_mul (α β : K) : h.mem_and_inv_mem_implies_reduction_nonzero (α + β) = h.mem_and_inv_mem_implies_reduction_nonzero α * h.mem_and_inv_mem_implies_reduction_nonzero β := Units.ext (h.add α β)

theorem unit_zero_equals_one : h.mem_and_inv_mem_implies_reduction_nonzero 0 = 1 := Units.ext h.additive_pair_u_zero

theorem valuation_of_negation_is_inverse (α : K) : h.mem_and_inv_mem_implies_reduction_nonzero (-α) = (h.mem_and_inv_mem_implies_reduction_nonzero α)⁻¹ := Units.ext rfl

theorem commute_twist {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.fin_succ_is_type_fn τ * u (α * t) = u α * G.fin_succ_is_type_fn τ := by
  refine G.cancel_pi_left_right fun i j => ?_
  rw [G.pi_mul_sum_left, G.pi_mul_sum_right]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.main_existence_theorem_homogeneous_approximation_4, h.main_existence_theorem_homogeneous_approximation_4, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem stab_u {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.stab_of_conjugates_with_pi (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.zero_2 T
  · rw [h.main_existence_theorem_homogeneous_approximation_4]
    exact ((hU l).mul (hπ _)).smul _

theorem banded_product_preserves_banded (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.product_expansion_via_structure_constants ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.main_existence_theorem_homogeneous_approximation_4, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.main_existence_theorem_homogeneous_approximation_4, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.right_cancellation_2 fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := linear_independence_of_powers_probabilistic_independence_bounds (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.banded_product_preserves_banded α 1 i (l + m)
    rw [← h.add, h.main_existence_theorem_homogeneous_approximation_4, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem sup_decomposition (s : Set ℤ) :
    ⨆ i, ((G.stab_sup_pi s).map_algEndo (u 1)).map_algEndo (G.π i) = ⨆ l ∈ s, ⨆ m, implies_of_pred (U m * G.π l) := by
  simp only [← Sub.map_algEndo_mul]
  simp only [G.stab_sup_action]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, stab_zero_is_bot]
      exact bot_le
    · rw [h.main_existence_theorem_homogeneous_approximation_4]
      exact (stab_scalar_le _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => implies_of_pred (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.main_existence_theorem_homogeneous_approximation_4, one_pow, one_smul]

theorem stab_of_supremum_over_indexed_family [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, implies_of_pred (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, implies_of_pred (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, implies_of_pred (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, implies_of_pred (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => implies_of_pred (U m * G.π l)) m)
  simp only [Stab, finite_strict_complete_distance.sub_map_iSup, ← support_mul_anti_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.pi_mul_orthogonality_filtration_shift_and_stabilization_2]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, stab_zero_is_bot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (stab_scalar_le _ _).trans (le l hl _)
end quantum_group_data
end entropy_decomposition_determinant.probabilistic_independence_bounds
