module
public import Proofs.sl2_filtered_module
public import Proofs.valuation_stabilizer_algebra

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_4
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem linear_independence_vandermonde [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K (c l)).1 fun φ => ?_
  have hp : ∑ k ∈ Finset.range n, Polynomial.C (φ (c k)) * Polynomial.X ^ k = 0 := Polynomial.funext fun α => by
    have := congrArg φ (h α)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have := congrArg (Polynomial.coeff · l) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hl] using this

structure quantum_group_data (G : orthogonal_decomposition_probabilistic_independence_bounds M) (ε : ℤ) (U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (u : K → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  block_diagonal_matrix_house_bound_infrastructure : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem filtered_module_structure.u_one_sign_condition (S : filtered_module_structure M) : quantum_group_data S.toorthogonal_decomposition_probabilistic_independence_bounds 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by simpa using S.natDegree_le_bound i l
  block_diagonal_matrix_house_bound_infrastructure α i l := by simpa using S.pi_mul_u_pi α i l
  off α i j hij := S.update_preserves_domain α i j (by omega)
  add := S.unit_val_mul

theorem filtered_module_structure.v_minus_one_sign_condition (S : filtered_module_structure M) : quantum_group_data S.toorthogonal_decomposition_probabilistic_independence_bounds (-1) S.V S.v where
  sign := .inr rfl
  zero := S.V_at_zero_is_zero_cone_energy_and_norm_expansion
  deg i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.pi_commute (i - l) l
  block_diagonal_matrix_house_bound_infrastructure α i l := by
    rw [neg_one_mul, ← sub_eq_add_neg]
    simpa using S.pi_mul_v_pi_eq α (i - l) l
  off α i j hij := S.h_cross_term_zero α i j (by omega)
  add := S.additive_2

namespace quantum_group_data
variable {G : orthogonal_decomposition_probabilistic_independence_bounds M} {ε : ℤ} {U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {u : K → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : quantum_group_data G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases h.sign with rfl | rfl
  · exact if hj : j < i then .inl (by omega) else .inr ⟨(j - i).toNat, by omega⟩
  · exact if hj : i < j then .inl (by omega) else .inr ⟨(i - j).toNat, by omega⟩

private theorem epsilon_squared_eq_one : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> rfl

private theorem epsilon_shift_nonzero (i : ℤ) {l : ℕ} (hl : 0 < l) : i ≠ i + ε * l := by rcases h.sign with rfl | rfl <;> omega

theorem pi_conjugates_u (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by simpa [h.zero, G.idem] using h.block_diagonal_matrix_house_bound_infrastructure α i 0

theorem transfer_u_zero : u 0 = 1 := G.pi_separation_implies_eq fun a b => by
  rw [mul_one, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · rw [h.off 0 a b hab, ite_eq_right]
    rintro rfl
    simp at hab
  · rcases l.eq_zero_or_pos with rfl | hl
    · simpa [h.zero, G.idem] using h.block_diagonal_matrix_house_bound_infrastructure 0 a 0
    · rw [h.block_diagonal_matrix_house_bound_infrastructure, zero_pow hl.ne', zero_smul, ite_eq_right (h.epsilon_shift_nonzero a hl)]

def stdBasis_x (α : K) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.transfer_u_zero]
  inv_val := by rw [← h.add, neg_add_cancel, h.transfer_u_zero]

theorem unit_of_embedding_mul (α β : K) : h.stdBasis_x (α + β) = h.stdBasis_x α * h.stdBasis_x β := Units.ext (h.add α β)

theorem unit_zero_equals_one : h.stdBasis_x 0 = 1 := Units.ext h.transfer_u_zero

theorem h_neg_alpha_inverse (α : K) : h.stdBasis_x (-α) = (h.stdBasis_x α)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.unit_of_embedding_mul, neg_add_cancel, h.unit_zero_equals_one])

theorem commutation_with_twisted_tau {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.of_Over_pair τ * u (α * t) = u α * G.of_Over_pair τ := G.pi_separation_implies_eq fun a b => by
  rw [G.pi_mul_sum_left, G.pi_mul_char_shift]
  rcases h.cases a b with hab | ⟨l, rfl⟩
  · simp [h.off _ a b hab]
  · rw [h.block_diagonal_matrix_house_bound_infrastructure, h.block_diagonal_matrix_house_bound_infrastructure, hτ, smul_smul, smul_smul]
    congr 1
    ring

theorem stab_u_alpha {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T :=
  G.stab_conjugation_implies_stab fun i j => by
    rcases h.cases i j with hij | ⟨l, rfl⟩
    · rw [h.off α i j hij]
      exact Stab.zero_2 T
    · rw [h.block_diagonal_matrix_house_bound_infrastructure]
      exact ((hU l).mul (hπ _)).smul _

theorem block_diag_mul_house_bound_infrastructure (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Set.InjOn (fun l : ℕ => i + ε * l) (Finset.range (n + 1)) := fun a _ b _ e => by
    have := congrArg (ε * ·) (add_left_cancel e)
    simp only [← mul_assoc, h.epsilon_squared_eq_one, one_mul] at this
    exact_mod_cast this
  have side : ∀ m ∉ (Finset.range (n + 1)).image (fun l : ℕ => i + ε * l),
      G.π i * u α * G.π m = 0 ∨ G.π m * (u β * G.π (i + ε * n)) = 0 := fun m hm => by
    rcases h.cases i m with hm' | ⟨l, rfl⟩
    · exact .inl (h.off α i _ hm')
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      have e : ε * (i + ε * n - (i + ε * l)) = (n : ℤ) - l := by
        linear_combination (↑n - ↑l : ℤ) * h.epsilon_squared_eq_one
      exact .inr (by rw [← mul_assoc]; exact h.off β _ _ (by rw [e]; omega))
  rw [← mul_assoc, mul_assoc _ (u β), G.finite_sum_decomposition_peeling_divided_power_structure _ side, Finset.sum_image inj]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : i + ε * n = i + ε * l + ε * ↑(n - l) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    ring
  have h2 := h.block_diagonal_matrix_house_bound_infrastructure β (i + ε * l) (n - l)
  rw [← e] at h2
  calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
      = (G.π i * u α * G.π (i + ε * l)) * (G.π (i + ε * l) * u β * G.π (i + ε * n)) := by
        conv_lhs => rw [← G.idem (i + ε * l)]
        simp only [mul_assoc]
    _ = _ := by
      rw [h.block_diagonal_matrix_house_bound_infrastructure, h2, smul_mul_smul_comm, mul_assoc (U l), ← mul_assoc (G.π _), h.deg, ← e,
        mul_assoc (U _), G.idem]
      simp only [mul_assoc]

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := G.right_cancellation_generators fun b => by
  obtain ⟨i, rfl⟩ : ∃ i, b = i + ε * ↑(l + m) := ⟨b - ε * ↑(l + m), by ring⟩
  have hsum : ∀ α : K, ∑ k ∈ Finset.range (l + m + 1),
      α ^ k • (U k * U (l + m - k) * G.π (i + ε * ↑(l + m)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * ↑(l + m)))) = 0 := fun α => by
    have e1 := h.block_diag_mul_house_bound_infrastructure α 1 i (l + m)
    rw [← h.add, h.block_diagonal_matrix_house_bound_infrastructure, add_pow] at e1
    simp only [one_pow, mul_one, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, smul_smul] at e1 ⊢
    rw [← e1, sub_self]
  have := linear_independence_vandermonde hsum (l := l) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add, sub_eq_zero] at this
  rw [this, smul_mul_assoc]

theorem sup_pi_u_decomposition (s : Set ℤ) :
    ⨆ i, ((G.div_nat_map s).sub_map_by_endomorphism (u 1)).sub_map_by_endomorphism (G.π i) = ⨆ l ∈ s, ⨆ m, sub_of_unit (U m * G.π l) := by
  simp only [G.apply_eq_sup, finite_strict_complete_distance.seminorm_iSup_eq_iSup, ← support_mul_anti_mul, ← mul_assoc]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_)
    (iSup₂_le fun l hl => iSup_le fun k => ?_)
  · rcases h.cases i l with zero_set_degree_bound_degree_bounds_and_linear_dependence | ⟨k, rfl⟩
    · rw [h.off 1 i _ zero_set_degree_bound_degree_bounds_and_linear_dependence, valuation_zero_is_bot]
      exact bot_le
    · rw [h.block_diagonal_matrix_house_bound_infrastructure, one_pow, one_smul]
      exact le_iSup₂_of_le _ hl (le_iSup_of_le k le_rfl)
  · have := h.block_diagonal_matrix_house_bound_infrastructure 1 (l - ε * k) k
    rw [sub_add_cancel, one_pow, one_smul] at this
    exact le_iSup_of_le (l - ε * k) (le_iSup₂_of_le l hl (congrArg sub_of_unit this).ge)

theorem stab_sup_U_pi [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, sub_of_unit (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, sub_of_unit (U m * G.π l)) := by
  simp only [Stab, finite_strict_complete_distance.seminorm_iSup_eq_iSup, ← support_mul_anti_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_,
    fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
    split_ifs with e
    · rw [e]
      exact le_iSup₂_of_le l hl (le_iSup_of_le m le_rfl)
    · rw [mul_zero, valuation_zero_is_bot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (valuation_smul_le_probabilistic_independence_bounds _ _).trans (le_iSup₂_of_le l hl (le_iSup_of_le (k + m) le_rfl))
end quantum_group_data
end entropy_decomposition_determinant.probabilistic_independence_bounds
