import Proofs.height_bound_constructions

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

namespace problem_data_encoding

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def extract_tuple_from_config (κ : reduction_problem_data σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem encode_problem_data_injective : Function.Injective (extract_tuple_from_config : reduction_problem_data σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [extract_tuple_from_config, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def bounded_config_finset (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem config_tuple_in_bounded_finset {W : ℕ} {κ : reduction_problem_data σ s s' r} (h : κ.bounded_error_term W) :
    extract_tuple_from_config κ ∈ bounded_config_finset σ s s' r W := by
  simp only [bounded_config_finset, extract_tuple_from_config, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
    Finset.mem_Icc, true_and, and_true]
  intro l
  have := h.1 l
  omega

theorem perm_count_factorial_bound : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem bounded_config_finset_cardinality_bound (W : ℕ) : (bounded_config_finset σ s s' r W).card ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_card_icc : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_card_icc, Finset.prod_const, Finset.card_univ, hN]
  simp only [bounded_config_finset, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := perm_count_factorial_bound (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold degree_bound_formula_height_bound_main_4
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end problem_data_encoding

open problem_data_encoding in
theorem construction_count_finiteness_trivial : problem_data_encoding := by
  intro σ _ _ s s' r W
  have hsub : extract_tuple_from_config '' {κ : reduction_problem_data σ s s' r | κ.bounded_error_term W} ⊆ ↑(bounded_config_finset σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact config_tuple_in_bounded_finset hκ
  have hinj : Set.InjOn extract_tuple_from_config {κ : reduction_problem_data σ s s' r | κ.bounded_error_term W} := encode_problem_data_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (extract_tuple_from_config '' {κ : reduction_problem_data σ s s' r | κ.bounded_error_term W}).ncard ≤
        (↑(bounded_config_finset σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (bounded_config_finset σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W := bounded_config_finset_cardinality_bound W

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
