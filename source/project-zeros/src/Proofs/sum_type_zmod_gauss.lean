module

public import Proofs.crt_zmod_pair_embedding
public import Proofs.modular_shift_maps
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def right_injections_finset (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def extend_q_by_qprime (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance extend_q_by_qprime_nezero {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (extend_q_by_qprime q q' α) := by
  cases α <;> simp only [extend_q_by_qprime, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def sum_type_zmod_inclusion (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem zmod_val_roundtrip_nat {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem inl_eval (i : σ₁) (l : Fin N) :
    combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [combined_modulus, right_injections_finset]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem modulus_inr_eq_qprime (i : σ₀) (l : Fin N) :
    combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (Sum.inr i, l) = q' i := by
  simp [combined_modulus, right_injections_finset, extend_q_by_qprime]

private def sum_type_zmod_projection (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def zmod_sum_type_equiv :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') k) where
  toFun := sum_type_zmod_inclusion N q q'
  invFun := sum_type_zmod_projection N q q'
  left_inv p := Prod.ext (funext fun k => zmod_val_roundtrip_nat (inl_eval N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => zmod_val_roundtrip_nat (modulus_inr_eq_qprime N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact zmod_val_roundtrip_nat (inl_eval N q q' i l) (b (Sum.inl i, l))
    · exact zmod_val_roundtrip_nat (modulus_inr_eq_qprime N q q' i l) (b (Sum.inr i, l))

theorem sum_type_zmod_isometry : uniform_fiber_cardinality (sum_type_zmod_inclusion N q q') :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (zmod_sum_type_equiv N q q')

def map_box_to_summand {w : main_construction_data_additive_combinatorics_sieve} (ceiling_of_N : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (ceiling_of_N α)]
    (y : approximation_data_field_sieve_construction w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    approximation_data_field_sieve_construction w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (preimage_2 (sum_type_zmod_inclusion N q q') (sum_type_zmod_isometry N q q')
    (lifted_approximation_map N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y ρ))

variable {N}

def extend_by_zero_to_sum {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def zmod_add_projection {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions
