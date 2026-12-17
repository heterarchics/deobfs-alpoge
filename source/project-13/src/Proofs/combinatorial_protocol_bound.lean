module

public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def option_sum_cardinality (G₁ G : Type) [Fintype G₁] [Fintype G] (q : Option (G₁ ⊕ G)) : ℕ :=
  q.elim (card G₁ * card G) (Sum.elim (fun _ => card G) fun _ => card G₁)
abbrev structure_compatibility_and_submodule_decomposition (G₁ G : Type) [Fintype G₁] [Fintype G] := Σ q, Fin (option_sum_cardinality G₁ G q)

namespace sign_decomposition_obstruction
variable {H D G₁ G : Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H) (c : ℕ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → nnreal_weighted_index)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (option_indexed_sequence : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N index_type_third_coproduct : ℕ) (Ψ : ℝ), construction_data_main_estimates_and_descent 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V →
    (∀ k o, with_gamma_bound 𝒜.Γ c (ne k o)) → (∀ o p, with_gamma_bound 𝒜.Γ c (be o · p)) →
    compatible_valuation_family_structure 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V (fun ω (a : X → Λ → 𝒜.W) => ite_one_zero ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, witt_vector_filtration_condition_witt_filtration_ideal_properties (perm_apply_cond g) (be o ω) fun v s => a (ε (o, v)) (option_indexed_sequence v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ index_type_third_coproduct) →
    (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ((∑ k, ∑ o, ne k o ω ^ 2 + ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : structure_compatibility_and_submodule_decomposition G₁ G → H → Equiv.Perm X') (perm_h : structure_compatibility_and_submodule_decomposition G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      efficient_domain_existence 𝒜 c' (card R) (N + 6 * index_type_third_coproduct) (perm_cond_apply fun k => perm_congr_left_right ε (pm k) (perm_h k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm (Option (G₁ ⊕ G)) Unit (option_sum_cardinality G₁ G)
    (by rintro (_ | _ | _) <;> simp [option_sum_cardinality, Fintype.card_pos]) c one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε approximation_step_frobenius_approximation_convergence V ne ce be option_indexed_sequence K N index_type_third_coproduct Ψ hR one_le_I1 three_le_two_pow_I1 h exponential_size_bound product_le_exponential hz hW hΨ => ?_⟩
  have hi : Function.Injective fun k => port (k, false) := fun a b h => by simpa using h
  let fl : Equiv.Perm H := Equiv.Perm.viaEmbedding ((Equiv.refl D).prodCongr (Equiv.swap false true)) port
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let mid : (D → ℕ) → H → bounded_by_m 𝒜.z Λ := fun s u => Function.extend (fun k => port (k, false))
    (fun k => (s k, (false, true), ce k))
    (fun u => (0, (false, true), fun _ j => option_indexed_sequence u ((u, .inl (Classical.arbitrary G₁)), j))) u
  have m1 : ∀ s k, mid s (port (k, false)) = (s k, (false, true), ce k) := fun s k => hi.extend_apply ..
  have double_poly_map : ∀ s u, (¬ ∃ k, port (k, false) = u) →
      mid s u = (0, (false, true), fun _ j => option_indexed_sequence u ((u, .inl (Classical.arbitrary G₁)), j)) :=
    fun s u hu => Function.extend_apply' _ _ _ hu
  have implication_chain_3 : ∀ s (φ : ℕ → ℕ), φ 0 = 0 → ∑ u, φ (mid s u).1 = ∑ k, φ (s k) := fun s φ h =>
    (Fintype.sum_of_injective _ hi _ _ (fun u hu => by rw [double_poly_map s u hu, h]) fun k => by rw [m1]).symm
  have galois_division_valuation : ∀ s u, (mid s u).step_filtration_upper = (mid s u).1 := fun s u => by
    simp only [mid, Function.extend_def]; split_ifs <;> rfl
  have hG : (0 : ℝ) < card G := by exact_mod_cast Fintype.card_pos
  have hG' : (0 : ℝ) < card G₁ := by exact_mod_cast Fintype.card_pos
  have key := hn 𝒜 X X R Λ (perm_cond_apply fun q : Option (G₁ ⊕ G) => perm_congr_left_right ε (q.elim pm fun _ => 1) (q.elim fl g))
    (fun q _ x ω => q.elim (mid (fun k => ne k (ε.symm x).1 ω) (ε.symm x).2) fun i =>
      (be (ε.symm x).1 ω ((ε.symm x).2, i), (false, true),
        fun b j => option_indexed_sequence (perm_apply_cond g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j))) K N index_type_third_coproduct (Ψ / (card G₁ * card G))
    approximation_step_frobenius_approximation_convergence V hR (perm_cond_injective _) ?_ (h.congr fun ω a => ?_) ?_ hz (fun ω hω => ?_) fun ω hω => ?_
  · refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸ key⟩
    rintro ⟨_ | _, _⟩ u
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        exact .inr ⟨k, hi.extend_apply ..⟩
      · exact .inl (Function.extend_apply' _ _ _ hu)
    · exact .inl rfl
  · rintro (_ | i) _ x
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        exact ((one_le_I1 k (ε.symm x).1).map fun s => ((s, (false, true), ce k) : bounded_by_m _ _)).congr fun ω => by
          simp only [Option.elim, ← hk, m1]
      · exact (with_gamma_bound.const _).congr fun ω => double_poly_map (fun k => ne k (ε.symm x).1 ω) _ hu
    · exact (three_le_two_pow_I1 (ε.symm x).1 ((ε.symm x).2, i)).map fun s => ((s, (false, true),
        fun b j => option_indexed_sequence (perm_apply_cond g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j)) : bounded_by_m _ _)
  · simp only [Option.forall, ε.surjective.forall, Prod.forall, Equiv.symm_apply_apply, Option.elim,
      forall_const, sorting_network_permutation_bounds.witt_vector_filtration_condition_witt_filtration_ideal_properties]
    refine prop_to_field_indicator_iff (and_congr ⟨fun H k o => ?_, fun H o u => ?_⟩ ?_)
    · simpa [m1, pm, fl, perm_cond_apply, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H o (port (k, false))
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        simpa [m1, pm, fl, perm_cond_apply, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H k o
      · simp [double_poly_map _ _ hu]
    · simp only [perm_cond_apply, Bool.cond_true, Bool.cond_false, perm_congr_left_right_apply, perm_apply_cond, id]
      exact ⟨fun H o u i => H i o u, fun H i o u => H o u i⟩
  · rintro (_ | i) _ x ω
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        simpa only [Option.elim, ← hk, m1] using exponential_size_bound ..
      · simp [double_poly_map _ _ hu]
    · exact product_le_exponential ..
  · refine le_trans (le_of_eq ?_) (hW ω hω)
    simp only [Fintype.sum_option, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique]
    congr 1
    · rw [sum_comm (s := (univ : Finset D))]
      exact sum_congr rfl fun o _ => implication_chain_3 _ id rfl
    · rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_comm
  · have drop_first_var_aeval := hΨ ω hω
    have ceiling_quotient_formula : ∑ o, ∑ u, ((mid (fun k => ne k o ω) u).step_filtration_upper : ℝ) ^ 2 = ∑ k, ∑ o, (ne k o ω : ℝ) ^ 2 := by
      rw [sum_comm (s := (univ : Finset D))]
      refine sum_congr rfl fun o _ => ?_
      simp only [galois_division_valuation]
      exact_mod_cast implication_chain_3 _ (· ^ 2) rfl
    have degree_formula_local_embedding_approximation : ∀ {T : Type} [Fintype T] (φ : X' → H → T → ℝ),
        ∑ o, ∑ u, ∑ i, φ o u i = ∑ i, ∑ o, ∑ u, φ o u i := fun φ => by
      rw [sum_comm (t := (univ : Finset X'))]
      exact sum_congr rfl fun o _ => sum_comm
    push_cast at drop_first_var_aeval
    simp only [sum_add_distrib, ← mul_sum] at drop_first_var_aeval
    rw [degree_formula_local_embedding_approximation, degree_formula_local_embedding_approximation, ← ceiling_quotient_formula] at drop_first_var_aeval
    simp only [Fintype.sum_option, Fintype.sum_sum_type, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique, ← sum_div, option_sum_cardinality, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
    simp only [bounded_by_m.step_filtration_upper, Bool.false_eq_true, ite_false] at drop_first_var_aeval ⊢
    rw [div_add_div _ _ hG.ne' hG'.ne', mul_comm (card G : ℝ) (card G₁), ← add_div]
    gcongr ?_ / _
    linarith

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
