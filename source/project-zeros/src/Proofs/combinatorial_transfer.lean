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

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H)
    (c : ℕ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.option_bool_fin_pair_type → 𝒜.W) → valuation_and_derivative_properties)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (mk_renaming_perm : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N index_type_third_coproduct : ℕ) (Ψ : ℝ), constraint_satisfaction_property 𝒜.P 𝒜.k 𝒜.f approximation_step_frobenius_approximation_convergence V →
    (∀ k o, with_gamma_bound 𝒜.Γ c (ne k o)) → (∀ o p, with_gamma_bound 𝒜.Γ c (be o · p)) →
    approximation_data_admissible_function_sieve 𝒜 c N (good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence) V (fun ω (a : X → Λ → 𝒜.W) => of_submodule ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, has_exp_sq2_growth (perm_apply_cond g) (be o ω) fun v s => a (ε (o, v)) (mk_renaming_perm v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ index_type_third_coproduct) →
    (∀ ω, good_function_structure_probabilistic_independence_bounds 𝒜.σ₁ approximation_step_frobenius_approximation_convergence ω → ((∑ k, ∑ o, ne k o ω ^ 2 +
      ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : structure_compatibility_and_submodule_decomposition G₁ G → H → Equiv.Perm X') (perm_h : structure_compatibility_and_submodule_decomposition G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      efficient_domain_existence 𝒜 c' (card R) (N + 6 * index_type_third_coproduct) (perm_cond_apply fun k => perm_from_product_equiv ε (pm k) (perm_h k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hc'⟩ := norm (Option (G₁ ⊕ G)) Unit (option_sum_cardinality G₁ G)
    (by rintro (_ | _ | _) <;> simp [option_sum_cardinality, Fintype.card_pos]) c (δ := 1) one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε approximation_step_frobenius_approximation_convergence V ne ce be mk_renaming_perm K N index_type_third_coproduct Ψ hV kernel_nonzero_2 hbe h hK hK' hz hW hΨ =>
    ?_⟩
  have hf : Function.Injective fun k : D => port (k, false) :=
    fun _ _ e => congrArg Prod.fst (port.injective e)
  have e1 : ∀ {γ : Type} (s : D → γ) d k,
      Function.extend (fun k => port (k, false)) s d (port (k, false)) = s k := hf.extend_apply
  have cs : ∀ u, (∃ k, port (k, false) = u) ∨ ∀ {γ : Type} (s : D → γ) d,
      Function.extend (fun k => port (k, false)) s d u = d u :=
    fun u => (Classical.em _).imp id fun hu _ s d => Function.extend_apply' s d u hu
  have implication_chain_3 : ∀ {M : Type} [AddCommMonoid M] (φ : ℕ → M), φ 0 = 0 → ∀ s : D → ℕ,
      ∑ u, φ (Function.extend (fun k => port (k, false)) s 0 u) = ∑ k, φ (s k) := fun φ h0 s =>
    (Fintype.sum_of_injective _ hf _ _
      (fun u hu => by rw [Function.extend_apply' _ _ _ hu]; exact h0)
      fun k => by rw [e1]).symm
  let fl : Equiv.Perm H :=
    Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl D) (Equiv.swap false true)) port
  have hfl : ∀ k, fl (port (k, false)) = port (k, true) := fun k => by
    simp [fl, Equiv.Perm.viaEmbedding_apply]
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let witt_vector_iterated_verschiebung : Option (G₁ ⊕ G) → Bool → X → X :=
    perm_cond_apply fun q => perm_from_product_equiv ε (q.elim pm fun _ => 1) (q.elim fl g)
  let μ : Option (G₁ ⊕ G) → X' × H → (R → F) → tangent_cone_condition 𝒜.z Λ := fun q p ω =>
    (q.elim (Function.extend (fun k => port (k, false)) (ne · p.1 ω) 0 p.2) (be p.1 ω ⟨p.2, ·⟩),
      (false, true), q.elim (Function.extend (fun k => port (k, false)) ce
        (fun u _ j => mk_renaming_perm u ((u, .inl (Classical.arbitrary G₁)), j)) p.2)
        fun i b j => mk_renaming_perm (perm_apply_cond g (p.2, i) b) ((p.2, i), j))
  have hs : ∀ q p ω, (μ q p ω).2.1 = (false, true) := fun _ _ _ => rfl
  have open_ball : ∀ {L : (R → F) → ℕ} C, with_gamma_bound 𝒜.Γ c L →
      with_gamma_bound 𝒜.Γ c fun ω => ((L ω, (false, true), C) : tangent_cone_condition 𝒜.z Λ) :=
    fun C h => h.map fun n => (n, (false, true), C)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (φ : Option (G₁ ⊕ G) → ℕ → M), (∀ q, φ q 0 = 0) →
      ∀ ω, ∑ q, ∑ o, φ q (μ q (ε.symm o) ω).1 =
        ∑ k, ∑ x, φ none (ne k x ω) + ∑ x, ∑ p, φ (some p.2) (be x ω p) := fun φ h0 ω => by
    simp only [Fintype.sum_option, ← ε.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type, μ,
      Option.elim]
    congr 1
    · exact (sum_congr rfl fun x _ => implication_chain_3 _ (h0 _) _).trans sum_comm
    · exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸
    hc' 𝒜 X X R Λ witt_vector_iterated_verschiebung (fun q _ o => μ q (ε.symm o)) K N index_type_third_coproduct (Ψ / (card G₁ * card G)) approximation_step_frobenius_approximation_convergence V hV
      (fun q v => action_map_injective _ q v) ?_ ?_ ?_ hz ?_ ?_⟩
  · rintro ⟨_ | i, -⟩ u
    · rcases cs u with ⟨k, rfl⟩ | hu
      exacts [.inr ⟨k, e1 _ _ _⟩, .inl (hu _ _)]
    · exact .inl rfl
  · intro q _ o
    refine open_ball _ ?_
    generalize ε.symm o = p; obtain ⟨x, u⟩ := p
    rcases q with _ | i
    · rcases cs u with ⟨k, rfl⟩ | hu
      · simpa [e1] using kernel_nonzero_2 k x
      · simp only [Option.elim, hu]; exact with_gamma_bound.const _
    · exact hbe x (u, i)
  · refine h.congr fun ω a => prop_to_field_indicator_iff ⟨fun H => ⟨fun k x j => ?_, fun x ⟨v, i⟩ j => ?_⟩,
      fun H q o b j => ?_⟩
    · simpa [μ, e1, witt_vector_iterated_verschiebung, perm_cond_apply, pm, hfl] using H none (ε (x, port (k, false))) () j
    · simpa [μ, witt_vector_iterated_verschiebung, perm_cond_apply, perm_apply_cond] using H (some i) (ε (x, v)) () j
    · obtain ⟨⟨x, u⟩, rfl⟩ := ε.surjective o
      rcases q with _ | i
      · rcases cs u with ⟨k, rfl⟩ | hu
        · simpa [μ, e1, witt_vector_iterated_verschiebung, perm_cond_apply, pm, hfl] using H.1 k x j
        · simp [μ, hu]
      · simpa [μ, witt_vector_iterated_verschiebung, perm_cond_apply, perm_apply_cond] using H.2 x (u, i) j
  · intro q _ o ω
    generalize ε.symm o = p; obtain ⟨x, u⟩ := p
    rcases q with _ | i
    · rcases cs u with ⟨k, rfl⟩ | hu
      · simpa [μ, e1] using hK k x ω
      · simp [μ, hu]
    · exact hK' x ω (u, i)
  · intro ω hω
    simp only [Fintype.sum_unique]
    rw [hsum (fun _ n => n) fun _ => rfl]
    simpa only [Fintype.sum_prod_type] using hW ω hω
  · intro ω hω
    have h1 : (card G₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : (card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.sum_unique, tangent_cone_condition.step_filtration_upper, hs, Bool.false_eq_true, ↓reduceIte]
    rw [hsum (fun q n => (n : ℝ) ^ 2 / option_sum_cardinality G₁ G q) fun q => by simp]
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (hΨ ω hω) (by positivity))
    simp only [option_sum_cardinality, Option.elim, Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, sum_add_distrib, ← mul_sum, ← sum_div]
    push_cast
    field_simp

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
