module

public import Proofs.sigma_embedding_invariant
public import Proofs.galois_valuation_combining
public import Proofs.reduction_modulo_prime_power

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.modular_cover_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sigma_modify_embedding_invariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L)

theorem existence_of_modular_cover {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : product_finite_type → vec_mod_q w.D q} {Y : product_finite_type → vec_mod_q w.D q'}
    (hXY : uniform_random_variable (shifted_pair X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.twisted_module_map 1 X, w.twisted_module_map 1 Y] := by
  classical
  let option_option_indexed_nat : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (option_option_indexed_nat α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => vec_mod_q w.D (option_option_indexed_nat α)).symm
  let option_option_family_morphism : ∀ α, product_finite_type → vec_mod_q w.D (option_option_indexed_nat α) := fun α o => e (X o, Y o) α
  have h_last_mul_zero : uniform_random_variable fun o α => option_option_family_morphism α o := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hXY e
  have hQf : ∀ α, Q ≤ option_option_indexed_nat α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.existence_of_modular_bound hP n (ν := Fin 2) (q := option_option_indexed_nat) Q hPQ hQf option_option_family_morphism h_last_mul_zero
  refine ⟨E, ?_⟩
  have hV : (fun α => w.twisted_module_map 1 (option_option_family_morphism α)) = ![w.twisted_module_map 1 X, w.twisted_module_map 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem approximation_shift_sign {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)} {V W V' : product_finite_type → 𝓞 L}
    (hE : w.evasion_condition_field_sieve_construction_2 P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (h : probability_x (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.evasion_condition_field_sieve_construction_2 P n (δ + 2 * ε) (modify_embedding_sigma (w.sieve_map_definition P n s) E) ![V', W] := by
  classical
  unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.evasion_condition_field_sieve_construction_2 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg h
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.sieve_map_definition P n s)
        invFun := F (-w.sieve_map_definition P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.sieve_map_definition P n s) e }
    have hU' : uniform_random_variable (fun o i => E i o) := by convert hU
    convert entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hU' eqv
    rfl
  · have h_tendsto_5 : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | modify_embedding_sigma (w.sieve_map_definition P n s) E (0, τ') o ≠ w.sieve_map_definition P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.sieve_map_definition P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.sieve_map_definition P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, eval_at_point_derivation_wronskian_galois_invariance⟩ := hn
        simp only [modify_embedding_sigma, if_true]
        rw [e0, e1, eval_at_point_derivation_wronskian_galois_invariance, smul_add, smul_mul', h_tendsto_5, map_add, w.reduction_multiplicative_field_sieve_construction hP]
      calc probability_x (fun o => modify_embedding_sigma (w.sieve_map_definition P n s) E (0, τ') o ≠ w.sieve_map_definition P n (τ' • V' o))
          ≤ well_typed_assignment.real (({o | E (0, τ') o ≠ w.sieve_map_definition P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.sieve_map_definition P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ h)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have h_approx_cond_14 : ∀ o, modify_embedding_sigma (w.sieve_map_definition P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [modify_embedding_sigma, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [h_approx_cond_14]
      linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.modular_cover_approximation
