module
public import Proofs.galois_separation_bounds
public import Proofs.reduction_modulo_prime_power
public import Proofs.bilinear_modification_cone
public import Proofs.row_operation_weight_decomp
public import Proofs.entropy_independent_family

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.modular_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def foldr_update {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (val_le_sup : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m :=
  val_le_sup.foldr (fun t F => update_add_multiple_additive_combinatorics_sieve F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem foldr_update_spec {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (val_le_sup : List (L ≃ₐ[ℚ] L)) (hls : val_le_sup.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : product_finite_type) :
    foldr_update j c val_le_sup E (α, t) o =
      if α = none ∧ t ∈ val_le_sup then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction val_le_sup generalizing α t with
  | nil => simp [foldr_update]
  | cons s val_le_sup ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show update_add_multiple_additive_combinatorics_sieve (foldr_update j c val_le_sup E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [update_add_multiple_additive_combinatorics_sieve]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have height_one_spectrum_of_maximal : t ≠ s := fun h => hx (by rw [h])
        simp [height_one_spectrum_of_maximal]
      · simp [hα]

open Classical in
theorem extend_modular_construction (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i))
    (heq : ∀ τ', τ' ≠ approximation_step_frobenius_approximation_convergence → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : w.evasion_condition_field_sieve_construction_2 P n τ E V)
    (u : 𝓞 L) {V₀ : product_finite_type → 𝓞 L} (term_errhno : probability_x (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.omega_is_good.cone_module_from_family P n b E' =
        w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have h_tau0_nonneg : 0 ≤ τ₀ := le_trans (independent_family_measure.nonneg_modular_update_probability _) term_errhno
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.sieve_map_definition P n (t • u)
  let shift_erase : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ approximation_step_frobenius_approximation_convergence)).toList
  have h_prod_bound : shift_erase.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ shift_erase ↔ t ≠ approximation_step_frobenius_approximation_convergence := by intro t; simp [shift_erase]
  let E₁ := update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (c approximation_step_frobenius_approximation_convergence)
  have hsplit : foldr_update j c (shift_erase ++ [approximation_step_frobenius_approximation_convergence]) E = foldr_update j c shift_erase E₁ := by
    simp only [foldr_update, List.foldr_append]
    rfl
  have cubic_diophantine_bound_for_helper_fn : (shift_erase ++ [approximation_step_frobenius_approximation_convergence]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h_prod_bound, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have h_k_exists_2 : ∀ α t o, foldr_update j c shift_erase E₁ (α, t) o =
      if α = none then E (none, t) o + w.sieve_map_definition P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, foldr_update_spec j c _ cubic_diophantine_bound_for_helper_fn]
    by_cases hα : α = none
    · have ht : t ∈ shift_erase ++ [approximation_step_frobenius_approximation_convergence] := by
        by_cases h : t = approximation_step_frobenius_approximation_convergence
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := shift_erase.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => update_add_multiple_additive_combinatorics_sieve F q.1 q.2.1 q.2.2) E₁ = foldr_update j c shift_erase E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, approximation_step_frobenius_approximation_convergence) ∧ q.1 ≠ (some (.inr j), approximation_step_frobenius_approximation_convergence) ∧ q.2.1 ≠ (none, approximation_step_frobenius_approximation_convergence) ∧
      q.2.1 ≠ (some (.inr j), approximation_step_frobenius_approximation_convergence) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have h_place_height : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine h_prod_bound.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : uniform_random_variable fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : uniform_random_variable fun o i => E₁ i o := additive_combinatorics_sieve.shifted_family_is_smooth (by simp) hU' (c approximation_step_frobenius_approximation_convergence)
  have hR := multi_index_bilinear_modification (w.omega_is_good.sys P h7) b hb (i := (none, approximation_step_frobenius_approximation_convergence)) (j := (some (.inr j), approximation_step_frobenius_approximation_convergence)) (by simp) qs
    hoff h_place_height hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨h_shifted_action_data, quadratic_fourier_bound, -⟩ := hR
  refine ⟨foldr_update j c shift_erase E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert h_shifted_action_data
  · cases α with
    | none =>
      have hsub : {o | foldr_update j c shift_erase E₁ (none, t) o ≠ w.sieve_map_definition P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.sieve_map_definition P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.sieve_map_definition P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [h_k_exists_2 none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.reduction_multiplicative_field_sieve_construction hP]
      calc probability_x (fun o => foldr_update j c shift_erase E₁ (none, t) o ≠ w.sieve_map_definition P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = probability_x (fun o => foldr_update j c shift_erase E₁ (none, t) o ≠ w.sieve_map_definition P n (t • V₀ o)) := rfl
        _ ≤ well_typed_assignment.real (({o | E (none, t) o ≠ w.sieve_map_definition P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.sieve_map_definition P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ well_typed_assignment.real ({o | E (none, t) o ≠ w.sieve_map_definition P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.sieve_map_definition P n (t • V (some (.inr j)) o)}) +
            well_typed_assignment.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (well_typed_assignment.real {o | E (none, t) o ≠ w.sieve_map_definition P n (t • V none o)} +
            well_typed_assignment.real {o | E (some (.inr j), t) o ≠ w.sieve_map_definition P n (t • V (some (.inr j)) o)}) +
            well_typed_assignment.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact term_errhno
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : foldr_update j c shift_erase E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [h_k_exists_2 (some γ) t o]
        simp
      show probability_x (fun o => foldr_update j c shift_erase E₁ (some γ, t) o ≠ w.sieve_map_definition P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve w.omega_is_good P h7 n b, additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve w.omega_is_good P h7 n b, quadratic_fourier_bound]

end additive_combinatorics_sieve.Field.field_galois_approximation.modular_construction_bounds
