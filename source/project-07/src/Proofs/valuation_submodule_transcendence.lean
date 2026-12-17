module
public import Proofs.counting_bound_height

public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open Module Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler

variable {K : Type} [Field K] [Algebra ℚ K]

private def integral_pair_set (s : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (s ∈ O → f ∈ O) ∧ (s ∉ O → f / s ^ n ∈ O)}
  add_mem' {f g} hf hg O hO := ⟨fun h => add_mem ((hf O hO).1 h) ((hg O hO).1 h),
    fun h => by rw [add_div]; exact add_mem ((hf O hO).2 h) ((hg O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => zero_mem O, fun _ => by rw [zero_div]; exact zero_mem O⟩
  smul_mem' c f hf O hO := by
    simp only [Algebra.smul_def, mul_div_assoc]
    exact ⟨fun h => mul_mem (hO c) ((hf O hO).1 h), fun h => mul_mem (hO c) ((hf O hO).2 h)⟩

private lemma filtered_submodule_membership_iff (s f : K) (n : ℕ) : f ∈ integral_pair_set s n ↔ ∀ O : ValuationSubring K,
    (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (s ∉ O ∧ f / s ^ n ∈ O) := by
  refine ⟨fun hf O hO => ?_, fun hf O hO => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases hs : s ∈ O
    · exact Or.inl ((hf O hO).1 hs)
    · exact Or.inr ⟨hs, (hf O hO).2 hs⟩
  · exact (hf O hO).resolve_right fun h => h.1 hs
  · rcases hf O hO with h | h
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem h (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) n)
    · exact h.2

private lemma aeval_maps_into_submodule (s : K) (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) :
    aeval s p ∈ integral_pair_set s n := by
  have hd : p.natDegree < n + 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
      exact_mod_cast hp
  intro O hO
  rw [aeval_eq_sum_range' hd]
  refine ⟨fun hs => sum_mem fun i _ => ?_, fun hs => ?_⟩
  · rw [Algebra.smul_def]
    exact mul_mem (hO _) (pow_mem hs i)
  · have hs0 : s ≠ 0 := fun h => hs (h ▸ zero_mem O)
    rw [Finset.sum_div]
    refine sum_mem fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, mul_div_assoc, div_eq_mul_inv, mul_comm (s ^ i), ← inv_pow_sub₀ hs0 hi]
    exact mul_mem (hO _) (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) _)

private def apply_derivations_map (s : K) (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] integral_pair_set s n :=
  LinearMap.codRestrict (integral_pair_set s n) ((aeval s).toLinearMap ∘ₗ (degreeLT ℚ (n + 1)).subtype)
    fun p => aeval_maps_into_submodule s n p p.2

private lemma eval_map_injective_for_transcendental {s : K} (hs : Transcendental ℚ s) (n : ℕ) : Function.Injective (apply_derivations_map s n) := by
  intro p q h
  apply Subtype.ext
  exact transcendental_iff_injective.mp hs (congrArg Subtype.val h)

private lemma finrank_degree_lt_eq_succ (n : ℕ) : finrank ℚ (degreeLT ℚ (n + 1)) = n + 1 := by
  rw [(degreeLTEquiv ℚ (n + 1)).finrank_eq, finrank_fin_fun]

private lemma adjoin_eq_top_implies_transcendental {s : K} (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K) (hs : ℚ⟮s⟯ = ⊤) :
    Transcendental ℚ s := by
  obtain ⟨⟨t, ht, -⟩, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hK
  intro halg
  obtain ⟨c, hc⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat s halg
  have hbot : ℚ⟮s⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have htop : t ∈ (⊥ : IntermediateField ℚ K) := hbot ▸ hs ▸ mem_top
  obtain ⟨d, rfl⟩ := mem_bot.mp htop
  exact ht (isAlgebraic_algebraMap d)

theorem valuation_submodule_rank_implies_transcendence_degree_zero (degree_plus_one_le_val_plus_bound : valuation_submodule_rank_formula_heights_valuations_kahler) : transcendence_degree_zero_condition := by
  intro K _ _ s hK hs
  have pred_trace := adjoin_eq_top_implies_transcendental hK hs
  obtain ⟨n₀, hn₀⟩ := degree_plus_one_le_val_plus_bound ℚ K hK s pred_trace
  set n := max n₀ (kaehler_differential_rank ℚ K) with hn
  have key := hn₀ n (le_max_left _ _) (integral_pair_set s n) fun f => filtered_submodule_membership_iff s f n
  rw [finrank_eq_one_iff_eq_top.mpr hs, mul_one] at key
  have hg : kaehler_differential_rank ℚ K ≤ n := le_max_right _ _
  have hpos : 0 < finrank ℚ (integral_pair_set s n) := by omega
  have : FiniteDimensional ℚ (integral_pair_set s n) := Module.finite_of_finrank_pos hpos
  have hle := LinearMap.finrank_le_finrank_of_injective (eval_map_injective_for_transcendental pred_trace n)
  rw [finrank_degree_lt_eq_succ] at hle
  omega

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
