module
public import Proofs.roth_height_derivations
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

namespace derivation_lie_algebra

section Bracket
variable {K : Type} [Field K] [CharZero K]

theorem derivation_sum_eval_derivation_lie_algebra {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem lie_bracket_smul_left_derivation_lie_algebra (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring

theorem lie_bracket_smul_right_derivation_lie_algebra (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]

theorem span_of_closed_derivations {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    lie_subalgebra_adelic_transcendence_setup (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [lie_bracket_smul_right_derivation_lie_algebra]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [lie_bracket_smul_left_derivation_lie_algebra]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)

end Bracket

theorem complement_embedding {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
    (∀ m, c m ∉ Set.range e) ∧ ∀ l ∉ Set.range e, ∃ m, c m = l := by
  classical
  let S : Finset (Fin s') := (Finset.univ.map e)ᶜ
  have hS : S.card = s' - s := by simp [S, Finset.card_compl]
  let σ := S.equivFinOfCardEq hS
  refine ⟨fun m => (σ.symm m).1, fun m m' hm => σ.symm.injective (Subtype.ext hm), fun m => ?_, fun l hl => ?_⟩
  · have := (σ.symm m).2
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at this
    rintro ⟨k, hk⟩
    exact this k hk
  · refine ⟨σ ⟨l, ?_⟩, by simp⟩
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => hl ⟨k, hk⟩

variable (int_to_real_embedding_periodic_function_fourier : germ_closure_properties_height_bound_roth_theorem_2)
include int_to_real_embedding_periodic_function_fourier

theorem derivation_determined_by_generators (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(int_to_real_embedding_periodic_function_fourier ℚ 𝒢 0 0 0).2.2.1 d, (int_to_real_embedding_periodic_function_fourier ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]

theorem derivations_spanned_by_generators (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(int_to_real_embedding_periodic_function_fourier ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def basis_from_dual_linear_independent (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((int_to_real_embedding_periodic_function_fourier ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (derivations_spanned_by_generators int_to_real_embedding_periodic_function_fourier 𝒢)

theorem derivation_finrank_eq_s (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (basis_from_dual_linear_independent int_to_real_embedding_periodic_function_fourier 𝒢), Fintype.card_fin]

omit int_to_real_embedding_periodic_function_fourier in
def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.ramification_data_heights_valuations_kahler 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.ramification_data_heights_valuations_kahler 𝒢')

omit int_to_real_embedding_periodic_function_fourier in
theorem lift_on_embedded_generators (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]

omit int_to_real_embedding_periodic_function_fourier in
theorem lift_on_non_embedded_generators (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, derivation_sum_eval_derivation_lie_algebra]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]

omit int_to_real_embedding_periodic_function_fourier in
theorem lift_preserves_valuation_bound_derivation_lie_algebra (el : germ_base_case_and_morphism_compatibility) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.constrained_simplex X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.constrained_simplex X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [lift_on_embedded_generators]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [lift_on_non_embedded_generators ε d hl]
    exact recurrence_cost_and_monotonicity.germ_bound_zero hX

theorem lift_commutes_with_j (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(int_to_real_embedding_periodic_function_fourier ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]

theorem lift_uniqueness_derivation_lie_algebra (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine derivation_determined_by_generators int_to_real_embedding_periodic_function_fourier 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, lift_on_embedded_generators]
  · rw [h₂ l hl, lift_on_non_embedded_generators ε d hl]

theorem lift_is_linear {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (lift_uniqueness_derivation_lie_algebra int_to_real_embedding_periodic_function_fourier ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [lift_on_embedded_generators, map_sum]
  · simp [lift_on_non_embedded_generators ε _ hl]

theorem lift_preserves_lie_bracket (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine lift_uniqueness_derivation_lie_algebra int_to_real_embedding_periodic_function_fourier ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, lift_on_embedded_generators, lift_on_embedded_generators, lift_commutes_with_j int_to_real_embedding_periodic_function_fourier,
      lift_commutes_with_j int_to_real_embedding_periodic_function_fourier, map_sub]
  · rw [Derivation.commutator_apply, lift_on_non_embedded_generators ε _ hl, lift_on_non_embedded_generators ε _ hl, map_zero, map_zero,
      sub_zero]

omit int_to_real_embedding_periodic_function_fourier in
theorem derivation_vanishes_on_D_of_T (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d

theorem lift_brackets_non_embedded_D (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine derivation_determined_by_generators int_to_real_embedding_periodic_function_fourier 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, derivation_vanishes_on_D_of_T, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [lift_on_embedded_generators, (ε.deriv _).2 m hm, sub_zero]
  · rw [lift_on_non_embedded_generators ε d hl, map_zero, sub_zero]

theorem D_generators_commute (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  derivation_determined_by_generators int_to_real_embedding_periodic_function_fourier 𝒢' fun l => by
    rw [Derivation.commutator_apply, derivation_vanishes_on_D_of_T, derivation_vanishes_on_D_of_T, sub_zero, Derivation.zero_apply]

theorem embedded_D_equals_lift_D (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine lift_uniqueness_derivation_lie_algebra int_to_real_embedding_periodic_function_fourier ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]

end derivation_lie_algebra

open derivation_lie_algebra in
theorem main_result_height_bound_roth_theorem_7 : derivation_lie_algebra := by
  intro int_to_real_embedding_periodic_function_fourier el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, valuation_condition_reflected_by_injective_ring_hom, complement_embedding_prop, h_complement_emb⟩ := complement_embedding ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => lift_commutes_with_j int_to_real_embedding_periodic_function_fourier ε _ x,
    fun m => (ε.deriv x).2 _ (complement_embedding_prop m), fun i => lift_commutes_with_j int_to_real_embedding_periodic_function_fourier ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (basis_from_dual_linear_independent int_to_real_embedding_periodic_function_fourier 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [derivation_finrank_eq_s int_to_real_embedding_periodic_function_fourier, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((derivations_spanned_by_generators int_to_real_embedding_periodic_function_fourier 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [embedded_D_equals_lift_D int_to_real_embedding_periodic_function_fourier ε, ← hp, lift_is_linear int_to_real_embedding_periodic_function_fourier ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := h_complement_emb l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [derivation_finrank_eq_s int_to_real_embedding_periodic_function_fourier]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact lift_preserves_valuation_bound_derivation_lie_algebra ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((int_to_real_embedding_periodic_function_fourier ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact lift_preserves_valuation_bound_derivation_lie_algebra ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine span_of_closed_derivations v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [lift_preserves_lie_bracket int_to_real_embedding_periodic_function_fourier ε, ← hp, lift_is_linear int_to_real_embedding_periodic_function_fourier ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [lift_brackets_non_embedded_D int_to_real_embedding_periodic_function_fourier ε _ (complement_embedding_prop m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, lift_brackets_non_embedded_D int_to_real_embedding_periodic_function_fourier ε _ (complement_embedding_prop m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [D_generators_commute int_to_real_embedding_periodic_function_fourier]
      exact zero_mem _

end bounded_height_framework.V.height_bound_roth_theorem
