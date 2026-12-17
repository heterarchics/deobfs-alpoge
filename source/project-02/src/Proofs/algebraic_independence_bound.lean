module
public import Proofs.growth_function_iterates

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace prop_with_bound_and_opaque_hypotheses

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure b P) : bounded_height_number_field_structure b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem bounded_composition_injective {κ ι K : Type} [CommRing K] {g : ℕ} {y : ι → K} {φ : κ → ι}
    (hφ : Function.Injective φ) {x : K} (h : bounded_dependence_with_constant g (y ∘ φ) x) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := h
  have heq : (fun o : Option ι => o.elim x y) ∘ Option.map φ = fun o => o.elim x (y ∘ φ) := by
    funext o
    cases o <;> rfl
  refine ⟨rename (Option.map φ) H, fun h0 => h_alg_indep_apply (rename_injective _ (Option.map_injective hφ) ?_),
    height_rename_injective_number_field_approximation_and_witt_vectors (Option.map_injective hφ) h_second_component_24, ?_⟩
  · rw [h0, map_zero]
  · rw [aeval_rename, heq]
    exact hH

private theorem algebraic_independence_subset {M ι κ : Type} [Field M] [CharZero M] {O : ValuationSubring M} {S S' : Set M}
    {ξ : ι → M} {index_map_2 : κ → M} {R : Subalgebra ℚ M} (h : full_reduction_structure_axioms O S ξ R) (hS : S' ⊆ S)
    (hξ : ∀ j, ∃ l, ξ j = index_map_2 l) : full_reduction_structure_axioms O S' index_map_2 R := by
  obtain ⟨hfg, hO, hmem, hD⟩ := h
  refine ⟨hfg, hO, fun s hs => hmem s (hS hs), fun D norm_sum_pos => ?_⟩
  obtain ⟨h₁, h₂⟩ := hD D fun j => by
    obtain ⟨l, hl⟩ := hξ j
    rw [hl]
    exact norm_sum_pos l
  exact ⟨h₁, fun s hs => h₂ s (hS hs)⟩

private theorem mem_submodule_bot_iff {M σ : Type} [Field M] [CharZero M] [IsEmpty σ] {g : ℕ} {w : σ → M} {x : M}
    (h : bounded_rational_expression g w x) : x ∈ (⊥ : Subalgebra ℚ M) := by
  obtain ⟨A, B, -, -, hB, hAB⟩ := h
  rw [eq_C_of_isEmpty A, eq_C_of_isEmpty B, aeval_C, aeval_C] at *
  simp only [algebraMap_int_eq, eq_intCast] at hB hAB
  have hx : x = ((A.coeff 0 / B.coeff 0 : ℚ) : M) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact hAB)
  rw [hx]
  exact Algebra.mem_bot.2 ⟨_, eq_ratCast _ _⟩

private theorem empty_index_independence_trivial {M σ ι : Type} [Field M] [CharZero M] [IsEmpty σ] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O) (g : ℕ) (w : σ → M) (ξ : ι → M) :
    full_reduction_structure_axioms O {x | bounded_rational_expression g w x} ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ M M) (r : M), r ∈ (⊥ : Subalgebra ℚ M) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ => mem_submodule_bot_iff hs, fun D _ => ⟨fun r hr => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (mem_submodule_bot_iff hs), zero_div]
    exact isIntegral_zero

end prop_with_bound_and_opaque_hypotheses

open prop_with_bound_and_opaque_hypotheses in
theorem main_result_184 : transcendence_degree_height_bounds.prop_with_bound_and_opaque_hypotheses := by
  intro a G G' hG hG' hAlg h_invariant_2 M _ _ _ O n g t hq ht hn
  classical
  have derivation_coefficient_uniqueness : ∀ k ≤ n, ∀ h, ∃ (α : Fin n → M) (R : Subalgebra ℚ M),
      (∀ j : Fin n, (j : ℕ) < k →
        bounded_dependence_with_constant (G^[2 * k] h) (fun l : {l : Fin n // (l : ℕ) < j} => t l) (α j)) ∧
      full_reduction_structure_axioms O {x | bounded_dependence_with_constant h (fun l : {l : Fin n // (l : ℕ) < k} => t l) x}
        (fun l : {l : Fin n // (l : ℕ) < k} => t l - α l) R := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have : IsEmpty {l : Fin n // (l : ℕ) < 0} := ⟨fun l => Nat.not_lt_zero _ l.2⟩
      obtain ⟨R, hR⟩ := hAlg M {l : Fin n // (l : ℕ) < 0} {l : Fin n // (l : ℕ) < 0} O n h t Subtype.val
        (fun l => t l - (0 : Fin n → M) l) ⊥ hq ht hn Subtype.val_injective (empty_index_independence_trivial O hq _ _ _)
      exact ⟨0, R, fun j hj => absurd hj (Nat.not_lt_zero _), hR⟩
    | succ k ih =>
      intro hk h
      obtain ⟨α, R, distance_triangle_ineq, hR⟩ := ih (by omega) (G (G h))
      let ceil_t_pow : Fin n := ⟨k, by omega⟩
      let e : Option {l : Fin n // (l : ℕ) < k} → Fin n := fun o => o.elim ceil_t_pow Subtype.val
      have he : Function.Injective e := by
        rintro (_ | a) (_ | b) hab
        · rfl
        · have : k = (b : Fin n) := congrArg Fin.val hab
          exact absurd b.2 (by omega)
        · have : ((a : Fin n) : ℕ) = k := congrArg Fin.val hab
          exact absurd a.2 (by omega)
        · exact congrArg some (Subtype.ext hab)
      obtain ⟨β, R₁, hβ, hR₁⟩ := h_invariant_2 M {l : Fin n // (l : ℕ) < k} {l : Fin n // (l : ℕ) < k} O (G h) (t ∘ e)
        (fun l => t l - α l) R (ht.1.comp e he) hR
      obtain ⟨R₂, hR₂⟩ := hAlg M _ _ O n h t e _ R₁ hq ht hn he hR₁
      refine ⟨Function.update α ceil_t_pow β, R₂, fun j hj => ?_, algebraic_independence_subset hR₂ ?_ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (fun h' => by rw [h'] at hj; exact lt_irrefl _ hj)]
          have hsize : G^[2 * (k + 1)] h = G^[2 * k] (G (G h)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rfl
          rw [hsize]
          exact distance_triangle_ineq j hj
        · have hj' : j = ceil_t_pow := Fin.ext hj
          subst hj'
          rw [Function.update_self]
          exact evaluation_divisibility_monotone (hG.iterate_monotone_teichmuller_lift_construction_3 (i := 2) (by omega) le_rfl) hβ
      · intro x hx
        let φ : {l : Fin n // (l : ℕ) < k + 1} → Option {l : Fin n // (l : ℕ) < k} :=
          fun l => if hl : (l : ℕ) < k then some ⟨l, hl⟩ else none
        have phi_decomposition : ∀ l, e (φ l) = l := by
          intro l
          simp only [φ]
          split_ifs with hl
          · rfl
          · show ceil_t_pow = (l : Fin n)
            exact Fin.ext (show k = ((l : Fin n) : ℕ) by have := l.2; omega)
        have hφ : Function.Injective φ := fun l m hlm => Subtype.ext (by rw [← phi_decomposition l, ← phi_decomposition m, hlm])
        have hcomp : (t ∘ e) ∘ φ = fun l : {l : Fin n // (l : ℕ) < k + 1} => t l := by
          funext l
          simp only [Function.comp_apply, phi_decomposition]
        exact bounded_composition_injective hφ (hcomp ▸ hx)
      · rintro (_ | m)
        · refine ⟨⟨ceil_t_pow, Nat.lt_succ_self k⟩, ?_⟩
          show (t ∘ e) none - β = t ceil_t_pow - Function.update α ceil_t_pow β ceil_t_pow
          rw [Function.update_self]
          rfl
        · refine ⟨⟨m, Nat.lt_succ_of_lt m.2⟩, ?_⟩
          have hm : (m : Fin n) ≠ ceil_t_pow := fun h' =>
            absurd (congrArg Fin.val h') (show ((m : Fin n) : ℕ) ≠ k from m.2.ne)
          show t m - α m = t m - Function.update α ceil_t_pow β m
          rw [Function.update_of_ne hm]
  obtain ⟨α, R, distance_triangle_ineq, hR⟩ := derivation_coefficient_uniqueness n le_rfl g
  refine ⟨α, R, fun j => ?_, algebraic_independence_subset hR (fun x hx => ?_) fun l => ⟨l, rfl⟩⟩
  · have hsize : G^[2 * n] g ≤ G' g :=
      (hG.iterate_monotone_teichmuller_lift_construction_3 (by omega) le_rfl).trans (hG' g)
    refine bounded_composition_injective (φ := fun l : Set.Iio j => (⟨l, Set.mem_Iio.1 l.2⟩ : {l : Fin n // (l : ℕ) < j}))
      (fun l m hlm => Subtype.ext (congrArg Subtype.val hlm)) ?_
    exact evaluation_divisibility_monotone hsize (distance_triangle_ineq j j.isLt)
  · exact bounded_composition_injective (φ := fun j : Fin n => (⟨j, j.isLt⟩ : {l : Fin n // (l : ℕ) < n}))
      (fun l m hlm => congrArg Subtype.val hlm) hx

end bounded_height_framework.transcendence_degree_height_bounds
