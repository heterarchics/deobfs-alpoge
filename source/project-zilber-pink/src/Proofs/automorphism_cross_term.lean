module
public import Proofs.galois_valuation_product
public import Proofs.field_sieve_construction
public import Proofs.disjoint_support_weighted_sum
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.automorphism_cross_term_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem foldr_binary_op_two_nonzero {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, op_zero_right, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact op_commutativity _ _
        · simp only [ha', hab, or_false, if_false]
          exact op_commutativity _ _
      · rw [hz i List.mem_cons_self hia hib, midpoint_zero_left]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem fintype_product_two_nonzero {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : span_of_finset_pairwise Finset.univ u = u a ⊞₂ u b := by
  unfold span_of_finset_pairwise
  rw [foldr_binary_op_two_nonzero u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem at_zero_is_zero_automorphism_cross_term_decomposition (W : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    W.span_membership_set P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.conic_representation P ∅ _ _ (by simp) hE]
  simp [span_of_finset_pairwise]

theorem cross_term_vanishes_automorphism_cross_term_decomposition {g : Parameters} (σ : L ≃ₐ[ℚ] L) (A B : CoefficientData g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (combine_valuations σ A B τ).iterative_join = 0 := by
  funext m μ
  simp [CoefficientData.iterative_join, combine_valuations, h1, hσ]

theorem identity_automorphism_additive (g : Parameters) {Lp : ℕ} (amf_construction : flat_sequence g Lp) (iA commuting_subalgebra_def : ℕ) :
    (combine_valuations (1 : L ≃ₐ[ℚ] L) (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) 1).iterative_join =
      (g.interval_indicator_function iA commuting_subalgebra_def).iterative_join + (amf_construction.truncated_function_extension iA).iterative_join := by
  funext m μ
  simp only [CoefficientData.iterative_join, combine_valuations, Parameters.interval_indicator_function, flat_sequence.truncated_function_extension, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < commuting_subalgebra_def) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem sum_over_automorphisms_decomposition (P : Nat.Primes) (n : ℕ) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (amf_construction : flat_sequence g Lp)
    (iA commuting_subalgebra_def : ℕ) (h_compat : iA ≤ commuting_subalgebra_def) (htA : commuting_subalgebra_def ≤ g.K) (hA : decreasing_truncated_sequence_prop n (g.interval_indicator_sum iA commuting_subalgebra_def))
    (hB : decreasing_truncated_sequence_prop n (amf_construction.truncated_indicator_sum iA)) (E : Unit × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, proper_analytic_action_data (E i)) :
    (span_of_finset_pairwise Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.omega_is_good.span_membership_set P n (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) i.2).iterative_join (E i)) =
      w.omega_is_good.span_membership_set P n (g.interval_indicator_sum iA commuting_subalgebra_def) (E ((), 1)) ⊞₂ w.omega_is_good.span_membership_set P n (amf_construction.truncated_indicator_sum iA) (E ((), σ)) := by
  classical
  have h_dim_extension : iA ≤ g.K := h_compat.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [modular_pair_constructions.finprod_single (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.omega_is_good.span_membership_set P n (combine_valuations 1 (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) 1).iterative_join (E ((), 1)) = _
      rw [identity_automorphism_additive, Parameters.eq_additive_combinatorics_sieve_3 g htA, flat_sequence.t_eq_t amf_construction h_dim_extension]
      have hsum : g.interval_indicator_sum iA commuting_subalgebra_def + amf_construction.truncated_indicator_sum iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.interval_indicator_sum iA commuting_subalgebra_def, amf_construction.truncated_indicator_sum iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.omega_is_good.conic_representation P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        modular_pair_constructions.fin2_sum_eq_binary_op]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.omega_is_good.span_membership_set P n (combine_valuations 1 (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) i.2).iterative_join (E i) = 0
      rw [cross_term_vanishes_automorphism_cross_term_decomposition _ _ _ h1 h1]
      exact at_zero_is_zero_automorphism_cross_term_decomposition _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [fintype_product_two_nonzero _ hab fun i h1 h2 => ?_]
    · have e1 : (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) 1).iterative_join = (g.interval_indicator_function iA commuting_subalgebra_def).iterative_join := by
        funext m μ
        simp [CoefficientData.iterative_join, combine_valuations, Parameters.interval_indicator_function, Ne.symm hσ]
      have e2 : (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) σ).iterative_join = (amf_construction.truncated_function_extension iA).iterative_join := by
        funext m μ
        simp [CoefficientData.iterative_join, combine_valuations, flat_sequence.truncated_function_extension, hσ]
      show w.omega_is_good.span_membership_set P n (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) 1).iterative_join (E ((), 1)) ⊞₂
          w.omega_is_good.span_membership_set P n (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) σ).iterative_join (E ((), σ)) = _
      rw [e1, e2, Parameters.eq_additive_combinatorics_sieve_3 g htA, flat_sequence.t_eq_t amf_construction h_dim_extension]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.omega_is_good.span_membership_set P n (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) i.2).iterative_join (E i) = 0
      rw [cross_term_vanishes_automorphism_cross_term_decomposition _ _ _ ha hb]
      exact at_zero_is_zero_automorphism_cross_term_decomposition _ P n (hE i)

end additive_combinatorics_sieve.Field.field_galois_approximation.automorphism_cross_term_decomposition
