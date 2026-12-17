module
public import Proofs.onepoint_measure_construction
public import Proofs.lattice_embedding_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition.pi_finset_card

variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T]

theorem piFinset_single_coord_card (Z : Finset T) (j : ι) :
    (Fintype.piFinset fun a => if a = j then Z else (Finset.univ : Finset T)).card * Fintype.card T =
      Z.card * Fintype.card (ι → T) := by
  have h1 : ∏ a, (if a = j then Z else (Finset.univ : Finset T)).card =
      Z.card * ∏ a ∈ (Finset.univ : Finset ι).erase j, Fintype.card T := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos (rfl : j = j)]
    congr 1
    exact Finset.prod_congr rfl fun a ha => by rw [if_neg (Finset.ne_of_mem_erase ha), Finset.card_univ]
  have h2 : ∏ _a : ι, Fintype.card T = Fintype.card T * ∏ a ∈ (Finset.univ : Finset ι).erase j, Fintype.card T :=
    (Finset.mul_prod_erase Finset.univ (fun _ => Fintype.card T) (Finset.mem_univ j)).symm
  rw [Fintype.card_piFinset, Fintype.card_pi, h1, h2]
  ring

theorem piFinset_two_coord_card (Z₁ Z₂ : Finset T) {i j : ι} (hij : i ≠ j) :
    (Fintype.piFinset fun a => if a = i then Z₁ else if a = j then Z₂ else (Finset.univ : Finset T)).card *
      (Fintype.card T * Fintype.card T) = Z₁.card * Z₂.card * Fintype.card (ι → T) := by
  have hj : j ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have h1 : ∏ a, (if a = i then Z₁ else if a = j then Z₂ else (Finset.univ : Finset T)).card =
      Z₁.card * (Z₂.card * ∏ a ∈ ((Finset.univ : Finset ι).erase i).erase j, Fintype.card T) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos (rfl : i = i),
      ← Finset.mul_prod_erase _ _ hj, if_neg hij.symm, if_pos (rfl : j = j)]
    congr 2
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)), if_neg (Finset.ne_of_mem_erase ha),
      Finset.card_univ]
  have h2 : ∏ _a : ι, Fintype.card T =
      Fintype.card T * (Fintype.card T * ∏ a ∈ ((Finset.univ : Finset ι).erase i).erase j, Fintype.card T) := by
    rw [Finset.mul_prod_erase _ (fun _ => Fintype.card T) hj,
      Finset.mul_prod_erase _ (fun _ => Fintype.card T) (Finset.mem_univ i)]
  rw [Fintype.card_piFinset, Fintype.card_pi, h1, h2]
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition.pi_finset_card

namespace additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ : Type} [Fintype Θ]
  {ν : Θ → Λ} {sl : Λ → ℤ} {k : ℕ} {ρ : ℝ}

open Classical in
theorem filter_avoidance_bound
    (hatom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
      Fintype.card Θ ≤ ρ)
    (hoff : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N') :
    ((Finset.univ.filter fun x : Fin k → Θ × G =>
        ¬ injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x).card : ℝ) /
      Fintype.card (Fin k → Θ × G) ≤ (k : ℝ) * (k + 1) * ρ := by
  set cl : Θ × G → ZMod p := fun t => ((sl (ν t.1) : ℤ) : ZMod p) with nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set polynomial_closure : ZMod p → Finset (Θ × G) := fun c => Finset.univ.filter fun t => cl t = c with hZc
  have hρ : 0 ≤ ρ := le_trans (by positivity) (hatom 0)
  have log_height_rational_bound : Function.Injective fun c : ZMod p => onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (c : OnePoint (ZMod p)) :=
    (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective.comp OnePoint.coe_injective
  have h_finite_zero_set : ∀ c, (polynomial_closure c).card =
      (Finset.univ.filter fun θ : Θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card * Fintype.card G := by
    intro c
    rw [← Finset.card_univ (α := G), ← Finset.card_product]
    congr 1
    ext t
    simp [hZc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
  have h_le_to_nat : ∀ c, ((polynomial_closure c).card : ℝ) ≤ ρ * Fintype.card (Θ × G) := by
    intro c
    rw [h_finite_zero_set, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · have h := Finset.card_filter_le (Finset.univ : Finset Θ) fun θ : Θ => ((sl (ν θ) : ℤ) : ZMod p) = c
      rw [Finset.card_univ, h0] at h
      rw [Nat.le_zero.1 h, h0]
      simp
    · exact (div_le_iff₀ (by exact_mod_cast h0)).1 (hatom c)
  have hsum : ∑ c, (polynomial_closure c).card = Fintype.card (Θ × G) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cl) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hA : ∀ j : Fin k, ((Fintype.piFinset fun a => if a = j then polynomial_closure 0 else (Finset.univ : Finset (Θ × G))).card : ℝ)
      ≤ ρ * Fintype.card (Fin k → Θ × G) := by
    intro j
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × G)) with h0 | h0
    · have valuation_bound_submodule_2 : Fintype.card (Fin k → Θ × G) = 0 := by
        rw [Fintype.card_fun, h0, Fintype.card_fin]; exact zero_pow (Fin.pos j).ne'
      have h := Finset.card_le_univ (Fintype.piFinset fun a => if a = j then polynomial_closure 0 else (Finset.univ : Finset (Θ × G)))
      rw [valuation_bound_submodule_2, Nat.le_zero] at h
      rw [h, valuation_bound_submodule_2]
      simp
    · have hpos : (0 : ℝ) < Fintype.card (Θ × G) := by exact_mod_cast h0
      have e : ((Fintype.piFinset fun a => if a = j then polynomial_closure 0 else (Finset.univ : Finset (Θ × G))).card : ℝ) *
          Fintype.card (Θ × G) = (polynomial_closure 0).card * Fintype.card (Fin k → Θ × G) := by
        exact_mod_cast pi_finset_card.piFinset_single_coord_card (polynomial_closure 0) j
      refine le_of_mul_le_mul_right ?_ hpos
      rw [e]
      calc ((polynomial_closure 0).card : ℝ) * Fintype.card (Fin k → Θ × G)
          ≤ (ρ * Fintype.card (Θ × G)) * Fintype.card (Fin k → Θ × G) :=
            mul_le_mul_of_nonneg_right (h_le_to_nat 0) (Nat.cast_nonneg _)
        _ = ρ * Fintype.card (Fin k → Θ × G) * Fintype.card (Θ × G) := by ring
  have hC : ∀ q : Fin k × Fin k, q.1 ≠ q.2 → ((Finset.univ.biUnion fun c : ZMod p => Fintype.piFinset fun a =>
      if a = q.1 then polynomial_closure c else if a = q.2 then polynomial_closure c else (Finset.univ : Finset (Θ × G))).card : ℝ) ≤
      ρ * Fintype.card (Fin k → Θ × G) := by
    intro q hq
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × G)) with h0 | h0
    · have valuation_bound_submodule_2 : Fintype.card (Fin k → Θ × G) = 0 := by
        rw [Fintype.card_fun, h0, Fintype.card_fin]; exact zero_pow (Fin.pos q.1).ne'
      have h : ∀ c, (Fintype.piFinset fun a => if a = q.1 then polynomial_closure c else if a = q.2 then polynomial_closure c else
          (Finset.univ : Finset (Θ × G))).card = 0 := by
        intro c
        have h := Finset.card_le_univ (Fintype.piFinset fun a => if a = q.1 then polynomial_closure c else if a = q.2 then polynomial_closure c else
          (Finset.univ : Finset (Θ × G)))
        omega
      simp [h, valuation_bound_submodule_2]
    · have hpos : (0 : ℝ) < Fintype.card (Θ × G) := by exact_mod_cast h0
      have e : ∀ c, ((Fintype.piFinset fun a => if a = q.1 then polynomial_closure c else if a = q.2 then polynomial_closure c else
          (Finset.univ : Finset (Θ × G))).card : ℝ) * (Fintype.card (Θ × G) * Fintype.card (Θ × G)) =
          (polynomial_closure c).card * (polynomial_closure c).card * Fintype.card (Fin k → Θ × G) := fun c => by
        exact_mod_cast pi_finset_card.piFinset_two_coord_card (polynomial_closure c) (polynomial_closure c) hq
      refine le_of_mul_le_mul_right ?_ (mul_pos hpos hpos)
      rw [Finset.sum_mul, Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_mul]
      have hs : ∑ c, ((polynomial_closure c).card : ℝ) * (polynomial_closure c).card ≤
          ρ * Fintype.card (Θ × G) * Fintype.card (Θ × G) := by
        calc ∑ c, ((polynomial_closure c).card : ℝ) * (polynomial_closure c).card ≤ ∑ c, ρ * Fintype.card (Θ × G) * (polynomial_closure c).card :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (h_le_to_nat c) (Nat.cast_nonneg _)
          _ = ρ * Fintype.card (Θ × G) * ∑ c, ((polynomial_closure c).card : ℝ) := by rw [Finset.mul_sum]
          _ = ρ * Fintype.card (Θ × G) * Fintype.card (Θ × G) := by rw [← Nat.cast_sum, hsum]
      calc (∑ c, ((polynomial_closure c).card : ℝ) * (polynomial_closure c).card) * Fintype.card (Fin k → Θ × G)
          ≤ (ρ * Fintype.card (Θ × G) * Fintype.card (Θ × G)) * Fintype.card (Fin k → Θ × G) :=
            mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
        _ = ρ * Fintype.card (Fin k → Θ × G) * (Fintype.card (Θ × G) * Fintype.card (Θ × G)) := by ring
  have hcover : (Finset.univ.filter fun x : Fin k → Θ × G =>
        ¬ injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x) ⊆
      (Finset.univ.biUnion fun j : Fin k =>
        Fintype.piFinset fun a => if a = j then polynomial_closure 0 else (Finset.univ : Finset (Θ × G))) ∪
      ((Finset.univ.filter fun q : Fin k × Fin k => q.1 ≠ q.2).biUnion fun q =>
        Finset.univ.biUnion fun c : ZMod p => Fintype.piFinset fun a =>
          if a = q.1 then polynomial_closure c else if a = q.2 then polynomial_closure c else (Finset.univ : Finset (Θ × G))) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    unfold injective_classification_in_set at hx'
    by_cases hinj : Function.Injective (character_evaluation_onepoint p (sl ∘ ν) G ∘ x)
    · have cubic_diophantine_bound_for_helper_fn : ¬ ∀ j, character_evaluation_onepoint p (sl ∘ ν) G (x j) ∈ complement_set_one_point p N' := fun h => hx' ⟨hinj, h⟩
      push_neg at cubic_diophantine_bound_for_helper_fn
      obtain ⟨j, hj⟩ := cubic_diophantine_bound_for_helper_fn
      have h0 : cl (x j) = 0 := by
        by_contra kernel_nonzero_2
        exact hj ⟨cl (x j), rfl, hoff (x j).1, kernel_nonzero_2⟩
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun a => ?_⟩)
      split_ifs with ha
      · subst ha
        simp [hZc, h0]
      · exact Finset.mem_univ _
    · obtain ⟨a, b, hab, kernel_nonzero_2⟩ := Function.not_injective_iff.1 hinj
      have hc : cl (x a) = cl (x b) := log_height_rational_bound hab
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, kernel_nonzero_2⟩,
        Finset.mem_biUnion.2 ⟨cl (x a), Finset.mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩⟩)
      split_ifs with h1 h2
      · subst h1
        simp [hZc]
      · subst h2
        simp [hZc, hc]
      · exact Finset.mem_univ _
  have ht_result : ((Finset.univ.filter fun x : Fin k → Θ × G =>
        ¬ injective_classification_in_set (character_evaluation_onepoint p (sl ∘ ν) G) (complement_set_one_point p N') x).card : ℝ) ≤
      (k : ℝ) * (k + 1) * ρ * Fintype.card (Fin k → Θ × G) := by
    refine (Nat.cast_le.2 ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _))).trans ?_
    rw [Nat.cast_add]
    have h1 : ((Finset.univ.biUnion fun j : Fin k =>
        Fintype.piFinset fun a => if a = j then polynomial_closure 0 else (Finset.univ : Finset (Θ × G))).card : ℝ) ≤
        k * (ρ * Fintype.card (Fin k → Θ × G)) := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (Finset.sum_le_sum fun j _ => hA j).trans ?_
      simp
    have h2 : (((Finset.univ.filter fun q : Fin k × Fin k => q.1 ≠ q.2).biUnion fun q =>
        Finset.univ.biUnion fun c : ZMod p => Fintype.piFinset fun a =>
          if a = q.1 then polynomial_closure c else if a = q.2 then polynomial_closure c else (Finset.univ : Finset (Θ × G))).card : ℝ) ≤
        (k * k) * (ρ * Fintype.card (Fin k → Θ × G)) := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine (Finset.sum_le_sum fun q hq => hC q (Finset.mem_filter.1 hq).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hρ (Nat.cast_nonneg _))
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) fun q => q.1 ≠ q.2
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
      exact_mod_cast h
    calc _ ≤ k * (ρ * Fintype.card (Fin k → Θ × G)) + (k * k) * (ρ * Fintype.card (Fin k → Θ × G)) :=
          add_le_add h1 h2
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin k → Θ × G)) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact mul_nonneg (by positivity) hρ
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    exact ht_result

end additive_combinatorics_sieve.Field.field_galois_approximation.span_relation_cone_pairing_decomposition
