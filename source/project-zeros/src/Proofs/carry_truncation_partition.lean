module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.approximation_bound
public import Proofs.log_bound_main_inequality
public import Proofs.factorization_stability
public import Proofs.binomial_triangular_matrix
public import Proofs.finite_sum_convex_fubini

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section section_name_3

private theorem rev_none_case {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : filter_truncation none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem rev_some_case {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    filter_truncation (some a) i x p = binomial_power_matrix a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem partition_eq_of_equiv {Δ Δ' : Type} (X : product_finite_type → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f' (X o)) :=
  W_eq_of_mutual_equiv (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem carry_zero_beyond_threshold {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : binomial_power_matrix a Z l = 0 := by
  rw [cone_evaluation_bounds.expansion_formula_sieve_main_bound]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem inverse_pair_left (a : ℤ) (Z : Fin (r + 1) → ℤ) : binomial_power_matrix (-a) (binomial_power_matrix a Z) = Z := by
  unfold binomial_power_matrix
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, neg_add_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

private theorem truncation_cast_le_commutes {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    binomial_power_matrix a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      binomial_power_matrix a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [cone_evaluation_bounds.expansion_formula_sieve_main_bound]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem truncation_injective_iff (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ truncate_tower_map hm T γ = truncate_tower_map hm T γ' := by
  constructor
  · intro h; funext p; simp only [truncate_tower_map, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [truncate_tower_map] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem derivative_high_index_vanishes {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    filter_truncation none i (T γ) = fun _ => 0 := by
  funext p
  rw [rev_none_case]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem derivative_none_equality_iff (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    filter_truncation none (j + (r - m)) (T γ) = filter_truncation none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [rev_none_case, Fin.rev_rev] using this
  · intro h
    funext p
    rw [rev_none_case, rev_none_case]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem truncated_derivative_none_equality_iff (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    filter_truncation none j (truncate_tower_map hm T γ) = filter_truncation none j (truncate_tower_map hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [rev_none_case, Fin.rev_rev, truncate_tower_map] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [rev_none_case, rev_none_case]
    simp only [truncate_tower_map]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem derivative_some_equality_iff_truncated (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    filter_truncation (some a) i (T γ) = filter_truncation (some a) i (T γ') ↔
      filter_truncation (some a) i (truncate_tower_map hm T γ) = filter_truncation (some a) i (truncate_tower_map hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), binomial_power_matrix a (fun l => truncate_tower_map hm T γ (φ, l)) l' =
      binomial_power_matrix a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => truncation_cast_le_commutes hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [rev_some_case]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [rev_some_case] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [rev_some_case] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem derivative_some_high_index_iff_full_equality {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    filter_truncation (some a) i (T γ) = filter_truncation (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, binomial_power_matrix a (fun l => T γ (φ, l)) = binomial_power_matrix a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [rev_some_case] using this
      · rw [carry_zero_beyond_threshold (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          carry_zero_beyond_threshold (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (binomial_power_matrix (-a)) (ht φ)) l
    simpa only [inverse_pair_left] using this
  · intro h; rw [h]

private theorem derivative_sequence_in_filter (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    ∃ 𝒦 : Set w.A.M.F, convex_hull_like_set 𝒦 ∧
      (∀ i, i < r → kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation v i (T (X o))) ∈ 𝒦) ∧
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then filter_transform v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := step_function_inner_product.factorization_stability (w := w) X hX g hg
  refine ⟨𝒦, cone_indep_bounds, fun i hi => ?_, ?_⟩
  · have e : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation v i (T (X o))) =
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => g i (X o)) := by
      refine partition_eq_of_equiv (w := w) X (fun γ => filter_truncation v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => T (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => g r (X o)) := by
      refine partition_eq_of_equiv (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end section_name_3

theorem main_le_bound_with_truncated {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => add_int_to_zmod Z (T γ)) (indicator_map q' v ρ₀ Y) (mk_tower_field r v ρ₀ T) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  exact main_approximation_bound.main_approximation_bound_main_approximation_bound_2 eval2_homogeneous_scaling_compatible_embedding_lifting v ρ₀ hρ Y T hT hq hΓ hnm

theorem main_le_bound_with_shifted {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => add_int_to_zmod Z (T γ)) (indicator_map q' v ρ₀ Y) (scaled_transform_bundle ((r : ℝ≥0) + ρ₀) T) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  exact log_bounded_inequality.main_inequality_with_log_bounds eval2_homogeneous_scaling_compatible_embedding_lifting v ρ₀ hρ Y T hT hq hΓ hnm

theorem some_derivative_truncation_relation {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    corner_distance_structure (mk_tower_field (w := w) r (some a) ρ₀ T)
      (mk_tower_field m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (truncate_tower_map hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, cone_indep_bounds, param_in_u, aeval_in_k0⟩ := derivative_sequence_in_filter (w := w) (some a) T X hX
  have hP : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => T (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => truncate_tower_map hm T (X o)) :=
    partition_eq_of_equiv (w := w) X _ _ (truncation_injective_iff hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : span_of_finset_pairwise (Finset.range m) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation (some a) i (T (X o))) =
      span_of_finset_pairwise (Finset.range m)
        (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation (some a) j (truncate_tower_map hm T (X o))) := by
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact partition_eq_of_equiv (w := w) X _ _ (derivative_some_equality_iff_truncated hm hj a T hz)
  have hhi : span_of_finset_pairwise (Finset.Ico m r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => T (X o)) := by
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions
        (v := fun _ => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => T (X o))) fun i hi => ?_,
      entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.finsum_const cone_indep_bounds aeval_in_k0, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact partition_eq_of_equiv (w := w) X _ _ (derivative_some_high_index_iff_full_equality hi.1 a T hz)
  have box_finset_sum_eq_2 : span_of_finset_pairwise (Finset.range m)
      (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation (some a) i (T (X o))) ∈ 𝒦 :=
    additive_combinatorics_sieve.cone_sum_in_cone cone_indep_bounds _ fun i hi => param_in_u i (by simp only [Finset.mem_range] at hi; omega)
  simp only [mk_tower_field, tower_mean_field, make_filter_object, filter_family_construction]
  rw [hsplit, additive_combinatorics_sieve.finite_sum_disjoint_union_additive_combinatorics_sieve_3 cone_indep_bounds hd fun i hi => param_in_u i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    normed_smul_metric_space.convex_hull_like_set.associativity_x cone_indep_bounds box_finset_sum_eq_2 (cone_indep_bounds.smul _ _ aeval_in_k0) (cone_indep_bounds.smul _ _ aeval_in_k0), normed_smul_metric_space.op_smul_add, hlo, hP]
  exact (dist_self _).le

theorem none_derivative_truncation_relation {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    corner_distance_structure (mk_tower_field (w := w) r none ρ₀ T) (mk_tower_field m none ρ₀ (truncate_tower_map hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, cone_indep_bounds, param_in_u, -⟩ := derivative_sequence_in_filter (w := w) none T X hX
  have hP : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => T (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => truncate_tower_map hm T (X o)) :=
    partition_eq_of_equiv (w := w) X _ _ (truncation_injective_iff hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have is_unit_preserved_under_ring_map : span_of_finset_pairwise ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation none i (T (X o))) =
      span_of_finset_pairwise (Finset.range m) (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation none (j + (r - m)) (T (X o))) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.sum_embedding_map cone_indep_bounds (addRightEmbedding (r - m)) fun i hi => param_in_u _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have house_zero_eq_zero_house_function_and_theta_polynomials : span_of_finset_pairwise (Finset.range (r - m)) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation none i (T (X o))) = 0 :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.finset_sum_eq_zero_of_all_zero fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [derivative_high_index_vanishes (m := m) (i := i) (by omega) T hz]
      exact W_const_eq_zero _
  have hA : span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation none i (T (X o))) =
      span_of_finset_pairwise (Finset.range m) (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation none j (truncate_tower_map hm T (X o))) := by
    rw [hsplit, additive_combinatorics_sieve.finite_sum_disjoint_union_additive_combinatorics_sieve_3 cone_indep_bounds hd fun i hi => param_in_u i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), house_zero_eq_zero_house_function_and_theta_polynomials, normed_smul_metric_space.midpoint_zero_left, is_unit_preserved_under_ring_map]
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact partition_eq_of_equiv (w := w) X (fun γ => filter_truncation none (j + (r - m)) (T γ))
      (fun γ => filter_truncation none j (truncate_tower_map hm T γ))
      fun γ γ' => (derivative_none_equality_iff hm hj T hz γ γ').trans (truncated_derivative_none_equality_iff hm hj T hz γ γ').symm
  simp only [mk_tower_field, tower_mean_field, make_filter_object, filter_family_construction]
  rw [hA, hP]
  exact (dist_self _).le

end spectral_character_approximation.sieve_equidistribution
