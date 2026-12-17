module
public import Proofs.residue_sieve_approximation
public import Proofs.factorization_stability
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def support_pair {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def fiber_indicator_fiber_partition_decomposition {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : approximation_data_field_sieve_construction w Γ := perturbed_element_construction c (support_pair f) zero_2

def Z_F_property (t : ℕ → approximation_data_field_sieve_construction w Γ) : ℕ → approximation_data_field_sieve_construction w Γ
  | 0 => zero_2
  | n + 1 => add (Z_F_property t n) (t n)

private theorem fiber_eq_iff_same_image_fiber_partition_decomposition {Θ : Type} (f : Γ → Θ) (a b : Γ) : support_pair f a = support_pair f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ support_pair f b := by
      rw [← h]
      simp [support_pair]
    simpa [support_pair] using ha
  · intro h
    ext x
    simp [support_pair, h]

private theorem partition_eq_of_equiv {Θ tiling_type : Type} (Z : product_finite_type → Θ) (Z' : product_finite_type → tiling_type)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z' :=
  W_eq_of_mutual_equiv (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem partial_sum_y_eq_range_prod {𝒦 : Set w.A.M.F} (cone_indep_bounds : convex_hull_like_set 𝒦) (t : ℕ → approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (Z_F_property t n).Y X = span_of_finset_pairwise (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, finsum_empty_is_zero]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, independent_sum_insert cone_indep_bounds (by simp) hmem]
    show (Z_F_property t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, op_commutativity]

theorem fiber_indicator_y_eval {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : product_finite_type → Γ) :
    (fiber_indicator_fiber_partition_decomposition (w := w) c f).Y X = c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => support_pair f (X o)) = _
  rw [midpoint_zero_left, partition_eq_of_equiv (fun o => support_pair f (X o)) (fun o => f (X o)) (fun ω ω' => fiber_eq_iff_same_image_fiber_partition_decomposition f _ _)]

theorem le_composition_bound {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → approximation_data_field_sieve_construction w Γ} {y : ℕ → approximation_data_field_sieve_construction w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (Z_F_property t n) (Z_F_property y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact le_additivity (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section linear_map_valuation_transfer

variable {Γ Φ : Type} [Fintype Γ]

private def truncation_operator {m : ℕ} (v : option_int_type) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then filter_transform v (fun l => x (p.1, l)) p.2 else 0

private theorem truncation_eq_iff {m : ℕ} (v : option_int_type) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    truncation_operator v i x = truncation_operator v i y ↔ filter_truncation v i x = filter_truncation v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [truncation_operator, p.2.2, filter_truncation] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [truncation_operator, hp, filter_truncation] using h'
    · simp [truncation_operator, hp]

private theorem truncation_monotone_eq {m : ℕ} (v : option_int_type) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : truncation_operator v j x = truncation_operator v j y) : truncation_operator v i x = truncation_operator v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [truncation_operator, hp, hp.trans hij] using h'
  · simp [truncation_operator, hp]

omit [Fintype Γ] in
private theorem partition_truncation_eq {m : ℕ} (v : option_int_type) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => truncation_operator v i (T (X o))) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation v i (T (X o))) :=
  partition_eq_of_equiv _ _ fun _ _ => truncation_eq_iff v i _ _

theorem main_decomposition_m (m : ℕ) (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    corner_distance_structure (make_filter_object (w := w) m v T) (Z_F_property (fun i => fiber_indicator_fiber_partition_decomposition 1 fun a => filter_truncation v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := spectral_character_approximation.sieve_equidistribution.step_function_inner_product.factorization_stability (w := w) X hX (fun i a => truncation_operator v i (T a))
    (fun i j hij a b h => truncation_monotone_eq v hij h)
  have hF : ∀ i, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← partition_truncation_eq]
    exact hmem i
  have h1 : (make_filter_object (w := w) m v T).Y X =
      span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation v i (T (X o))) := rfl
  rw [h1, partial_sum_y_eq_range_prod cone_indep_bounds _ X _ m fun i _ => ⟨by simp only [fiber_indicator_y_eval, one_smul], hF i⟩]
  exact (dist_self _).le

theorem extended_decomposition_with_shift {k m : ℕ} (final_assembly_result : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    corner_distance_structure (perturbed_element_construction ((m - k : ℕ) : ℝ≥0) id (make_filter_object (w := w) k (some s) T))
      (Z_F_property (fun i => if i < k then fiber_indicator_fiber_partition_decomposition 1 (fun a => filter_truncation (some s) i (T a)) else fiber_indicator_fiber_partition_decomposition 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := spectral_character_approximation.sieve_equidistribution.step_function_inner_product.factorization_stability (w := w) X hX
    (fun i a => if i < k then (Sum.inl (truncation_operator (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact truncation_monotone_eq _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [partition_eq_of_equiv (fun o => (Sum.inl (truncation_operator (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => filter_truncation (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (truncation_eq_iff _ _ _ _))] at h'
  have h_kernel_path_in : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [partition_eq_of_equiv (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X with hu
  have all_in_kaliber : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact h_kernel_path_in
  have h1 : (perturbed_element_construction ((m - k : ℕ) : ℝ≥0) id (make_filter_object (w := w) k (some s) T)).Y X =
      span_of_finset_pairwise (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := rfl
  have h2 := partial_sum_y_eq_range_prod cone_indep_bounds (fun i => if i < k then fiber_indicator_fiber_partition_decomposition 1 (fun a => filter_truncation (some s) i (T a))
      else fiber_indicator_fiber_partition_decomposition 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, fiber_indicator_y_eval, one_smul]
        · simp only [hu, hi, ite_false, fiber_indicator_y_eval, one_smul]
          rfl, all_in_kaliber i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : span_of_finset_pairwise (Finset.range k) u = span_of_finset_pairwise (Finset.range k) p := finset_sum_congr_modular_pair_constructions fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : span_of_finset_pairwise (Finset.Ico k m) u = span_of_finset_pairwise (Finset.Ico k m) fun _ => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X :=
    finset_sum_congr_modular_pair_constructions fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, convex_hull_like_set.sum_disjoint_union_cone_finite_sum cone_indep_bounds hdisj fun i _ => all_in_kaliber i, e1, e2, finsum_const, Nat.card_Ico]
  exact (dist_self _).le

theorem zero_scaled_decomposition {k m : ℕ} (final_assembly_result : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    corner_distance_structure (perturbed_element_construction 0 id (make_filter_object (w := w) k none T))
      (Z_F_property (fun i => if i + k < m then zero_2 else fiber_indicator_fiber_partition_decomposition 1 fun a => filter_truncation none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := spectral_character_approximation.sieve_equidistribution.step_function_inner_product.factorization_stability (w := w) X hX (fun i a => truncation_operator none i (T a))
    (fun i j hij a b h => truncation_monotone_eq none hij h)
  set p : ℕ → w.A.M.F := fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => filter_truncation none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← partition_truncation_eq]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have all_in_kaliber : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact convex_hull_like_set.zero cone_indep_bounds
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (perturbed_element_construction 0 id (make_filter_object (w := w) k none T)).Y X =
      span_of_finset_pairwise (Finset.range k) p ⊞₂ (0 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := rfl
  have h2 := partial_sum_y_eq_range_prod cone_indep_bounds (fun i => if i + k < m then zero_2 else fiber_indicator_fiber_partition_decomposition 1 fun a => filter_truncation none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, fiber_indicator_y_eval, one_smul], all_in_kaliber i⟩
  rw [h1, h2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le final_assembly_result
  have h3 : span_of_finset_pairwise (Finset.range (k + d)) u = span_of_finset_pairwise (Finset.range k) p := by
    refine convex_hull_like_set.sum_equality_from_pairing cone_indep_bounds (fun i _ => all_in_kaliber i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, inner_zero_right_normed_cone_structure_3], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end linear_map_valuation_transfer

end spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition
