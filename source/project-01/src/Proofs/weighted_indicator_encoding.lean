module

public import Proofs.entropy_weighted_bounds
import Proofs.height_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_congr_of_iff_setoid_quotient_action {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem ite_ne_zero_implies_condition_embedding_scheme_construction_2 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def weighted_indicator_product (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then constant_on_finset_indicator S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def filter_indices_by_bool {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem card_filter_eq_count {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(filter_indices_by_bool b a) = homogeneous_independent_count_bound b a true := by
  unfold filter_indices_by_bool homogeneous_independent_count_bound
  congr

private theorem config_surjectivity_onto_table (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem sum_expand_weighted_indicator (z : ∀ v, Fin n → X v × M) :
    power_sum_product_bound n (weighted_indicator_product b o S m₀ T) z = power_sum_product_bound n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ filter_indices_by_bool (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ filter_indices_by_bool (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [power_sum_product_bound, weighted_indicator_product, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, constant_on_finset_indicator, ite_eq_left fun u hu v ratio_le_sum_cross => h.1 u hu v ratio_le_sum_cross i (by simp [filter_indices_by_bool, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [filter_indices_by_bool, hi])]
  · by_contra kernel_nonzero
    have h1 := fun i => prod_ne_zero_iff.1 kernel_nonzero i (mem_univ i)
    refine h ⟨fun u hu v ratio_le_sum_cross i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [filter_indices_by_bool] using hi), constant_on_finset_indicator] at h2
      exact ite_ne_zero_implies_condition_embedding_scheme_construction_2 h2 u hu v ratio_le_sum_cross
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [filter_indices_by_bool] using hi)] at h2
      exact ite_ne_zero_implies_condition_embedding_scheme_construction_2 h2 v

private theorem boolean_consistency_on_support (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : power_sum_product_bound n T x ≠ 0) (v : V) : filter_indices_by_bool (b v) (x v) = filter_indices_by_bool (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_add_indicator_correction (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(filter_indices_by_bool (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ ratio_le_sum_cross => by simp [ratio_le_sum_cross]) (by simp)]
  simp [filter_indices_by_bool, ← sum_filter]

theorem transform_nonzero (h0 : T ≠ 0) : weighted_indicator_product b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [weighted_indicator_product, constant_on_finset_indicator] using hx⟩

private theorem log_card_function_space_embedding_scheme_construction (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem entropy_bound_upper_embedding_scheme_construction (φ : valuation_structure_indexed_norm_entropy_fiber V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sup_valuation_ratio (weighted_indicator_product b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.sup_valuation_ratio T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.optimal_height_leq_s (transform_nonzero h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := weighted_count_nonzero_implies_type_match hz
  set τ : ∀ v, X v → ℕ := fun v => homogeneous_independent_count_bound Prod.fst (z v)
  set n₁ := #(filter_indices_by_bool (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, h_entropy_bound⟩ := config_surjectivity_onto_table m₀ n n₁
  have valuation_bound_estimate_discriminant_solution_decomposition (x : ∀ v, Fin n → X v × M) (hx : ∀ v, homogeneous_independent_count_bound (fun a => a) (x v) = σ v) :
      index_var (fun _ a => a) T n τ (fun v i => (x v i).1) = power_sum_product_bound n T fun v i => (x v i).1 :=
    weighted_count_matches_when_type_matches _ _ fun v => fiber_count_congr_of_index_fibers Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : index_var (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := weighted_count_nonzero_implies_standard_nonzero hz
    rw [sum_expand_weighted_indicator] at h1
    exact valuation_bound_estimate_discriminant_solution_decomposition z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : index_var (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : integer_representable (index_var (fun _ a => a) (weighted_indicator_product b o S m₀ T) n σ)
      (kronecker_2 (index_var (fun _ a => a) T n τ) (constant_on_finset_indicator (A := Fin n₁ → M) S)) := by
    refine multiset_integral_agrees_on_support (fun v a => (fun i => (a i).1, enc (filter_indices_by_bool (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => homogeneous_independent_count_bound (fun a => a) a = σ v ∧ ∀ i ∉ filter_indices_by_bool (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [weighted_count_matches_when_type_matches _ _ fun v => (hx v).1, sum_expand_weighted_indicator, kronecker_2, valuation_bound_estimate_discriminant_solution_decomposition x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun kernel_nonzero => ?_)
      have hm := boolean_consistency_on_support hb kernel_nonzero
      have hcard : #(filter_indices_by_bool (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, card_filter_eq_count, card_filter_eq_count]
        exact congrFun (fiber_count_congr_of_index_fibers (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [constant_on_finset_indicator, hm, (h_entropy_bound _ hcard).1]
      exact ite_congr_of_iff_setoid_quotient_action (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra kernel_nonzero
      have h1 := weighted_count_nonzero_implies_standard_nonzero kernel_nonzero
      rw [sum_expand_weighted_indicator] at h1
      exact hx fun v => ⟨weighted_count_nonzero_implies_type_match kernel_nonzero v, boolean_consistency_on_support hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.entropy_bound_with_coefficients (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_function_space_embedding_scheme_construction] at h1
  rw [weighted_sum_decomposition_indexed_norm_entropy_fiber _ (weighted_count_nonzero_implies_type_match hτ), sum_add_indicator_correction] at h2
  rw [weighted_sum_decomposition_indexed_norm_entropy_fiber _ hσ]
  linarith

private theorem entropy_bound_lower_embedding_scheme_construction (φ : valuation_structure_indexed_norm_entropy_fiber V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.sup_valuation_ratio T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.sup_valuation_ratio (weighted_indicator_product b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.optimal_height_leq_s h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := weighted_count_nonzero_implies_type_match hz
  set n₁ := #(filter_indices_by_bool (b o) (z o)) with hn₁
  obtain ⟨_, dec, h_entropy_bound⟩ := config_surjectivity_onto_table m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.valuation_bound_via_indexed_family (T := weighted_indicator_product b o S m₀ T) (wt := fun v a => wt v a.1) (w := weighted_type_sum wt τ)
    (R := kronecker_2 (index_var (fun _ a => a) T n τ) (constant_on_finset_indicator (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (filter_indices_by_bool (b v) a.1) a.2 i)) (fun v a => homogeneous_independent_count_bound (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [kronecker_2, weighted_count_zero_when_type_mismatch _ T hx, zero_mul])
    (fun x hx => (weighted_sum_decomposition_indexed_norm_entropy_fiber wt hx).le) (mul_ne_zero_2 hp (basis_element_nonzero_entropy_decomposition_determinant S))
  · rw [log_card_function_space_embedding_scheme_construction] at h1
    rw [weighted_sum_decomposition_indexed_norm_entropy_fiber _ hτ, sum_add_indicator_correction, ← weighted_sum_decomposition_indexed_norm_entropy_fiber wt hτ]
    linarith
  · rw [kronecker_2, weighted_count_matches_when_type_matches _ T hx, sum_expand_weighted_indicator]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun kernel_nonzero => ?_)
    have hm := boolean_consistency_on_support hb kernel_nonzero
    have hcard : #(filter_indices_by_bool (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [card_filter_eq_count, card_filter_eq_count, fiber_count_congr_of_index_fibers (b o) ((hx o).trans (hτ o).symm)]
    simp only [constant_on_finset_indicator, hm, (h_entropy_bound _ hcard).2.1]
    exact ite_congr_of_iff_setoid_quotient_action (and_iff_left fun v => (h_entropy_bound _ hcard).2.2 _).symm

theorem entropy_equality_transform (φ : valuation_structure_indexed_norm_entropy_fiber V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sup_valuation_ratio (weighted_indicator_product b o S m₀ T) (fun v a => wt v a.1) =
      φ.sup_valuation_ratio T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (entropy_bound_upper_embedding_scheme_construction φ h0 hb wt) (entropy_bound_lower_embedding_scheme_construction φ h0 hb wt)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
