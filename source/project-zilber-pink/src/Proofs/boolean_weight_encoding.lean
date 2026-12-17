module

public import Proofs.entropy_height_complexity
import Proofs.schwarz_lemma_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_congruence {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem ite_ne_zero_implies_condition_embedding_scheme_construction_3 {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def conditional_restriction (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then of_finset_x S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def filter_finset_by_bool {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem injective_coloring_exists (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem boolean_indicator_product_expansion (z : ∀ v, Fin n → X v × M) :
    nat_poly_bound_growth_bound_predicates n (conditional_restriction b o S m₀ T) z = nat_poly_bound_growth_bound_predicates n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ filter_finset_by_bool (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ filter_finset_by_bool (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [nat_poly_bound_growth_bound_predicates, conditional_restriction, of_finset_x, prod_mul_distrib, filter_finset_by_bool, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v boolean_component_weight => hc.1 u hu v boolean_component_weight i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v boolean_component_weight i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact ite_ne_zero_implies_condition_embedding_scheme_construction_3 this u hu v boolean_component_weight
    · have := h' i; rw [ite_eq_right hi] at this; exact ite_ne_zero_implies_condition_embedding_scheme_construction_3 this v

private theorem boolean_filter_uniformity (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : nat_poly_bound_growth_bound_predicates n T x ≠ 0) (v : V) : filter_finset_by_bool (b v) (x v) = filter_finset_by_bool (b o) (x o) := by
  unfold filter_finset_by_bool
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem weight_shift_by_boolean_count (φ : height_function_structure_indexed_norm_entropy_fiber V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, finsupp_of_tuple (fun a => a) (x v) = τ v) :
    weighted_sum_indexed_norm_entropy_fiber (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      weighted_sum_indexed_norm_entropy_fiber wt τ + #(filter_finset_by_bool (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [weighted_sum_expansion_indexed_norm_entropy_fiber _ h, weighted_sum_expansion_indexed_norm_entropy_fiber _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ boolean_component_weight => by simp [boolean_component_weight]) (by simp)]
  simp [filter_finset_by_bool, ← sum_filter]

private theorem valuation_log_card_scaling [Nonempty M] (φ : height_function_structure_indexed_norm_entropy_fiber V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (proj_second_component R (of_finset_x (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem filter_card_invariant_under_eq {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : finsupp_of_tuple (fun x => x) a = finsupp_of_tuple (fun x => x) a') :
    #(filter_finset_by_bool c fun i => f (a i)) = #(filter_finset_by_bool c fun i => f (a' i)) := by
  have := congrFun (fiber_count_congruence (fun x => c (f x)) h) true
  unfold finsupp_of_tuple at this; unfold filter_finset_by_bool; convert this

theorem transform_nonzero (h0 : T ≠ 0) : conditional_restriction b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [conditional_restriction, of_finset_x] using hx⟩

theorem entropy_weighted_boolean_decomposition (φ : height_function_structure_indexed_norm_entropy_fiber V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.sup_valuation_ratio (conditional_restriction b o S m₀ T) (fun v a => wt v a.1) =
      φ.sup_valuation_ratio T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.invariant_le_s_of_bound (transform_nonzero h0) fun n σ hσ => ?_)
    (φ.invariant_le_s_of_bound h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := nonzero_weighted_count_implies_fiber_match hz
    have hx : ∀ v, finsupp_of_tuple (fun a => a) (fun i => (z v i).1) = finsupp_of_tuple Prod.fst (z v) := fun _ => rfl
    rw [weighted_count_matches_when_fiber_equals_type _ _ hzt, boolean_indicator_product_expansion] at hz
    have hK : index_var (fun _ a => a) T n (fun v => finsupp_of_tuple Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [weighted_count_matches_when_fiber_equals_type _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, h_entropy_bound⟩ := injective_coloring_exists m₀ n #(filter_finset_by_bool (b o) fun i => (z o i).1)
    have := φ.mono (multilinear_function_agreement (R := index_var (fun _ a => a) (conditional_restriction b o S m₀ T) n σ)
      (T := proj_second_component (index_var (fun _ a => a) T n fun v => finsupp_of_tuple Prod.fst (z v)) (of_finset_x (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (filter_finset_by_bool (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => finsupp_of_tuple (fun a => a) a = σ v ∧ ∀ i ∉ filter_finset_by_bool (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?r_nonneg)) hσ
    case hR =>
      simp only [proj_second_component]
      rw [weighted_count_matches_when_fiber_equals_type _ _ fun v => (hy v).1, boolean_indicator_product_expansion,
        weighted_count_matches_when_fiber_equals_type (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => fiber_count_congruence Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun pderiv_ne_zero => ?_)
      have hm := boolean_filter_uniformity hb pderiv_ne_zero
      have hc := h_entropy_bound _ (filter_card_invariant_under_eq Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold of_finset_x; beta_reduce
      refine ite_congruence ⟨fun h u hu v boolean_component_weight => ?_, fun h => ⟨fun u hu v boolean_component_weight => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v boolean_component_weight)
      · have := h u hu v boolean_component_weight; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case r_nonneg =>
      by_cases ht : ∀ v, finsupp_of_tuple (fun a => a) (y v) = σ v
      · rw [weighted_count_matches_when_fiber_equals_type _ _ ht, boolean_indicator_product_expansion]
        by_cases pderiv_ne_zero : nat_poly_bound_growth_bound_predicates n T (fun v i => (y v i).1) = 0
        · rw [pderiv_ne_zero, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← boolean_filter_uniformity hb pderiv_ne_zero v])
      · exact weighted_count_vanishes_on_fiber_mismatch _ _ ht
    refine le_trans ?_ (φ.height_bound_via_weighted_sum (fun _ a => a) _ T n _ hK)
    rw [valuation_log_card_scaling φ hK] at this
    rw [weight_shift_by_boolean_count φ wt hx, weighted_sum_expansion_indexed_norm_entropy_fiber _ hzt, weighted_sum_expansion_indexed_norm_entropy_fiber wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := nonzero_weighted_count_implies_fiber_match hz
    obtain ⟨enc, dec, h_entropy_bound⟩ := injective_coloring_exists m₀ n #(filter_finset_by_bool (b o) (z o))
    refine Eq.trans_le ?eq (φ.val_bound_via_family
      (R := proj_second_component (index_var (fun _ a => a) T n τ) (of_finset_x (A := Fin #(filter_finset_by_bool (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (filter_finset_by_bool (b v) a.1) a.2 i)) (fun v a => finsupp_of_tuple (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?r_nonneg) (fun x hx => (weighted_sum_expansion_indexed_norm_entropy_fiber wt hx).le)
      (mul_ne_zero_2 hτ (basis_element_nonzero_entropy_decomposition_determinant S)))
    case eq => rw [weight_shift_by_boolean_count φ wt hzt, valuation_log_card_scaling φ hτ]; ring
    case hR =>
      simp only [proj_second_component]
      rw [weighted_count_matches_when_fiber_equals_type _ _ hx, boolean_indicator_product_expansion]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := boolean_filter_uniformity hb h0x
      have hc := h_entropy_bound _ (filter_card_invariant_under_eq (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold of_finset_x; beta_reduce
      refine ite_congruence ⟨fun h => ⟨fun u hu v boolean_component_weight i _ => by rw [hm u, hm v, h u hu v boolean_component_weight],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v boolean_component_weight => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v boolean_component_weight i hi
      rwa [hm u, hm v] at this
    case r_nonneg =>
      simp only [proj_second_component]
      rw [weighted_count_vanishes_on_fiber_mismatch _ _ hx, zero_mul]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
