module
public import Proofs.combined_choice_construction

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace combined_choice_construction
open bounded_approximation_arrays
variable [Val] {ι J J' R coproduct_type P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma degree_sum_of_conjunction {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, expressible_by_small_circuit (s j) fun x => of_submodule (p j x)) :
    expressible_by_small_circuit (∑ j, s j) fun x => of_submodule (∀ j, p j x) := by
  exact (expressible_by_small_circuit.prod_complexity h).mono le_rfl fun x => indicator_prod_eq_forall _

lemma degree_sum_of_product {s : J → ℕ} {Θ : J → (bool_vec T → ι → F) → valuation_and_derivative_properties} (h : ∀ j, expressible_by_small_shifted_circuit (s j) (Θ j)) :
    expressible_by_small_shifted_circuit (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, expressible_by_small_shifted_circuit (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact approx_monotone_increasing (frobenius_power_apply.loc (constant_one_complexity (s := 0))) (by simp) fun x => by simp
    | insert a S ha ih =>
      exact approx_monotone_increasing (frobenius_power_apply.mul (h a) ih) (by rw [Finset.sum_insert ha]) fun x => Finset.prod_insert ha
  exact key univ

lemma degree_bound_iff_exists_eq_one [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_single_coord (a · j)) (ho : depends_on_single_coord o) :
    expressible_by_small_circuit (5 * card J + 1) fun x => of_submodule (o x = 1 ↔ ∃ j, a x j = 1) := by
  have H := h_sum_indicator_eq.vector_comparison_complexity (card J) (a := fun _ _ => 0) (b := fun x i => a x ((Fintype.equivFin J).symm i))
    (ci := fun _ => 0) (co := o) (fun _ => Comp.depends_on_single_coord.const 0) (fun i => ha _) (Comp.depends_on_single_coord.const 0) ho
  refine measurable_congr_circuit_complexity_encoding H fun x => prop_to_field_indicator_iff (iff_congr Iff.rfl ?_)
  have z : ∀ {n} (b : Fin n → F), fin_function_fin_equiv_combinatorics b = 0 ↔ b = fun _ => 0 := fun b => by
    rw [← encoding_injective_combinatorics.eq_iff, show fin_function_fin_equiv_combinatorics (fun _ : Fin _ => (0 : F)) = 0 by simp [encode_eq_sum]]
  rw [show fin_function_fin_equiv_combinatorics (fun _ : Fin (card J) => (0 : F)) = 0 from (z _).2 rfl]
  simp only [zero_ne_one, and_false, or_false, Nat.pos_iff_ne_zero, ne_eq, z, funext_iff, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨Fintype.equivFin J i, by simp [hi]⟩
  · rintro ⟨j, hj⟩; exact ⟨_, (binary_field_element_circuit_complexity_encoding_3 _).resolve_left hj⟩

lemma degree_bound_weight_comparison [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, depends_on_single_coord (a · j)) (ho : depends_on_single_coord o)
    (left_kernel_of_one_minus_eps : card J < 2 ^ w) : expressible_by_small_circuit (1006 * (card J + w + 1)) fun x => of_submodule (o x = 1 ↔ σ < wt (a x)) := by
  have hm : min σ (card J) < 2 ^ w := lt_of_le_of_lt (min_le_right _ _) left_kernel_of_one_minus_eps
  have hW := equality_decoding_complexity (ι := ι ⊕ Fin w) (J := J) (w := w) (a := fun y j => a (fun i => y (.inl i)) j)
    (o := fun y i => y (.inr i)) (fun j => (ha j).reindex_2 _) (fun i => Comp.depends_on_single_coord.block_to_move _)
  have hC := h_sum_indicator_eq.vector_comparison_complexity w (ι := ι ⊕ Fin w) (a := fun _ => inv_fun_decode w (min σ (card J))) (b := fun y i => y (.inr i))
    (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i)) (fun _ => Comp.depends_on_single_coord.const _)
    (fun _ => Comp.depends_on_single_coord.block_to_move _) (Comp.depends_on_single_coord.const 0) (ho.reindex_2 _)
  have H := sum_elimination_measure (q := fun x => o x = 1 ↔ σ < wt (a x)) (conjunction_measure_additive hW hC) (fun x => inv_fun_decode w (wt (a x)))
    fun x b => by
      have hJx : wt (a x) ≤ card J := Finset.card_le_univ _
      have hw : wt (a x) < 2 ^ w := lt_of_le_of_lt hJx left_kernel_of_one_minus_eps
      show (fin_function_fin_equiv_combinatorics b = wt (a x) ∧ (o x = 1 ↔ fin_function_fin_equiv_combinatorics (inv_fun_decode w (min σ (card J))) < fin_function_fin_equiv_combinatorics b ∨
        fin_function_fin_equiv_combinatorics (inv_fun_decode w (min σ (card J))) = fin_function_fin_equiv_combinatorics b ∧ (0 : F) = 1)) ↔ _
      simp only [binary_inverse_left hm, zero_ne_one, and_false, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨encode_injective_circuit_complexity_encoding_4 h1, h2.trans ?_⟩
        rw [h1]; omega
      · rintro ⟨rfl, h2⟩
        refine ⟨binary_inverse_left hw, h2.trans ?_⟩
        rw [binary_inverse_left hw]; omega
  exact degree_monotone_circuit_complexity_encoding H (by simp only [Fintype.card_fin]; omega)

def slice_u (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev approximation_structure_probabilistic_independence_bounds (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // approximation_step_frobenius_approximation_convergence r = some j}

variable {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
lemma fiber_count_equals_weight_of_kappa (κ : R → F) (j) : min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence κ j = wt fun r : approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence j => κ r := by
  simp only [min_as_double_indicator_sum, wt, ← Fintype.card_subtype]
  exact (Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => approximation_step_frobenius_approximation_convergence r = some j) (fun r => κ r = 1))).symm
lemma fiber_card_sum_le_card_R : ∑ j : Fin k × Bool, card (approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨i, r, hr⟩ ⟨i', r', hr'⟩ (h : r = r')
  subst h
  have e : slice_u i₀ i = slice_u i₀ i' := Option.some_injective _ (hr.symm.trans hr')
  simp only [slice_u, Prod.mk.injEq, add_right_inj] at e
  have hi : i = i' := Prod.ext (Fin.ext e.1) e.2
  subst hi; rfl
lemma index_coverage_or_zero (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence κ j = 0) ∨ ∃ i : Fin k × Bool, slice_u i₀ i = j := by
  by_cases h : i₀ ≤ j.1 ∧ j.1 < i₀ + k
  · exact Or.inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (show i₀ + (j.1 - i₀) = j.1 by omega) rfl⟩
  · left; intro κ
    simp only [min_as_double_indicator_sum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h (hl r j hr)
lemma not_iff_weight_exceeds (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence κ ↔ ∃ i : Fin k × Bool, σ < min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence κ (slice_u i₀ i) := by
  simp only [good_function_structure_probabilistic_independence_bounds, not_forall, not_le]
  constructor
  · rintro ⟨j, hj⟩
    rcases index_coverage_or_zero hl j with h | ⟨i, rfl⟩
    · rw [h κ] at hj; exact absurd hj (Nat.not_lt_zero _)
    · exact ⟨i, hj⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
lemma sum_bound_restriction_to_image (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  rcases index_coverage_or_zero hl j with h0 | ⟨i, rfl⟩
  · simp [h0]
  · exact h i

lemma counting_non_bound {σ₁ N : ℕ} (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) : count_ones (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence (κ q)) ≤ N := by
  have h1 : (σ₁ + 1) * count_ones (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence (κ q)) ≤
      ∑ q, ∑ i : Fin k × Bool, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i) := by
    unfold count_ones
    rw [mul_comm, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ (fun q => ∑ i : Fin k × Bool, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i)) _
      fun q hq => ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hq' : ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence (κ q) := by simpa using hq
    obtain ⟨i, hi⟩ := (not_iff_weight_exceeds hl _).1 hq'
    exact le_trans hi (Finset.single_le_sum (f := fun i => min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 : ∑ q, ∑ i : Fin k × Bool, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) (slice_u i₀ i) ≤ 2 * k * σ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i : Fin k × Bool, σ := Finset.sum_le_sum fun i _ => hκ _
      _ = 2 * k * σ := by simp [mul_comm]
  by_contra H
  push Not at H
  nlinarith

lemma degree_bound_not [Nonempty ι] (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, depends_on_single_coord (κ · r)) (ho : depends_on_single_coord o) :
    expressible_by_small_circuit (3000 * (card R + (k + 1) * (w + 1))) fun x => of_submodule (o x = 1 ↔ ¬ good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence (κ x)) := by
  have H1 := degree_sum_of_conjunction (ι := ι ⊕ (Fin k × Bool)) fun i : Fin k × Bool =>
    degree_bound_weight_comparison (σ := σ) (J := approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i)) (w := w) (a := fun y r => κ (fun j => y (.inl j)) r.1)
      (o := fun y => y (.inr i)) (fun r => (hκ r.1).reindex_2 _) (Comp.depends_on_single_coord.block_to_move _)
      (lt_of_le_of_lt (Fintype.card_subtype_le _) hR)
  have H2 := degree_bound_iff_exists_eq_one (ι := ι ⊕ (Fin k × Bool)) (a := fun y i => y (.inr i)) (o := fun y => o fun j => y (.inl j))
    (fun i => Comp.depends_on_single_coord.block_to_move _) (ho.reindex_2 _)
  have H := sum_elimination_measure (q := fun x => o x = 1 ↔ ¬ good_function_structure_probabilistic_independence_bounds σ approximation_step_frobenius_approximation_convergence (κ x)) (conjunction_measure_additive H1 H2)
    (fun x i => of_submodule (σ < min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ x) (slice_u i₀ i))) fun x b => by
      show ((∀ i, b i = 1 ↔ σ < wt fun r : approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i) => κ x r) ∧ (o x = 1 ↔ ∃ i, b i = 1)) ↔ _
      simp only [← fiber_count_equals_weight_of_kappa, not_iff_weight_exceeds hl, funext_iff, eq_ite_iff_eq_one_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (exists_congr h1).symm⟩
  refine degree_monotone_circuit_complexity_encoding H ?_
  have hs := fiber_card_sum_le_card_R (approximation_step_frobenius_approximation_convergence := approximation_step_frobenius_approximation_convergence) (k := k) (i₀ := i₀)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  nlinarith

lemma degree_bound_sum_over_product {Q : Type} [Fintype Q] (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, depends_on_single_coord (κ · q r)) :
    expressible_by_small_shifted_circuit (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : bool_vec T → ι → F =>
      of_submodule (∀ j, ∑ q : bool_vec T × Q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ (x q.1) q.2) j ≤ σ) := by
  have hb : ∀ i : Fin k × Bool, expressible_by_small_shifted_circuit (10 ^ 5 * (card (Q × approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i)) + (T + 1) ^ 2))
      fun x : bool_vec T → ι → F => of_submodule (∑ g, wt (fun p : Q × approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i) => κ (x g) p.1 p.2.1) ≤ σ) :=
    fun i => by
      have hc : card (Q × approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i)) ≤ 2 ^ T := by
        rw [Fintype.card_prod]
        exact le_trans (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) hQ
      exact weight_sum_indicator_complexity (ι := ι) (T := T) (J := Q × approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i)) (a := fun x p => κ x p.1 p.2.1)
        (fun p => hκ _ _) σ hc
  have wt_prod_fubini : ∀ {A B : Type} [Fintype A] [Fintype B] (f : A → B → F),
      wt (fun p : A × B => f p.1 p.2) = ∑ a, wt (f a) := by
    intro A B _ _ f
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  refine approx_monotone_increasing (degree_sum_of_product hb) ?_ fun x => ?_
  · have hs := fiber_card_sum_le_card_R (approximation_step_frobenius_approximation_convergence := approximation_step_frobenius_approximation_convergence) (k := k) (i₀ := i₀)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    nlinarith
  · rw [indicator_prod_eq_forall]
    refine prop_to_field_indicator_iff ((sum_bound_restriction_to_image hl (fun q : bool_vec T × Q => κ (x q.1) q.2)).trans (forall_congr' fun i => ?_))
    rw [Fintype.sum_prod_type]
    simp only [fiber_count_equals_weight_of_kappa]
    exact iff_of_eq (congrArg (· ≤ σ) (Finset.sum_congr rfl fun g _ =>
      (wt_prod_fubini fun (q : Q) (r : approximation_structure_probabilistic_independence_bounds approximation_step_frobenius_approximation_convergence (slice_u i₀ i)) => κ (x g) q r).symm))

def sign_to_pair (e : coproduct_type ≃ Fin w) (n : ℕ) (t : coproduct_type) : F := inv_fun_decode w n (e t)
lemma equiv_nat_encoding (e : coproduct_type ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : coproduct_type → F) :
    t = sign_to_pair e n ↔ fin_function_fin_equiv_combinatorics (fun i => t (e.symm i)) = n := by
  constructor
  · rintro rfl
    simp only [sign_to_pair, Equiv.apply_symm_apply]
    exact binary_inverse_left h
  · intro ht
    funext t'
    simpa [sign_to_pair] using congrFun (encode_injective_circuit_complexity_encoding_4 ht) (e t')
lemma encoding_injective_on_range (e : coproduct_type ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, sign_to_pair e a = sign_to_pair e b → a = b := by
  intro a ha b hb hab
  have h1 := (equiv_nat_encoding e (lt_of_lt_of_le ha h) (sign_to_pair e a)).1 rfl
  have h2 := (equiv_nat_encoding e (lt_of_lt_of_le hb h) (sign_to_pair e a)).1 hab
  exact h1.symm.trans h2

lemma combined_encoding_bound [Nonempty ι] [Fintype coproduct_type] (e : coproduct_type ≃ Fin w) (left_kernel_of_one_minus_eps : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ coproduct_type → F} {c' : (ι → F) → J' → Bool ⊕ coproduct_type → F} (hc : ∀ j t, depends_on_single_coord (c · j t))
    (hc' : ∀ j t, depends_on_single_coord (c' · j t)) :
    expressible_by_small_circuit (10 * (card J + card J' + 1) * (w + 1)) fun x => of_submodule (choice_fn_consistency (sign_to_pair e) (c x) (c' x)) := by
  have h_bound_product : card coproduct_type = w := by simpa using Fintype.card_congr e
  have Hc := field_element_count_encoding (ι := ι ⊕ Fin (card J + 1) × Fin w) (J := J) (w := w)
    (act := fun y j => c (fun i => y (.inl i)) j (.inl true)) (r := fun y t k => y (.inr (t, k)))
    (fun j => (hc j _).reindex_2 _) (fun t k => Comp.depends_on_single_coord.block_to_move _)
  have Hn : ∀ j : J, expressible_by_small_circuit (1 + card coproduct_type) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      of_submodule (c (fun i => y (.inl i)) j (.inl false) = 0 ∧
        ∀ t, c (fun i => y (.inl i)) j (.inr t) = y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) :=
    fun j => conjunction_measure_additive (measurable_ternary_op (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c (fun i => y (.inl i)) j (.inl false)) ((hc j _).reindex_2 _)
        (Comp.depends_on_single_coord.const 0) (Comp.depends_on_single_coord.const 0) fun a _ _ => a = 0)
      (measurable_congr_circuit_complexity_encoding (equality_indicator_bound (K := coproduct_type) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c (fun i => y (.inl i)) j (.inr t))
        (g := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => y (.inr (Fin.castSucc (Fintype.equivFin J j), e t))) (fun t => (hc j _).reindex_2 _)
        (fun t => Comp.depends_on_single_coord.block_to_move _)) fun y => prop_to_field_indicator_iff funext_iff.symm)
  have lattice_reindexing_linear_maps : ∀ j' : J', expressible_by_small_circuit (1 + (card coproduct_type + (5 * w + 1))) fun y : ι ⊕ Fin (card J + 1) × Fin w → F =>
      of_submodule (c' (fun i => y (.inl i)) j' (.inl false) = 1 ∧
        (∀ t, c' (fun i => y (.inl i)) j' (.inr t) = inv_fun_decode w (equiv_fin_index_combined_choice_construction j') (e t)) ∧
        (c' (fun i => y (.inl i)) j' (.inl true) = 1 ↔
          fin_function_fin_equiv_combinatorics (inv_fun_decode w (equiv_fin_index_combined_choice_construction j')) < fin_function_fin_equiv_combinatorics (fun i => y (.inr (Fin.last _, i))) ∨
          fin_function_fin_equiv_combinatorics (inv_fun_decode w (equiv_fin_index_combined_choice_construction j')) = fin_function_fin_equiv_combinatorics (fun i => y (.inr (Fin.last _, i))) ∧ (0 : F) = 1)) :=
    fun j' => conjunction_measure_additive (measurable_ternary_op (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl false)) ((hc' j' _).reindex_2 _)
        (Comp.depends_on_single_coord.const 0) (Comp.depends_on_single_coord.const 0) fun a _ _ => a = 1)
      (conjunction_measure_additive (measurable_congr_circuit_complexity_encoding (equality_indicator_bound (K := coproduct_type) (f := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) t => c' (fun i => y (.inl i)) j' (.inr t))
          (g := fun _ t => inv_fun_decode w (equiv_fin_index_combined_choice_construction j') (e t)) (fun t => (hc' j' _).reindex_2 _) (fun t => Comp.depends_on_single_coord.const _))
          fun y => prop_to_field_indicator_iff funext_iff.symm)
        (h_sum_indicator_eq.vector_comparison_complexity w (a := fun _ => inv_fun_decode w (equiv_fin_index_combined_choice_construction j')) (b := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) i => y (.inr (Fin.last _, i)))
          (ci := fun _ => 0) (co := fun (y : ι ⊕ Fin (card J + 1) × Fin w → F) => c' (fun i => y (.inl i)) j' (.inl true)) (fun _ => Comp.depends_on_single_coord.const _)
          (fun _ => Comp.depends_on_single_coord.block_to_move _) (Comp.depends_on_single_coord.const 0) ((hc' j' _).reindex_2 _)))
  have H := group_encoding_reduction (G := Fin (card J + 1)) (w := w)
    (v := fun x g => product_bound_theta_110 (fun j => c x j (.inl true) = 1) g)
    (fun x g => lt_of_le_of_lt (Finset.card_le_univ _) left_kernel_of_one_minus_eps)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        ∀ t, c x j (.inr t) = inv_fun_decode w (n (Fin.castSucc (Fintype.equivFin J j))) (e t)) ∧
      ∀ j', c' x j' (.inl false) = 1 ∧ (∀ t, c' x j' (.inr t) = inv_fun_decode w (equiv_fin_index_combined_choice_construction j') (e t)) ∧
        (c' x j' (.inl true) = 1 ↔ equiv_fin_index_combined_choice_construction j' < n (Fin.last _)))
    Hc (measurable_congr_circuit_complexity_encoding (conjunction_measure_additive (universal_quantifier_measure_bound Hn) (universal_quantifier_measure_bound lattice_reindexing_linear_maps)) fun y => prop_to_field_indicator_iff ?_)
  · refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding H fun x => prop_to_field_indicator_iff ?_) ?_
    · have hrk : ∀ j, rank_in_subset (fun j => c x j (.inl true) = 1) j =
          product_bound_theta_110 (fun j => c x j (.inl true) = 1) (Fintype.equivFin J j) := fun j => rfl
      have derivation_valuation_transfer_from_hypotheses : product_bound_theta_110 (fun j => c x j (.inl true) = 1) (card J) = count_ones fun j => c x j (.inl true) = 1 := by
        rw [count_predicate_full_range]; unfold count_ones; convert rfl
      simp only [choice_fn_consistency, combined_choice_fn_on_J, combined_choice_fn_on_Jprime, funext_iff, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr,
        Bool.cond_true, Bool.cond_false, sign_to_pair, indicator_eq_one, Fin.val_castSucc, Fin.val_last, derivation_valuation_transfer_from_hypotheses, eq_ite_iff_eq_one_iff, hrk,
        forall_and, and_true]
      tauto
    · simp only [Fintype.card_fin, h_bound_product]
      nlinarith
  · have hb : ∀ g i, y (.inr (g, i)) = inv_fun_decode w (fin_function_fin_equiv_combinatorics fun i => y (.inr (g, i))) i := fun g i => congrFun (encode_injective_circuit_complexity_encoding_4 (a := fun i => y (.inr (g, i))) rfl) i
    have group_action_jet_smoothness : ∀ j' : J', equiv_fin_index_combined_choice_construction j' < 2 ^ w := fun j' => lt_of_lt_of_le (index_lt_card_combined_choice_construction j') hJ'
    simp only [binary_inverse_left (group_action_jet_smoothness _), zero_ne_one, and_false, or_false]
    simp only [← hb]

variable [Fintype P] [Fintype W₀] {auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → valuation_and_derivative_properties} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma complexity_bound_first [Nonempty ι] (h : expressible_by_small_circuit_val s auxiliary_structure_analytic_functions_and_graded_rings) (ha : depends_on_single_coord a) (hp : ∀ i, depends_on_single_coord (p · i)) (hy : ∀ i, depends_on_single_coord (y · i)) :
    expressible_by_small_circuit (10 * card W₀ + 10 * s) fun x => y_common_value auxiliary_structure_analytic_functions_and_graded_rings (a x) (p x) (y x) := by
  have hl : ∀ i, depends_on_single_coord fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact measurable_congr_circuit_complexity_encoding (ite_complexity_bound_circuit_complexity_encoding ha (equality_indicator_bound hy fun _ => Comp.depends_on_single_coord.const 0) ((expressible_by_small_circuit.lift h).comp hl)) fun x => rfl
lemma complexity_bound_second [Nonempty ι] (h : expressible_by_small_circuit_val s auxiliary_structure_analytic_functions_and_graded_rings) (ha : depends_on_single_coord a) (hp : ∀ i, depends_on_single_coord (p · i)) (hy : ∀ i, depends_on_single_coord (y · i)) :
    expressible_by_small_circuit (10 * s + 10 * (card P + card W₀)) fun x => indicator_one_else_zero_pair auxiliary_structure_analytic_functions_and_graded_rings (a x) (p x) (y x) := by
  have hl : ∀ i, depends_on_single_coord fun x => Sum.elim (p x) (y x) i := by
    rintro (i | i)
    exacts [hp i, hy i]
  exact measurable_congr_circuit_complexity_encoding (ite_complexity_bound_circuit_complexity_encoding ha ((expressible_by_small_circuit.lift h).comp hl)
    (conjunction_measure_additive (equality_indicator_bound hp fun _ => Comp.depends_on_single_coord.const 0) (equality_indicator_bound hy fun _ => Comp.depends_on_single_coord.const 0))) fun x => rfl

end combined_choice_construction
end
end entropy_decomposition_determinant.circuit_complexity_encoding
