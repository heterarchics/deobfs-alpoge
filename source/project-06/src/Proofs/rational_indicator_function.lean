module

public import Proofs.schmidt_mean_width

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation

open Classical in
def is_unit_of_is_unit_submodule (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem indicator_of_true (h : p) : is_unit_of_is_unit_submodule p = 1 := ite_eq_left h
theorem indicator_of_false (h : ¬p) : is_unit_of_is_unit_submodule p = 0 := ite_eq_right h
@[simp] theorem prop_to_field_indicator_true : is_unit_of_is_unit_submodule True = 1 := indicator_of_true trivial
@[simp] theorem prop_to_field_indicator_false : is_unit_of_is_unit_submodule False = 0 := indicator_of_false id
theorem prop_to_field_indicator_iff (h : p ↔ q) : is_unit_of_is_unit_submodule p = is_unit_of_is_unit_submodule q := by rw [propext h]
theorem indicator_decidable_eq_ite_weighted_sum_evaluation_2 [Decidable p] : is_unit_of_is_unit_submodule p = if p then 1 else 0 := by
  split_ifs with h
  exacts [indicator_of_true h, indicator_of_false h]
theorem indicator_ne_zero_implies_weighted_sum_evaluation_2 (h : is_unit_of_is_unit_submodule p ≠ 0) : p := by_contra fun hp => h (indicator_of_false hp)

theorem card_conj : is_unit_of_is_unit_submodule (p ∧ q) = is_unit_of_is_unit_submodule p * is_unit_of_is_unit_submodule q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prod_ite_eq_ite_all {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, is_unit_of_is_unit_submodule (r i) = is_unit_of_is_unit_submodule (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [indicator_of_true h, prod_eq_one fun i _ => indicator_of_true (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [indicator_of_false h, prod_eq_zero (mem_univ i) (indicator_of_false hi)]

theorem sum_indicator_eq_at_weighted_sum_evaluation {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, is_unit_of_is_unit_submodule (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [indicator_of_false hi, zero_mul], indicator_of_true rfl, one_mul]

theorem sum_indicator_rev_eq_at {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, is_unit_of_is_unit_submodule (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sum_indicator_eq_at_weighted_sum_evaluation]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

def has_transition (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.eval_finset_sum_valuation_height_bounds_5 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, is_unit_of_is_unit_submodule (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sum_indicator_eq_at_weighted_sum_evaluation (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.eval_finset_sum_valuation_height_bounds_5 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.of_composition_weighted_sum_evaluation_2 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.extract_state {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = is_unit_of_is_unit_submodule (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.eval_finset_sum_valuation_height_bounds_5 G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sum_indicator_eq_at_weighted_sum_evaluation]

theorem Loc.loc_via_equivalence_relation {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = is_unit_of_is_unit_submodule (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have jacobian_eq : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * is_unit_of_is_unit_submodule (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sum_indicator_eq_at_weighted_sum_evaluation (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← card_conj, mul_comm]
  congr 1
  refine prop_to_field_indicator_iff ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (jacobian_eq _ _ r)⟩
  rw [e]
  exact ⟨(jacobian_eq _ _ (hrep _)).symm, hrep _⟩

end loc

theorem equiv_preserves_partition_function [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    approximation_data_structure_inner_product_convergence (has_transition c' f') (has_transition c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [tensor_contraction, has_transition, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem partition_function_product_rule (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    add_params (has_transition c f) (has_transition c' f') =
      has_transition (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [add_params, has_transition, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem partition_function_dependent_product {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    indexed_mul (fun i => has_transition (fun _ => 1) (f i)) =
      has_transition (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [indexed_mul, has_transition, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem flat_g_equals_measure_range (F : Flat) (y : P → euclidean_plane) (S : Finset P) : F.g (fun v : S => y v) = mean_width (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : mean_width ∅ = 0 := le_antisymm (diameter_singleton_zero 0 ▸ diameter_monotone (Set.empty_subset _) Bornology.isBounded_singleton)
      (diameter_nonneg_indexed_norm_entropy_fiber Bornology.isBounded_empty)
    rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.f_g_eq, schmidt_bound_equals_mean_width_of_range, Set.image_eq_range]
    rfl

def x_implies_M (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  has_transition (fun _ : A => 1) fun p l x => is_unit_of_is_unit_submodule (p ∈ S → x = l)

omit [DecidableEq P] in
theorem indicator_partition_function_proportional {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ x_implies_M A S = c • constant_on_finset_indicator S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [x_implies_M, has_transition, constant_on_finset_indicator]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [x_implies_M, has_transition, one_mul, prod_ite_eq_ite_all, one_smul, constant_on_finset_indicator, ← indicator_decidable_eq_ite_weighted_sum_evaluation_2]
  rw [Fintype.sum_eq_single (x u) fun l hl => indicator_of_false fun h => hl (h u hu).symm]
  exact prop_to_field_indicator_iff ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem indicator_partition_function_nonzero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : x_implies_M A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := indicator_partition_function_proportional (A := A) S
  rw [h]
  exact smul_ne_zero hc (basis_element_nonzero_entropy_decomposition_determinant S)

theorem flat_val_of_indicator_partition (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → euclidean_plane) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (x_implies_M A S) y) = mean_width (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := indicator_partition_function_proportional (A := A) S
  rw [h, F.smul hc, F.val_subset_eq_g_times_log_card, flat_g_equals_measure_range]

omit [Fintype P] [DecidableEq P] in
def is_isometric_embedding {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem indexed_agreement_is_equivalence {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (is_isometric_embedding (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem product_equivalence_relation {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section multivariate_eval
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def multivariate_eval : (P → ∀ n, L n) → ℚ := has_transition (fun _ : ∀ n, L n => 1) fun p l x => is_unit_of_is_unit_submodule (is_isometric_embedding S p x l)

omit [DecidableEq P] in
theorem indexed_partition_function_decomposition : multivariate_eval L S = indexed_mul (X := fun n (_ : P) => L n) fun n => x_implies_M (L n) (S n) := by
  simp only [x_implies_M, partition_function_dependent_product, prod_ite_eq_ite_all, multivariate_eval, is_isometric_embedding]

variable [∀ n, Nonempty (L n)]

theorem indexed_partition_function_nonzero : multivariate_eval L S ≠ 0 := indexed_partition_function_decomposition L S ▸ tensor_product_nonzero_entropy_decomposition_determinant fun n => indicator_partition_function_nonzero (S n)

theorem flat_val_entropy_decomposition (F : Flat) (y : P → euclidean_plane) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (multivariate_eval L S) y) = ∑ n, mean_width (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [indexed_partition_function_decomposition, F.indexed_mul _ fun n => indicator_partition_function_nonzero (S n)]
  simp only [flat_val_of_indicator_partition]

end multivariate_eval

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
