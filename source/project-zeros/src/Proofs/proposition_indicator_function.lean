module

public import Proofs.mean_width_properties

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation

open Classical in
def of_submodule (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem positive_eq_one (h : p) : of_submodule p = 1 := if_pos h
theorem negative_eq_zero (h : ¬p) : of_submodule p = 0 := if_neg h
@[simp] theorem prop_to_field_indicator_true : of_submodule True = 1 := positive_eq_one trivial
@[simp] theorem prop_to_field_indicator_false : of_submodule False = 0 := negative_eq_zero not_false
theorem prop_to_field_indicator_iff (h : p ↔ q) : of_submodule p = of_submodule q := congrArg of_submodule (propext h)
theorem indicator_decidable_eq_ite_weighted_sum_evaluation_3 [Decidable p] : of_submodule p = if p then 1 else 0 := by
  by_cases h : p <;> simp [of_submodule, h]
theorem indicator_ne_zero_implies_weighted_sum_evaluation_3 (h : of_submodule p ≠ 0) : p := Classical.byContradiction fun hp => h (negative_eq_zero hp)

theorem truth_value_conjunction_multiplicative : of_submodule (p ∧ q) = of_submodule p * of_submodule q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [of_submodule, hp, hq]

theorem indicator_prod_eq_forall {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, of_submodule (r i) = of_submodule (∀ i, r i) := by
  by_cases h : ∀ i, r i <;> simp [of_submodule, prod_ite_zero, h]

theorem sum_indicator_eq_single_weighted_sum_evaluation {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, of_submodule (i = a) * g i = g a := by
  classical
  simp [of_submodule]

theorem sum_indicator_eq_single_symm {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, of_submodule (a = i) * g i = g a := by
  classical
  simp [of_submodule]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

def house_norm (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.marginalize {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, of_submodule (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  rw [h k hk y']; simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [sum_indicator_eq_single_weighted_sum_evaluation]

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.marginalize (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk y']

theorem Loc.of_composition_weighted_sum_evaluation_3 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk y', one_mul]

theorem Loc.extract_state {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = of_submodule (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.marginalize G (fun _ => σ) fun k hk y' => by
    rw [hf' k hk, ← sum_indicator_eq_single_weighted_sum_evaluation (φ k) (G y')]
    exact sum_congr rfl fun i _ => by rw [hf k hk, mul_comm]

theorem Loc.of_equivalence_relation {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = of_submodule (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  letI s : Setoid Y := ⟨R, hR⟩
  refine ⟨fun y' y => G y y' * of_submodule (y = (⟦y⟧ : Quotient s).out), fun k hk y' => ?_⟩
  have hc : ∀ y, y = (⟦y⟧ : Quotient s).out ∧ R y (φ k) ↔ y = (⟦φ k⟧ : Quotient s).out :=
    fun y => ⟨fun h => h.1.trans (congrArg Quotient.out (Quotient.sound h.2)), by
      rintro rfl; exact ⟨by rw [Quotient.out_eq], Quotient.mk_out (s := s) _⟩⟩
  simp only [hf k hk, hf' k hk, mul_assoc, ← truth_value_conjunction_multiplicative, fun y => prop_to_field_indicator_iff (hc y)]
  exact (congrFun (hG _ _ (Quotient.mk_out (φ k))) y').symm.trans
    ((sum_indicator_eq_single_weighted_sum_evaluation _ fun y => G y y').symm.trans (sum_congr rfl fun y _ => mul_comm _ _))

end loc

theorem loc_invariant_under_equiv [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    approximation_data_structure_inner_product_convergence (house_norm c' f') (house_norm c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [factor_sum_product, house_norm, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem mul_product_weighted_sum_evaluation (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    of_product (house_norm c f) (house_norm c' f') =
      house_norm (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [of_product, house_norm, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem pi_product {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    indexed_mul (fun i => house_norm (fun _ => 1) (f i)) =
      house_norm (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [indexed_mul, house_norm, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem flat_measure_range (F : Flat) (y : P → euclidean_plane) (S : Finset P) :
    F.g (fun v : S => y v) = mean_width (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (nonneg_indexed_norm_entropy_fiber_3 Bornology.isBounded_empty)
        ((mono_indexed_norm_entropy_fiber_3 (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (singleton_zero_2 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.flat_mean_sup_projection_equals_g, eq_range]
    congr 1; ext; simp

def x_implies_M (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  house_norm (fun _ : A => 1) fun p l x => of_submodule (p ∈ S → x = l)

omit [DecidableEq P] in
theorem y_map_decomposition_via_embedding {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ x_implies_M A S = c • of_finset_x S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, Nat.cast_ne_zero.2 Fintype.card_ne_zero, funext fun x => ?_⟩
    simp [x_implies_M, house_norm, of_finset_x]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [x_implies_M, house_norm, one_mul, indicator_prod_eq_forall, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => negative_eq_zero fun h => hl (h u hu).symm]
    exact (prop_to_field_indicator_iff ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans indicator_decidable_eq_ite_weighted_sum_evaluation_3

theorem nonzero_weighted_sum_evaluation_3 {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : x_implies_M A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := y_map_decomposition_via_embedding (A := A) S
  rw [h]; exact smul_ne_zero hc (basis_element_nonzero_entropy_decomposition_determinant _)

theorem flat_val_of_indicator_partition (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → euclidean_plane) :
    F.val (mk_problem_instance (x_implies_M A S) y) = mean_width (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := y_map_decomposition_via_embedding (A := A) S
  rw [h, F.smul hc, F.subset_uniform_entropy, flat_measure_range]

omit [Fintype P] [DecidableEq P] in
def is_isometric_embedding {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem agree_on_indexed_sets_is_equivalence {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (is_isometric_embedding (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem product_equivalence {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section multivariate_eval
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def multivariate_eval : (P → ∀ n, L n) → ℚ := house_norm (fun _ : ∀ n, L n => 1) fun p l x => of_submodule (is_isometric_embedding S p x l)

omit [DecidableEq P] in
theorem decomposition_weighted_sum_evaluation : multivariate_eval L S = indexed_mul (X := fun n (_ : P) => L n) fun n => x_implies_M (L n) (S n) := by
  refine Eq.trans ?_ (pi_product fun n p (l x : L n) => of_submodule (p ∈ S n → x = l)).symm
  simp only [multivariate_eval, is_isometric_embedding, indicator_prod_eq_forall]

variable [∀ n, Nonempty (L n)]

theorem nonzero_weighted_sum_evaluation_4 : multivariate_eval L S ≠ 0 := by
  rw [decomposition_weighted_sum_evaluation]; exact tensor_product_nonzero_entropy_decomposition_determinant fun n => nonzero_weighted_sum_evaluation_3 (S n)

theorem flat_val_formula (F : Flat) (y : P → euclidean_plane) :
    F.val (mk_problem_instance (multivariate_eval L S) y) = ∑ n, mean_width (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [decomposition_weighted_sum_evaluation, F.indexed_mul]
  · exact sum_congr rfl fun n _ => flat_val_of_indicator_partition F (S n) y
  · exact fun n => nonzero_weighted_sum_evaluation_3 (S n)

end multivariate_eval

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
