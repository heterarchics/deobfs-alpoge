module

public import Proofs.dyadic_decomposition_conjecture
public import Proofs.integer_representable_equivalence

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

open decomposition_data_ball_containment_transcendence

variable {V P Y Y' : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [Fintype Y']
  {augmented_label : V → Type} {en : P → Bool → V}

def sign_type_decomposition_exists_sign_decomposition_obstruction (en : P → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, augmented_label v) → ℤ) : Prop :=
  ∃ A : ∀ v, augmented_label v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : P → Y, ∏ v, (A v (x v) y : ℤ)

omit [DecidableEq V] in
theorem sign_type_decomposition_exists_sign_decomposition_obstruction.sign_decomposition_cardinality_invariant {t : (∀ v, augmented_label v) → ℤ} (h : sign_type_decomposition_exists_sign_decomposition_obstruction en Y t) (hY : Fintype.card Y' = Fintype.card Y) :
    sign_type_decomposition_exists_sign_decomposition_obstruction en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp => congrArg e (hy p hp), fun x => ?_⟩
  rw [ht]
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl P) e) _ _ fun y => rfl).symm

theorem sign_decomposition_equiv_fin {l : ℕ} {t : (∀ v, augmented_label v) → ℤ} : tensor_sign_decomposition_2 en (fun _ => l) t ↔ sign_type_decomposition_exists_sign_decomposition_obstruction en (Fin (2 ^ l)) t :=
  Iff.rfl

omit [DecidableEq V] in
theorem zero_function_has_sign_decomposition [Nonempty V] : sign_type_decomposition_exists_sign_decomposition_obstruction (augmented_label := augmented_label) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩

omit [DecidableEq V] in
theorem sign_type_decomposition_exists_sign_decomposition_obstruction.bounded_by_card_product {t : (∀ v, augmented_label v) → ℤ} (h : sign_type_decomposition_exists_sign_decomposition_obstruction en Y t) (x : ∀ v, augmented_label v) :
    |t x| ≤ Fintype.card Y ^ Fintype.card P := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans_eq (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp

omit [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] in
private theorem en_surjective [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (v : V) :
    ∃ p b, en p b = v :=
  hc (fun v => ∃ p b, en p b = v) (fun p => iff_of_true ⟨p, false, rfl⟩ ⟨p, true, rfl⟩)
    (en (Classical.arbitrary P) false) v ⟨_, _, rfl⟩

omit [DecidableEq V] in
theorem sum_over_index {N : Type} [Fintype N] [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, augmented_label v) → ℤ} (ht : ∀ c, sign_type_decomposition_exists_sign_decomposition_obstruction en Y (t c)) : sign_type_decomposition_exists_sign_decomposition_obstruction en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  choose edge h_edge_surj using en_surjective hc
  let B : ∀ v, augmented_label v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (edge v)).2 then A (y (edge v)).2 v x fun p => (y p).1 else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · have he := hy _ (h_edge_surj v)
    refine if_congr (forall₂_congr fun p hp => by rw [hy p hp, he]) ?_ rfl
    rw [he]
    exact hA _ v x _ _ fun p hp => by rw [hy p hp]
  simp only [Finset.sum_apply, ht]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun (q : N × (P → Y)) p => (q.2 p, q.1)) ?_ _ _ (fun y hy => ?_) fun q => ?_
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    exact Prod.ext (congrArg (fun z => (z (Classical.arbitrary P)).2) h)
      (funext fun p => congrArg (fun z => (z p).1) h)
  ·
    by_contra h0
    have hloc : ∀ p b, (y p).2 = (y (edge (en p b))).2 := fun p b => by
      by_contra kernel_nonzero
      refine h0 (prod_eq_zero (mem_univ (en p b)) ?_)
      simp only [B]
      rw [ite_eq_right fun h => kernel_nonzero (h p ⟨b, rfl⟩), SignType.coe_zero]
    let p₀ := Classical.arbitrary P
    have cubic_diophantine_bound_for_helper_fn : ∀ v, (y (edge v)).2 = (y p₀).2 := fun v =>
      hc (fun v => (y (edge v)).2 = (y p₀).2) (fun p => by rw [← hloc, ← hloc]) _ v (hloc p₀ false).symm
    exact hy ⟨((y p₀).2, fun p => (y p).1), funext fun p => Prod.ext rfl ((hloc p false).trans (cubic_diophantine_bound_for_helper_fn _)).symm⟩
  · simp [B]

theorem sum_preserves_encoding_property [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (left_kernel_of_one_minus_eps : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, augmented_label v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, tensor_sign_decomposition_2 en (fun _ => l) (t j)) :
    tensor_sign_decomposition_2 en (fun _ => l + w) (∑ j ∈ s, t j) := by
  classical
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let t' : Fin (2 ^ w) → (∀ v, augmented_label v) → ℤ := Function.extend (Fin.castLE left_kernel_of_one_minus_eps) (fun j => if j ∈ s then t j else 0) 0
  have hinj := Fin.castLE_injective left_kernel_of_one_minus_eps
  have hsum : ∑ j ∈ s, t j = ∑ c, t' c := by
    rw [← Fintype.sum_ite_mem]
    exact Fintype.sum_of_injective _ hinj _ _ (fun c hc => Function.extend_apply' _ _ _ hc)
      fun j => by simp only [t', hinj.extend_apply]
  have ht' : ∀ c, sign_type_decomposition_exists_sign_decomposition_obstruction en (Fin (2 ^ l)) (t' c) := fun c => by
    by_cases hc : ∃ j, Fin.castLE left_kernel_of_one_minus_eps j = c
    · obtain ⟨j, rfl⟩ := hc
      simp only [t', hinj.extend_apply]
      split_ifs
      exacts [ht j, zero_function_has_sign_decomposition]
    · simp only [t', Function.extend_apply' _ _ _ hc]
      exact zero_function_has_sign_decomposition
  rw [hsum, sign_decomposition_equiv_fin]
  exact (sum_over_index hc ht').sign_decomposition_cardinality_invariant (by simp [pow_add])

abbrev extended_index_type_height_bound_main_4 (en : P → Bool → V) (v : V) : Type := {q : P × Bool // en q.1 q.2 = v}

def indicator_balanced (en : P → Bool → V) (Y : Type) [DecidableEq Y] (z : ∀ v, extended_index_type_height_bound_main_4 en v → Y) : ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0

variable [DecidableEq Y]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem indicator_is_integral : Integral (indicator_balanced en Y) := fun z => by
  unfold indicator_balanced
  split_ifs
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem indicator_nonzero_sign_decomposition_obstruction [Nonempty Y] : indicator_balanced en Y ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ _ => Classical.arbitrary Y, by simp [indicator_balanced]⟩

theorem indicator_sign_decomposition_obstruction : integer_representable (edge_indicator en fun _ => Y) (indicator_balanced en Y) :=
  integer_representable.sub' (fun _ z q => z q.1.1) fun _ => rfl

theorem sign_type_realization {X : V → Type} {n : ℕ} (A : ∀ v, X v → (Fin n → extended_index_type_height_bound_main_4 en v → Y) → SignType)
    (r : ∀ v, augmented_label v → X v) : ∃ t : (∀ v, augmented_label v) → ℤ, sign_type_decomposition_exists_sign_decomposition_obstruction en (Fin n → Y) t ∧
      ∀ x, sign_type_apply A (power_sum_product_bound n (indicator_balanced en Y)) (fun v => r v (x v)) = t x := by
  refine ⟨_, ⟨fun v x y => A v (r v x) fun i (q : extended_index_type_height_bound_main_4 en v) => y q.1.1 i, fun v x y y' hy => ?_, fun _ => rfl⟩,
    fun x => ?_⟩
  · exact congrArg (A v (r v x)) (funext₂ fun i q => congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i)
  push_cast
  refine (Fintype.sum_of_injective (fun (y : P → Fin n → Y) (v : V) (i : Fin n) (q : extended_index_type_height_bound_main_4 en v) => y q.1.1 i) ?_ _ _
    (fun z hz => ?_) fun y => ?_).symm
  · exact fun y y' h => funext₂ fun p i => congrArg (fun z => z (en p false) i ⟨(p, false), rfl⟩) h
  · by_contra h0
    have cubic_diophantine_bound_for_helper_fn : ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ := fun i => by
      by_contra kernel_nonzero
      exact right_ne_zero_of_mul h0 (prod_eq_zero (mem_univ i) (ite_eq_right kernel_nonzero))
    refine hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, ?_⟩
    funext v i ⟨⟨p, b⟩, hq⟩
    subst hq
    cases b
    exacts [rfl, cubic_diophantine_bound_for_helper_fn i p]
  · simp [power_sum_product_bound, indicator_balanced]

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
