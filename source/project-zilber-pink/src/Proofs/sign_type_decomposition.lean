module

public import Proofs.dyadic_decomposition_conjecture
public import Proofs.integer_representable_equivalence

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction

open circuit_complexity_encoding

variable {V P Y Y' : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [Fintype Y'] {augmented_label : V → Type} {en : P → Bool → V}

def sign_type_decomposition_exists_sign_decomposition_obstruction (en : P → Bool → V) (Y : Type) [Fintype Y] (t : (∀ v, augmented_label v) → ℤ) : Prop :=
  ∃ A : ∀ v, augmented_label v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : P → Y, ∏ v, (A v (x v) y : ℤ)

omit [DecidableEq V] in
theorem sign_type_decomposition_exists_sign_decomposition_obstruction.cardinality_invariance {t : (∀ v, augmented_label v) → ℤ} (h : sign_type_decomposition_exists_sign_decomposition_obstruction en Y t)
    (hY : Fintype.card Y' = Fintype.card Y) : sign_type_decomposition_exists_sign_decomposition_obstruction en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e : Y' ≃ Y := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp =>
    congrArg e (hy p hp), fun x =>
    (ht x).trans (Fintype.sum_equiv ((Equiv.refl P).arrowCongr e) _ _ fun _ => rfl).symm⟩

theorem constant_map_equiv_fin_pow {l : ℕ} {t : (∀ v, augmented_label v) → ℤ} :
    tensor_sign_decomposition_2 en (fun _ => l) t ↔ sign_type_decomposition_exists_sign_decomposition_obstruction en (Fin (2 ^ l)) t :=
  Iff.rfl

omit [DecidableEq V] in
theorem zero_function_has_sign_decomposition [Nonempty V] : sign_type_decomposition_exists_sign_decomposition_obstruction (augmented_label := augmented_label) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩

omit [DecidableEq V] in
theorem sign_type_decomposition_exists_sign_decomposition_obstruction.abs_le_implies_bounded_complexity {t : (∀ v, augmented_label v) → ℤ} (h : sign_type_decomposition_exists_sign_decomposition_obstruction en Y t) (x : ∀ v, augmented_label v) :
    |t x| ≤ Fintype.card Y ^ Fintype.card P := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht x]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp

omit [DecidableEq V] in
theorem sum_over_product {N : Type} [Fintype N] [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t : N → (∀ v, augmented_label v) → ℤ} (ht : ∀ c, sign_type_decomposition_exists_sign_decomposition_obstruction en Y (t c)) : sign_type_decomposition_exists_sign_decomposition_obstruction en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  obtain ⟨p₀⟩ := ‹Nonempty P›
  choose q b hq using fun v => hc (fun u => ∃ p b, en p b = u)
    (fun p => ⟨fun _ => ⟨p, true, rfl⟩, fun _ => ⟨p, false, rfl⟩⟩) _ v ⟨p₀, false, rfl⟩
  let B : ∀ v, augmented_label v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (q v)).2 then A (y (q v)).2 v x (Prod.fst ∘ y) else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · simp only [B, hy _ ⟨_, hq v⟩]
    exact if_congr (forall_congr' fun p => imp_congr_right fun hp => by rw [hy p hp])
      (hA _ v x _ _ fun p hp => congrArg Prod.fst (hy p hp)) rfl
  simp only [Finset.sum_apply, ht, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun a p => (a.2 p, a.1)) (fun a a' h => Prod.ext
    (congrArg Prod.snd (congrFun h p₀)) (funext fun p => congrArg Prod.fst (congrFun h p))) _ _
    (fun z hz => ?_) fun a => prod_congr rfl fun v _ => by simp [B, Function.comp_def]
  by_contra h0
  have boolean_component_weight : ∀ v p, (∃ b, en p b = v) → (z p).2 = (z (q v)).2 := fun v => by_contra fun hn =>
    prod_ne_zero_iff.1 h0 v (mem_univ _) (by simp only [B, if_neg hn, SignType.coe_zero])
  have key : ∀ u, (z (q u)).2 = (z p₀).2 := fun u => hc (fun u => (z (q u)).2 = (z p₀).2)
    (fun p => by rw [← boolean_component_weight _ p ⟨false, rfl⟩, ← boolean_component_weight _ p ⟨true, rfl⟩]) _ u (boolean_component_weight _ p₀ ⟨false, rfl⟩).symm
  exact hz ⟨((z p₀).2, Prod.fst ∘ z), funext fun p =>
    Prod.ext rfl ((key (en p false)).symm.trans (boolean_component_weight _ p ⟨false, rfl⟩).symm)⟩

theorem sum_shifted_level [Nonempty P]
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {l w J : ℕ} (left_kernel_of_one_minus_eps : J ≤ 2 ^ w) (t : Fin J → (∀ v, augmented_label v) → ℤ) (s : Finset (Fin J))
    (ht : ∀ j, tensor_sign_decomposition_2 en (fun _ => l) (t j)) :
    tensor_sign_decomposition_2 en (fun _ => l + w) (∑ j ∈ s, t j) := by
  classical
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let u : Fin (2 ^ w) → (∀ v, augmented_label v) → ℤ := fun k =>
    if h : (k : ℕ) < J then (if ⟨k, h⟩ ∈ s then t ⟨k, h⟩ else 0) else 0
  rw [constant_map_equiv_fin_pow, ← Fintype.sum_ite_mem, Fintype.sum_of_injective (Fin.castLE left_kernel_of_one_minus_eps)
    (Fin.castLE_injective left_kernel_of_one_minus_eps) _ u (fun k hk => dif_neg fun h => hk ⟨⟨k, h⟩, rfl⟩)
    fun j => by simp [u]]
  exact (sum_over_product hc fun k => by simp only [u]; split_ifs; exacts [ht _, zero_function_has_sign_decomposition, zero_function_has_sign_decomposition]
    ).cardinality_invariance (by simp [pow_add])

abbrev extended_index_type_height_bound_main_4 (en : P → Bool → V) (v : V) : Type := {q : P × Bool // en q.1 q.2 = v}

def indicator_balanced (en : P → Bool → V) (Y : Type) [DecidableEq Y] (z : ∀ v, extended_index_type_height_bound_main_4 en v → Y) : ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0

variable [DecidableEq Y]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem is_integral_sign_decomposition_obstruction : Integral (indicator_balanced en Y) := fun z => by
  unfold indicator_balanced
  split_ifs
  exacts [⟨1, Int.cast_one.symm⟩, ⟨0, Int.cast_zero.symm⟩]

omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
theorem nonzero_sign_decomposition_obstruction [Nonempty Y] : indicator_balanced en Y ≠ 0 := fun h => by
  simpa [indicator_balanced] using congrFun h fun _ _ => Classical.arbitrary Y

theorem holds_for_sign_decomposition_obstruction : integer_factorizable (edge_indicator en fun _ => Y) (indicator_balanced en Y) :=
  integer_factorizable.sub' (fun _ a q => a q.1.1) fun _ => rfl

theorem exists_witnessing_sign_type {X : V → Type} {n : ℕ}
    (A : ∀ v, X v → (Fin n → extended_index_type_height_bound_main_4 en v → Y) → SignType) (r : ∀ v, augmented_label v → X v) :
    ∃ t : (∀ v, augmented_label v) → ℤ, sign_type_decomposition_exists_sign_decomposition_obstruction en (Fin n → Y) t ∧
      ∀ x, tensor_scaling A (nat_poly_bound_growth_bound_predicates n (indicator_balanced en Y)) (fun v => r v (x v)) = t x := by
  classical
  let e : (P → Fin n → Y) → ∀ v, Fin n → extended_index_type_height_bound_main_4 en v → Y := fun y _ i q => y q.1.1 i
  refine ⟨fun x => ∑ y, ∏ v, (A v (r v (x v)) (e y v) : ℤ), ⟨fun v x y => A v (r v x) (e y v),
    fun v x y y' hy => congrArg (A v (r v x)) (funext fun i => funext fun q =>
      congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i), fun _ => rfl⟩, fun x => ?_⟩
  unfold tensor_scaling factor_sum_product
  push_cast
  refine (Fintype.sum_of_injective e (fun y y' h => funext fun p => funext fun i =>
    congrFun (congrFun (congrFun h (en p false)) i) ⟨(p, false), rfl⟩) _ _ (fun z hz => ?_)
    fun y => ?_).symm
  · by_contra h0
    have hz' : ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ :=
      fun i p => by_contra fun hn =>
        prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) i (mem_univ _) (if_neg fun h => hn (h p))
    exact hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, funext fun v => funext fun i =>
      funext fun ⟨⟨p, b⟩, hq⟩ => by subst hq; cases b; exacts [rfl, hz' i p]⟩
  · simp [nat_poly_bound_growth_bound_predicates, indicator_balanced, e]

end entropy_decomposition_determinant.approximation_lower_bounds.sign_decomposition_obstruction
