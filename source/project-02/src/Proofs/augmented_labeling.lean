module

public import Proofs.local_map_transfer_relation

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

structure weighted_labeling_data : Type 1 where
  L : Type
  X : L → Type
  [h_fintype_7 : Fintype L]
  [h_decidable_eq_7 : DecidableEq L]
  [mul_fintype : ∀ l, Fintype (X l)]
  d : L → euclidean_plane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  wt_blank_zero : ∀ l, wt l (blank l) = 0

attribute [instance] weighted_labeling_data.h_fintype_7 weighted_labeling_data.h_decidable_eq_7 weighted_labeling_data.mul_fintype

inductive augmented_label (L : Type) : Type
  | o | z | t
  | fiber_product_construction (l : L)
  deriving DecidableEq

namespace augmented_label
variable {L : Type}

def lift_equiv_unique (L : Type) : Option (Option (Option L)) ≃ augmented_label L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => fiber_product_construction l
  invFun | o => none | z => some none | t => some (some none) | fiber_product_construction l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (augmented_label L) := Fintype.ofEquiv _ (lift_equiv_unique L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : augmented_label L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (fiber_product_construction l) := by
  rw [← (lift_equiv_unique L).prod_comp]
  simp only [Fintype.prod_option, mul_assoc]
  rfl

@[reducible] def flat_case_split (O Z K : Type) (X : L → Type) : augmented_label L → Type := augmented_label.rec O Z K X

def augmented_label_family_mkv {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) : ∀ v, flat_case_split O Z K X v :=
  augmented_label.rec a b k x

def ratio_map (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, flat_case_split O Z K X v where
  toFun p := augmented_label_family_mkv p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (fiber_product_construction l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem augmented_label_family_surjective {O Z K : Type} {X : L → Type} (x : ∀ v, flat_case_split O Z K X v) : ∃ a b k y, x = augmented_label_family_mkv a b k y :=
  ⟨_, _, _, _, ((ratio_map O Z K X).right_inv x).symm⟩

end augmented_label

def weighted_labeling_data.var_selector (H : weighted_labeling_data) (h s : ℝ) : augmented_label H.L → euclidean_plane := augmented_label.rec 0 !₂[0, h] !₂[0, s] H.d

structure bounded_val_structure (H : weighted_labeling_data) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [h_fintype_o : Fintype O]
  [fin_equiv_zmod_modular_update_probability_3 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] bounded_val_structure.h_fintype_o bounded_val_structure.fin_equiv_zmod_modular_update_probability_3

namespace bounded_val_structure
variable {H : weighted_labeling_data} {K : Type} [Fintype K]

@[reducible] def flat_instance_construction (A : bounded_val_structure H K) (h s : ℝ) : flat_instance_indexed_norm_entropy_fiber where
  V := augmented_label H.L
  X := augmented_label.flat_case_split A.O A.Z K H.X
  mul_fintype := augmented_label.rec A.h_fintype_o A.fin_equiv_zmod_modular_update_probability_3 inferInstance H.mul_fintype
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.fiber_product_construction l)
  y := H.var_selector h s
  wt := augmented_label.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  kronecker_delta_index := 0

variable {A B C : bounded_val_structure H K} {h s G : ℝ}

theorem cost_evaluation_formula (A : bounded_val_structure H K) (h s : ℝ) (a b k x) :
    (A.flat_instance_construction h s).step_integral (augmented_label.augmented_label_family_mkv a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  have : (A.flat_instance_construction h s).step_integral (augmented_label.augmented_label_family_mkv a b k x) = A.w a + 0 + 0 + ∑ l, H.wt l (x l) + 0 :=
    congrArg (· + (0 : ℝ)) (augmented_label.sum_eq _)
  simpa using this

theorem cost_evaluation_blank (A : bounded_val_structure H K) (h s : ℝ) (a b k) : (A.flat_instance_construction h s).step_integral (augmented_label.augmented_label_family_mkv a b k H.blank) = A.w a := by
  simp [cost_evaluation_formula, H.wt_blank_zero]

def approximation_data_structure_inner_product_convergence (A B : bounded_val_structure H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧ ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem approximation_data_structure_inner_product_convergence.mapped_sub (hr : A.approximation_data_structure_inner_product_convergence B) (h s : ℝ) : (A.flat_instance_construction h s).structure_dominance_transitive_closure (B.flat_instance_construction h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M : augmented_label H.L → (∀ v, (A.flat_instance_construction h s).X v) → (∀ v, (B.flat_instance_construction h s).X v) → ℚ := fun v x x' =>
    augmented_label.rec (P (x .o) (x' .o)) (Q (x .z) (x' .z)) (if x' .t = x .t then 1 else 0)
      (fun l => if x' (.fiber_product_construction l) = x (.fiber_product_construction l) then 1 else 0) v
  have key : ∀ a b k x a' b' k' x', ∏ v, M v (augmented_label.augmented_label_family_mkv a b k x) (augmented_label.augmented_label_family_mkv a' b' k' x') =
      if k' = k ∧ x' = x then P a a' * Q b b' else 0 := fun a b k x a' b' k' x' => by
    rw [augmented_label.prod_eq]
    change P a a' * Q b b' * (if k' = k then 1 else 0) * ∏ l, (if x' l = x l then (1 : ℚ) else 0) = _
    rw [prod_ite_zero]
    by_cases hk : k' = k <;> simp [hk, funext_iff]
  refine flat_instance_indexed_norm_entropy_fiber.matrix_reduction_step.mapped_sub (transfer_via_local_forms (H.var_selector h s) M ?_ ?_ ?_)
  · rintro (_ | _ | _ | l) x₁ x₂ x₁' x₂' e e'
    · simp only [M, e .o rfl, e' .o rfl]
    · simp only [M, e .z rfl, e' .z rfl]
    · simp only [M, e .t rfl, e' .t rfl]
    · simp only [M, e (.fiber_product_construction l) rfl, e' (.fiber_product_construction l) rfl]
  · intro x
    obtain ⟨a, b, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
    refine (hT a b k x).trans (Eq.trans ?_ (@Equiv.sum_comp _ _ _ _ (_) _ (augmented_label.ratio_map B.O B.Z K H.X) _))
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
    change _ = ∑ k', ∑ x', (∏ v, M v (augmented_label.augmented_label_family_mkv a b k x) (augmented_label.augmented_label_family_mkv a' b' k' x')) * B.T a' b' k' x'
    simp [key, ite_and]
  · intro x x' _ h1
    obtain ⟨a, b, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
    obtain ⟨a', b', k', x', rfl⟩ := augmented_label.augmented_label_family_surjective x'
    rw [key] at h1
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := ite_ne_right_iff.1 h1
    rw [cost_evaluation_formula, cost_evaluation_formula]
    exact add_le_add_left (hw _ _ (left_ne_zero_of_mul h2)) _

omit [Fintype K] in
theorem approximation_data_structure_inner_product_convergence.approx_intro (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.approximation_data_structure_inner_product_convergence B := by
  classical
  refine ⟨fun a a' => if a' = f a then 1 else 0, fun b b' => if b' = g b then 1 else 0, fun a b k x => ?_,
    fun a a' h => ?_⟩
  · simp [hT, ite_mul]
  · rw [(ite_ne_right_iff.1 h).1]
    exact hw a

@[reducible] def add (A B : bounded_val_structure H K) : bounded_val_structure H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => bounded_val_structure.add

omit [Fintype K] in
theorem approximation_data_structure_inner_product_convergence.Le_add_right (hr : A.approximation_data_structure_inner_product_convergence B) (C : bounded_val_structure H K) : (A ⊞ C).approximation_data_structure_inner_product_convergence (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0,
    Sum.elim (fun b => Sum.elim (Q b) 0) fun c => Sum.elim 0 fun c' => if c' = c then 1 else 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b <;> simp [hT]
  · rintro (a | a) (a' | a') h
    · exact hw a a' h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

omit [Fintype K] in
theorem approx_add_comm (A B : bounded_val_structure H K) : (A ⊞ B).approximation_data_structure_inner_product_convergence (B ⊞ A) :=
  .approx_intro Sum.swap Sum.swap (by rintro (_ | _) (_ | _) <;> rfl) (by rintro (_ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem approx_add_assoc_left (A B C : bounded_val_structure H K) : ((A ⊞ B) ⊞ C).approximation_data_structure_inner_product_convergence (A ⊞ B ⊞ C) :=
  .approx_intro (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> exact le_rfl)

omit [Fintype K] in
theorem approx_add_assoc_right (A B C : bounded_val_structure H K) : (A ⊞ B ⊞ C).approximation_data_structure_inner_product_convergence ((A ⊞ B) ⊞ C) :=
  .approx_intro (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) <;> exact le_rfl)

omit [Fintype K] in
theorem approx_le_add_right (A B : bounded_val_structure H K) : A.approximation_data_structure_inner_product_convergence (A ⊞ B) := .approx_intro .inl .inl (fun _ _ => rfl) fun _ => le_rfl

end bounded_val_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
