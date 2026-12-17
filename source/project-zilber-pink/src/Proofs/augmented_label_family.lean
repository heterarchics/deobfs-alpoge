module

public import Proofs.local_map_morphism

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

structure weighted_labeling_data : Type 1 where
  L : Type
  X : L → Type
  [h_fintype_9 : Fintype L]
  [h_decidable_eq_6 : DecidableEq L]
  [mul_fintype : ∀ l, Fintype (X l)]
  d : L → grid_pair
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  wt_blank_zero : ∀ l, wt l (blank l) = 0

attribute [instance] weighted_labeling_data.h_fintype_9 weighted_labeling_data.h_decidable_eq_6 weighted_labeling_data.mul_fintype

inductive augmented_label (L : Type) : Type
  | o | z | t
  | fiber_product_construction (l : L)
  deriving DecidableEq

namespace augmented_label
variable {L : Type}

def option_equiv_index_type (L : Type) : Option (Option (Option L)) ≃ augmented_label L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => fiber_product_construction l
  invFun | o => none | z => some none | t => some (some none) | fiber_product_construction l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (augmented_label L) := Fintype.ofEquiv _ (option_equiv_index_type L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : augmented_label L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (fiber_product_construction l) := by
  rw [← (option_equiv_index_type L).prod_comp]
  simp [Fintype.prod_option, option_equiv_index_type, mul_assoc]

@[reducible] def height_bind_le (O Z K : Type) (X : L → Type) : augmented_label L → Type := augmented_label.rec O Z K X

def mk_state {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, height_bind_le O Z K X v :=
  augmented_label.rec a b k x

def cone_target_map (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, height_bind_le O Z K X v where
  toFun p := mk_state p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (fiber_product_construction l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem state_surjective {O Z K : Type} {X : L → Type} (x : ∀ v, height_bind_le O Z K X v) :
    ∃ a b k y, x = mk_state a b k y :=
  ⟨_, _, _, _, ((cone_target_map O Z K X).right_inv x).symm⟩

end augmented_label

def weighted_labeling_data.valuation_subring_from_prime_ideal_valuation_galois_descent (H : weighted_labeling_data) (h s : ℝ) : augmented_label H.L → grid_pair := augmented_label.rec 0 !₂[0, h] !₂[0, s] H.d

structure theta_function_properties_trace_identities_and_valuation_bounds (H : weighted_labeling_data) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [h_fintype_o : Fintype O]
  [fin_equiv_zmod_modular_update_probability_3 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] theta_function_properties_trace_identities_and_valuation_bounds.h_fintype_o theta_function_properties_trace_identities_and_valuation_bounds.fin_equiv_zmod_modular_update_probability_3

namespace theta_function_properties_trace_identities_and_valuation_bounds
variable {H : weighted_labeling_data} {K : Type} [Fintype K]

@[reducible] def flat_instance_construction (A : theta_function_properties_trace_identities_and_valuation_bounds H K) (h s : ℝ) : flat_instance_indexed_norm_entropy_fiber where
  V := augmented_label H.L
  X := augmented_label.height_bind_le A.O A.Z K H.X
  mul_fintype := augmented_label.rec A.h_fintype_o A.fin_equiv_zmod_modular_update_probability_3 inferInstance H.mul_fintype
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.fiber_product_construction l)
  y := H.valuation_subring_from_prime_ideal_valuation_galois_descent h s
  wt := augmented_label.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  w_is_grade_zero := 0

variable {A B C : theta_function_properties_trace_identities_and_valuation_bounds H K} {h s G : ℝ}

theorem eval_state_with_weight (A : theta_function_properties_trace_identities_and_valuation_bounds H K) (h s : ℝ) (a b k x) :
    (A.flat_instance_construction h s).step_integral (augmented_label.mk_state a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, augmented_label.sum_eq, augmented_label.mk_state]

theorem eval_blank_state (A : theta_function_properties_trace_identities_and_valuation_bounds H K) (h s : ℝ) (a b k) :
    (A.flat_instance_construction h s).step_integral (augmented_label.mk_state a b k H.blank) = A.w a := by
  simp [eval_state_with_weight, H.wt_blank_zero]

def approximation_data_structure_inner_product_convergence (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem approximation_data_structure_inner_product_convergence.g_S_bound (hr : A.approximation_data_structure_inner_product_convergence B) (h s : ℝ) : (A.flat_instance_construction h s).structure_dominance_transitive_closure (B.flat_instance_construction h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : augmented_label H.L) (x : ∀ v, augmented_label.height_bind_le A.O A.Z K H.X v) (x' : ∀ v, augmented_label.height_bind_le B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .fiber_product_construction l => if x (.fiber_product_construction l) = x' (.fiber_product_construction l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (augmented_label.mk_state a b k y) (augmented_label.mk_state a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [augmented_label.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (local_factorization_implies_morphism (H.valuation_subring_from_prime_ideal_valuation_galois_descent h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := augmented_label.state_surjective x
    let _ : ∀ v, Fintype (augmented_label.height_bind_le B.O B.Z K H.X v) := (B.flat_instance_construction h s).mul_fintype
    have hl : ∀ p, augmented_label.cone_target_map B.O B.Z K H.X p = augmented_label.mk_state p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (augmented_label.cone_target_map B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, augmented_label.mk_state]
  · intro x x' _ kernel_nonzero
    obtain ⟨a, b, k, y, rfl⟩ := augmented_label.state_surjective x
    obtain ⟨a', b', k', y', rfl⟩ := augmented_label.state_surjective x'
    rw [hM] at kernel_nonzero
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at kernel_nonzero with hk
      exacts [⟨hk, kernel_nonzero⟩, absurd rfl kernel_nonzero]
    rw [eval_state_with_weight, eval_state_with_weight]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem approximation_data_structure_inner_product_convergence.dominates_of_map (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.approximation_data_structure_inner_product_convergence B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' kernel_nonzero => ?_⟩
  obtain rfl : f a = a' := by simpa using kernel_nonzero
  exact hw a

@[reducible] def add (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => theta_function_properties_trace_identities_and_valuation_bounds.add

omit [Fintype K] in
theorem approximation_data_structure_inner_product_convergence.approx_add_shift (hr : A.approximation_data_structure_inner_product_convergence B) (C : theta_function_properties_trace_identities_and_valuation_bounds H K) : (A ⊞ C).approximation_data_structure_inner_product_convergence (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') kernel_nonzero <;> simp [I] at kernel_nonzero ⊢
    · exact hw a a' kernel_nonzero
    · simp [kernel_nonzero]

omit [Fintype K] in
theorem dominates_add_comm (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : (A ⊞ B).approximation_data_structure_inner_product_convergence (B ⊞ A) :=
  approximation_data_structure_inner_product_convergence.dominates_of_map Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem dominates_add_assoc_forward (A B C : theta_function_properties_trace_identities_and_valuation_bounds H K) : ((A ⊞ B) ⊞ C).approximation_data_structure_inner_product_convergence (A ⊞ B ⊞ C) :=
  approximation_data_structure_inner_product_convergence.dominates_of_map (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem dominates_add_assoc_backward (A B C : theta_function_properties_trace_identities_and_valuation_bounds H K) : (A ⊞ B ⊞ C).approximation_data_structure_inner_product_convergence ((A ⊞ B) ⊞ C) :=
  approximation_data_structure_inner_product_convergence.dominates_of_map (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem dominates_add_le (A B : theta_function_properties_trace_identities_and_valuation_bounds H K) : A.approximation_data_structure_inner_product_convergence (A ⊞ B) :=
  approximation_data_structure_inner_product_convergence.dominates_of_map Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end theta_function_properties_trace_identities_and_valuation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
