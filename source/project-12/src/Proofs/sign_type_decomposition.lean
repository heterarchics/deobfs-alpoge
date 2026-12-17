module

public import Proofs.tensor_decomposition_eval

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G closed_ball_in_X solution_structure_valuation_derivation_core L Y X : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype solution_structure_valuation_derivation_core] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def factorizable_with_finite_types (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (map_2 fl v p.1, p.2)) : ℤ)

lemma sign_type_decomposition_from_lambda {Λ : Type} {M : ℕ} {choice_alpha_exponential_bound : DecidableEq H} {choice_lower_bound : Fintype (H × G)}
    {choice_K_times_bound_choice_cardinality_bounds_2 : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @tensor_sign_decomposition_2 H (H × G) _ choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (scalar_smooth_implies_vector_smooth : (L → F) → Λ) : factorizable_with_finite_types Y fl (fun y v => scalar_smooth_implies_vector_smooth fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let mv_polynomial_split_var_equiv : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (scalar_smooth_implies_vector_smooth x) fun p => mv_polynomial_split_var_equiv fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => mv_polynomial_split_var_equiv)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg mv_polynomial_split_var_equiv (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [map_2, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [map_2, ha]

lemma mono_sign_mul_mono_unit (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : nnreal_weighted_index) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma mono_sign_at_zero (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : nnreal_weighted_index) := by
  rw [mono_sign_mul_mono_unit]; simp [mono, ← AddMonoidAlgebra.one_def]
def prop_to_sign (p : Prop) : SignType := if p then 1 else 0
lemma mono_prop_to_sign_at_zero (j : ℕ) (p : Prop) : mono j (prop_to_sign p, 0) = ite_one_zero p := by
  by_cases h : p <;> simp [mono_sign_at_zero, prop_to_sign, h]
lemma extend_preserves_predicate_complexity_degree_bounds_2 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : partition_block X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : term_index_type J z ↪ (solution_structure_valuation_derivation_core → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def compute_first_component (u : (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (field_element_from_index nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (prop_to_sign (I (toX fun p => u (.inr p))), 0) fun d => B.slice_function lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def compute_second_component (v : H) (u : (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (field_element_from_index nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (prop_to_sign (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma first_component_bounded {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(compute_first_component lo hi B I toX nm u).2| ≤ D := by
  rw [compute_first_component]
  split_ifs
  · refine extend_preserves_predicate_complexity_degree_bounds_2 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [partition_block.slice_function, abs_le] <;> omega
  · simp
lemma second_component_bounded {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(compute_second_component B nm v₀ A v u).2| ≤ D := by
  refine extend_preserves_predicate_complexity_degree_bounds_2 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def mk_interval (j : ℕ) : tensor_decomposition_data H G solution_structure_valuation_derivation_core L Y where
  subsequence_convergence u := mono j (compute_first_component lo hi B I toX nm u)
  lift_modular v u := mono j (compute_second_component B nm v₀ A v u)
  good c y h := by simp [compute_first_component, h, mono_sign_at_zero]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (map_2 fl v p.1, p.2)) : ℤ))

include hA in
lemma strategy_sum_equals_term (j : ℕ) (st : term_index_type J z) (y : H × L → F) :
    ∑ u, (mk_interval lo hi B I toX nm v₀ A j).component_eval_map fl (field_element_from_index nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [tensor_decomposition_data.component_eval_map, mk_interval, compute_first_component, compute_second_component, Sum.elim_inl, Sum.elim_inr, (encode_state_injective nm).extend_apply, encode_state_inl_eq_one_iff, ← mul_sum]
  rcases st with a | o
  · have : ¬ bool_injection (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, mono_sign_at_zero, Sum.elim_inl, partition_block.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => mono_sign_mul_mono_unit _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ boolean_component_weight => by simp [boolean_component_weight, mono_sign_at_zero]) (by simp)]
    simp
  · have : bool_injection (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, mono_prop_to_sign_at_zero, prod_ite_eq_ite_all]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (map_2 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_indicator_unique_exists (p := True) (by simp) (by simp), prop_to_field_indicator_true, mul_one]
    rcases o with _ | d
    exacts [mono_prop_to_sign_at_zero _ _, rfl]

lemma strategy_sum_zero_for_non_state (j : ℕ) {c : weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} (hc : ¬ ∃ st, field_element_from_index nm st = c) (y : H × L → F) :
    ∑ u, (mk_interval lo hi B I toX nm v₀ A j).component_eval_map fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [mk_interval, compute_second_component, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma strategy_second_component_equals (j : ℕ) (s : optional_bool) (x : closed_ball_in_X → H × L → F) :
    (mk_interval lo hi B I toX nm v₀ A j).multivariate_eval fl κ s x = B.product_eval lo hi j κ I (fun b => toX (x b)) s := by
  rw [tensor_decomposition_data.multivariate_eval, sum_reindex_complexity_degree_bounds nm s (fun b c => ∑ u, (mk_interval lo hi B I toX nm v₀ A j).component_eval_map fl c (x b) u)
    fun b c hc => strategy_sum_zero_for_non_state lo hi B I toX nm v₀ A fl j hc _]
  simp only [strategy_sum_equals_term lo hi B I toX nm v₀ A fl hA, partition_block.product_eval]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
