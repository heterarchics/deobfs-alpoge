module
public import Proofs.complexity_degree_bounds_encoding
public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G closed_ball_in_X is_norm_on_R2 N : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype is_norm_on_R2] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : tensor_decomposition_data H G is_norm_on_R2 ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : closed_ball_in_X × N ≃ bool_vec l) (v₀ : H) (i₀ : G)
  (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X is_norm_on_R2 ((Bool × Fin β) × N) (bool_vec l)) (e' : H × Bool × Fin β ≃ Fin r)

def tensor_product_bound_product (x : H → Bool × Fin β → polynomial_function l) (b : closed_ball_in_X) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def local_factor_ld (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → polynomial_function l) : valuation_and_derivative_properties :=
  of_submodule (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.tensor_decomposition_full e (a (.inr ((false, i₀), 0))) else 1) * T.slope_at_prime e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def count_below_r (κ : ℕ) (s : optional_bool) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → polynomial_function l) : valuation_and_derivative_properties :=
  of_submodule (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (of_submodule (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.multivariate_eval fl κ s (tensor_product_bound_product ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def equiv_split_ld : ((closed_ball_in_X → (H × G) × Fin ld × N → F) × (H × G → polynomial_function l)) ≃ (H × G → Fin (ld + 1) → polynomial_function l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma tensor_expansion_none_case (h : group_action_transitive fl) (x : H → Bool × Fin β → polynomial_function l) :
    ∑ θ : H × G → Fin (ld + 1) → polynomial_function l, ∏ v, local_factor_ld T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (core_morphism_map fl v q.1) q.2) =
      T.multivariate_eval fl κ none (tensor_product_bound_product ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (equiv_split_ld ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [local_factor_ld, equiv_split_ld, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  refine (group_action_sum_factorization h i₀ fun v y => (if v = v₀ then T.tensor_decomposition_full e y else 1) *
    T.slope_at_prime e v y (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (core_morphism_map fl v p.1, p.2)).trans ?_
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rfl

variable {fl} in
lemma tensor_expansion_state_case (h : group_action_transitive fl) (s : optional_bool) (x : H → Bool × Fin β → polynomial_function l) :
    ∑ θ : H × G → Fin r → polynomial_function l, ∏ v, count_below_r T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (core_morphism_map fl v q.1) q.2) =
      T.multivariate_eval fl κ s (tensor_product_bound_product ε x) := by
  have : Nonempty H := ⟨v₀⟩
  refine (group_action_sum_factorization h i₀ fun v (Θ : Fin r → polynomial_function l) => of_submodule (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.multivariate_eval fl κ s (tensor_product_bound_product ε fun u t => Θ (e' (u, t))) else 1).trans ?_
  have key : ∀ Θ : Fin r → polynomial_function l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun i => x (e'.symm i).1 (e'.symm i).2 := by
    refine fun Θ => ⟨fun hΘ => funext fun i => ?_, by rintro rfl v t; simp⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := e'.surjective i
    simp [hΘ]
  simp only [Finset.prod_mul_distrib, indicator_prod_eq_forall, Fintype.prod_ite_eq', key, indicator_delta_right, Equiv.symm_apply_apply]

variable [Val] {T} (hd : expressible_by_small_circuit 1 T.subsequence_convergence) (boolean_component_weight : ∀ v, expressible_by_small_circuit 1 (T.lift_modular v))
  (hF : parameter_size_constraints_complexity_degree_bounds H G closed_ball_in_X is_norm_on_R2 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma conditional_product_preserves_property {ι : Type} {s : ℕ} {Φ : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) (p : Prop) [Decidable p] :
    expressible_by_small_circuit s fun x => if p then Φ x else 1 := by
  by_cases hp : p
  · exact measurable_congr_circuit_complexity_encoding h fun x => by simp [hp]
  · exact measurable_congr_circuit_complexity_encoding constant_one_complexity fun x => by simp [hp]

include hd boolean_component_weight hF
lemma tensor_component_bound_none (v : H) :
    matrix_transform_vanishing ((2 * card G + 1) * 2 ^ l + 400404 * stdBasis_x (card closed_ball_in_X) R σ) (local_factor_ld T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × bool_vec l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  unfold matrix_transform_vanishing
  refine expressible_by_small_circuit.mono (expressible_by_small_circuit.mul (universal_quantifier_measure_bound fun p => equality_indicator_bound (f := fun x q => x (.inr (p, 0), q))
      (g := fun x q => x (.inr ((false, i₀), 0), q)) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _)
    (expressible_by_small_circuit.mul (conditional_product_preserves_property (bounded_degree_encoding hd hF e (Θ := fun x q => x (.inr ((false, i₀), 0), q)) fun _ => depends_on_single_coord.block_to_move _) (v = v₀))
      (complexity_of_parametrized_family boolean_component_weight hF e v (Θ := fun x q => x (.inr ((false, i₀), 0), q))
        (x := fun x b p => x (.inl p.1, ε (b, p.2))) (w := fun x b p => x (.inr (p.1, p.2.1.succ), ε (b, p.2.2)))
        (fun _ => depends_on_single_coord.block_to_move _) (fun _ _ => depends_on_single_coord.block_to_move _) fun _ _ => depends_on_single_coord.block_to_move _))) (le_of_eq ?_) fun x => rfl
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

lemma tensor_component_bound_state (t₀ : Fin β) (s : optional_bool) (v : H) :
    matrix_transform_vanishing ((2 * card G * r + 2 * β) * 2 ^ l + 402 * stdBasis_x (card closed_ball_in_X) R σ) (count_below_r T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × bool_vec l) := ⟨(.inl (true, t₀), 0)⟩
  unfold matrix_transform_vanishing
  refine expressible_by_small_circuit.mono (expressible_by_small_circuit.mul (universal_quantifier_measure_bound fun p => universal_quantifier_measure_bound fun t => equality_indicator_bound (f := fun x q => x (.inr (p, t), q))
      (g := fun x q => x (.inr ((false, i₀), t), q)) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _)
    (expressible_by_small_circuit.mul (universal_quantifier_measure_bound fun t => equality_indicator_bound (f := fun x q => x (.inr ((false, i₀), e' (v, t)), q))
      (g := fun x q => x (.inl t, q)) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _)
      (conditional_product_preserves_property (valuation_bound_at_level hd boolean_component_weight hF fl s (X := fun x b k => x (.inr ((false, i₀), e' (k.1, k.2.1)), ε (b, k.2.2)))
        fun _ _ => depends_on_single_coord.block_to_move _) (v = v₀)))) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  · simp only [count_below_r]
    congr 1
    exact prop_to_field_indicator_iff (forall_congr' fun p => funext_iff.symm)

include ε v₀ i₀ e in
lemma tensor_existence_with_bound {fl} (h : group_action_transitive fl) (hβ : 0 < β) : ∃ A : bounded_approximation_arrays.group_assignment_family (polynomial_function l) H G β ld,
    (∀ (x : H → Bool × Fin β → polynomial_function l) s, ∑ θ : H × G → Fin (bounded_approximation_arrays.group_side_count (card H) β ld s) → polynomial_function l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (core_morphism_map fl v q.1) q.2) = T.multivariate_eval fl κ s (tensor_product_bound_product ε x)) ∧
    ∀ s v, matrix_transform_vanishing ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * stdBasis_x (card closed_ball_in_X) R σ) (A s v) := by
  have hc : card (H × Bool × Fin β) = 2 * β * card H := by simp [Fintype.card_prod]; ring
  let e' := Fintype.equivFinOfCardEq hc
  refine ⟨fun s => match s with
    | none => local_factor_ld T ε v₀ i₀ e
    | some c => count_below_r T fl ε v₀ i₀ e' κ (some c), fun x s => ?_, fun s v => ?_⟩
  · cases s with
    | none => exact tensor_expansion_none_case T ε v₀ i₀ e h x
    | some c => exact tensor_expansion_state_case T ε v₀ i₀ e' h (some c) x
  · cases s with
    | none =>
      refine degree_monotone_circuit_complexity_encoding (tensor_component_bound_none ε v₀ i₀ e hd boolean_component_weight hF v) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
      nlinarith
    | some c =>
      refine degree_monotone_circuit_complexity_encoding (tensor_component_bound_state fl ε v₀ i₀ e' hd boolean_component_weight hF ⟨0, hβ⟩ (some c) v) (add_le_add (Nat.mul_le_mul_right _ ?_) (by omega))
      nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
