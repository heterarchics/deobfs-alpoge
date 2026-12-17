module

public import Proofs.complexity_degree_bounds_encoding
public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G closed_ball_in_X dimension_parameters N : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype dimension_parameters] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : tensor_decomposition_data H G dimension_parameters ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : closed_ball_in_X × N ≃ bool_vec l) (v₀ : H) (i₀ : G)
  (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X dimension_parameters ((Bool × Fin β) × N) (bool_vec l)) (e' : H × Bool × Fin β ≃ Fin r)

def conv_finset_prod_bound (x : H → Bool × Fin β → galois_setting l) (b : closed_ball_in_X) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def local_factor_ld (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → galois_setting l) : weight_data :=
  is_unit_of_is_unit_submodule (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.exists_root_extending_independent_tuple e (a (.inr ((false, i₀), 0))) else 1) * T.pair_index_to_nat e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def count_below_r (κ : ℕ) (s : optional_bool) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → galois_setting l) : weight_data :=
  is_unit_of_is_unit_submodule (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (is_unit_of_is_unit_submodule (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.multivariate_eval fl κ s (conv_finset_prod_bound ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def equiv_split_ld : ((closed_ball_in_X → (H × G) × Fin ld × N → F) × (H × G → galois_setting l)) ≃ (H × G → Fin (ld + 1) → galois_setting l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma sum_product_identity_ld (h : analytic_connection_data fl) (x : H → Bool × Fin β → galois_setting l) :
    ∑ θ : H × G → Fin (ld + 1) → galois_setting l, ∏ v, local_factor_ld T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (map_2 fl v q.1) q.2) =
      T.multivariate_eval fl κ none (conv_finset_prod_bound ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (equiv_split_ld ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [local_factor_ld, equiv_split_ld, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [transitive_action_product_sum h i₀ fun v Θ => (if v = v₀ then T.exists_root_extending_independent_tuple e Θ else 1) * T.pair_index_to_nat e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (map_2 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma sum_product_identity_r (h : analytic_connection_data fl) (s : optional_bool) (x : H → Bool × Fin β → galois_setting l) :
    ∑ θ : H × G → Fin r → galois_setting l, ∏ v, count_below_r T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (map_2 fl v q.1) q.2) =
      T.multivariate_eval fl κ s (conv_finset_prod_bound ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [count_below_r, Sum.elim_inl, Sum.elim_inr]
  rw [transitive_action_product_sum h i₀ fun v (Θ : Fin r → galois_setting l) => is_unit_of_is_unit_submodule (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.multivariate_eval fl κ s (conv_finset_prod_bound ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → galois_setting l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_ite_eq_ite_all, prod_ite_eq', mem_univ, ite_true, key, sum_ite_eq_right, Equiv.symm_apply_apply]

variable [Val] {T} (hd : is_pi_partial_homeomorph 1 T.degree_valuation_equivalence) (ratio_le_sum_cross : ∀ v, is_pi_partial_homeomorph 1 (T.lift_modular v))
  (hF : parameter_size_constraints_complexity_degree_bounds H G closed_ball_in_X dimension_parameters ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma conditional_preserves_bound {ι : Type} {s : ℕ} {Φ : (ι → F) → weight_data} (h : is_pi_partial_homeomorph s Φ) (p : Prop) [Decidable p] :
    is_pi_partial_homeomorph s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, constant_one_is_low_complexity]

include hd ratio_le_sum_cross hF
lemma local_factor_ld_complexity_bound (v : H) :
    bidegree_submodule ((2 * card G + 1) * 2 ^ l + 400404 * mem_and_inv_mem_implies_reduction_nonzero (card closed_ball_in_X) R σ) (local_factor_ld T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × bool_vec l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine degree_monotone_circuit_complexity_encoding ((measurable_forall fun p : Bool × G => agreement_indicator_degree_bound (K := bool_vec l) (fun _ => depends_on_single_coord.G_base_variable _) fun _ => depends_on_single_coord.G_base_variable _).mul
    ((conditional_preserves_bound (bounded_degree_encoding hd hF e fun _ => depends_on_single_coord.G_base_variable _) _).mul
      (bounded_degree_triple_composition ratio_le_sum_cross hF e v (fun _ => depends_on_single_coord.G_base_variable _) (fun _ _ => depends_on_single_coord.G_base_variable _) fun _ _ => depends_on_single_coord.G_base_variable _))) (le_of_eq ?_)
  simp
  ring

lemma local_factor_r_complexity_bound (t₀ : Fin β) (s : optional_bool) (v : H) :
    bidegree_submodule ((2 * card G * r + 2 * β) * 2 ^ l + 402 * mem_and_inv_mem_implies_reduction_nonzero (card closed_ball_in_X) R σ) (count_below_r T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × bool_vec l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((measurable_forall fun p : Bool × G => measurable_forall fun t : Fin r => agreement_indicator_degree_bound (K := bool_vec l)
      (fun k => depends_on_single_coord.G_base_variable (Sum.inr (p, t), k)) fun k => depends_on_single_coord.G_base_variable (Sum.inr ((false, i₀), t), k)).mul
    ((measurable_forall fun t : Bool × Fin β => agreement_indicator_degree_bound (K := bool_vec l) (fun k => depends_on_single_coord.G_base_variable (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => depends_on_single_coord.G_base_variable (Sum.inl t, k)).mul (conditional_preserves_bound (nonvanishing_under_val hd ratio_le_sum_cross hF fl s (X := fun a => conv_finset_prod_bound ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => depends_on_single_coord.G_base_variable _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [count_below_r, funext_iff (β := fun _ : Fin r => galois_setting l)]

include ε v₀ i₀ e in
lemma existence_bounded_decomposition {fl} (h : analytic_connection_data fl) (hβ : 0 < β) : ∃ A : bounded_approximation_arrays.group_assignment_family (galois_setting l) H G β ld,
    (∀ (x : H → Bool × Fin β → galois_setting l) s, ∑ θ : H × G → Fin (bounded_approximation_arrays.group_side_count (card H) β ld s) → galois_setting l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (map_2 fl v q.1) q.2) = T.multivariate_eval fl κ s (conv_finset_prod_bound ε x)) ∧
    ∀ s v, bidegree_submodule ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * mem_and_inv_mem_implies_reduction_nonzero (card closed_ball_in_X) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => local_factor_ld T ε v₀ i₀ e
    | some c => count_below_r T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [sum_product_identity_ld T ε v₀ i₀ e h x, sum_product_identity_r T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact degree_monotone_circuit_complexity_encoding (local_factor_ld_complexity_bound ε v₀ i₀ e hd ratio_le_sum_cross hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact degree_monotone_circuit_complexity_encoding (local_factor_r_complexity_bound fl ε v₀ i₀ e' hd ratio_le_sum_cross hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.complexity_degree_bounds
