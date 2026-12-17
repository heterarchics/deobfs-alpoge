module

public import Proofs.state_encoding_complexity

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

variable {H G closed_ball_in_X solution_structure_valuation_derivation_core L Y P : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype solution_structure_valuation_derivation_core] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def map_2 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure tensor_decomposition_data (H G solution_structure_valuation_derivation_core L Y : Type) where
  subsequence_convergence : ((weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ H × L → F) → nnreal_weighted_index
  lift_modular : H → ((weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ L ⊕ (Bool × G) × Y → F) → nnreal_weighted_index
  good : ∀ c y, c fail ≠ 1 → subsequence_convergence (Sum.elim c y) = 1

variable (T : tensor_decomposition_data H G solution_structure_valuation_derivation_core L Y) (fl : G → Equiv.Perm H)

def tensor_decomposition_data.component_eval_map (c : weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F) (x : H × L → F) (u : (H × G) × Y → F) : nnreal_weighted_index :=
  T.subsequence_convergence (Sum.elim c x) * ∏ v, T.lift_modular v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (map_2 fl v p.1, p.2)))
def tensor_decomposition_data.multivariate_eval (κ : ℕ) (s : optional_bool) (X : closed_ball_in_X → H × L → F) : nnreal_weighted_index :=
  ∑ c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F, ite_one_zero (count_in_range κ s c) * ∏ b, ∑ u, T.component_eval_map fl (c b) (X b) u

def tensor_decomposition_data.zmod_digit_extraction (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F) (sl : Fin (2 * κ) → H × L → F) : nnreal_weighted_index :=
  ∑ y : closed_ball_in_X × H × L → F, ite_one_zero ((∀ q : closed_ball_in_X × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = nth_element (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.subsequence_convergence (Sum.elim (c b) fun p => y (b, p))

lemma tensor_decomposition_data.tensor_decomposition_constrained_eq {c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} (h : count_in_range κ none c) (X : closed_ball_in_X → H × L → F) :
    T.zmod_digit_extraction (κ := κ) c (fun i => nth_element (fun b => c b fail = 1) X i) = ∏ b, T.subsequence_convergence (Sum.elim (c b) (X b)) := by
  let := Val.valuation_trivial
  let y₀ : closed_ball_in_X × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : closed_ball_in_X × H × L → F, ((∀ q : closed_ball_in_X × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      nth_element (fun b => c b fail = 1) X i = nth_element (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : rank_in_subset (fun b => c b fail = 1) q.1 < 2 * κ :=
          (rank_lt_card (S := fun b => c b fail = 1) hq).trans_le (by convert h.fail_count_le_2kappa)
        have := h2 ⟨_, hlt⟩
        rw [nth_at_rank (S := fun b => c b fail = 1) hq, nth_at_rank (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold nth_element
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [tensor_decomposition_data.zmod_digit_extraction, key, sum_ite_eq_right]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev complex_structure_circuit_complexity_encoding (κ : ℕ) (H closed_ball_in_X solution_structure_valuation_derivation_core L P : Type) := closed_ball_in_X × (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X solution_structure_valuation_derivation_core L P)
def tensor_decomposition_data.H_sq_root (Θ : P → F) : nnreal_weighted_index :=
  ite_one_zero (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (ite_one_zero (count_in_range κ none fun b k => Θ (e (.inl (b, k)))) *
    T.zmod_digit_extraction (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def tensor_decomposition_data.twisted_filtration (v : H) (Θ : P → F) (x : closed_ball_in_X → L → F) (w : closed_ball_in_X → (Bool × G) × Y → F) : nnreal_weighted_index :=
  ite_one_zero (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = nth_element (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.lift_modular v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma tensor_decomposition_data.ring (X : closed_ball_in_X → H × L → F) :
    ∑ u : closed_ball_in_X → (H × G) × Y → F, ∑ Θ : P → F, T.H_sq_root e Θ *
      ∏ v, T.twisted_filtration e v Θ (fun b l => X b (v, l)) (fun b p => u b (map_2 fl v p.1, p.2)) = T.multivariate_eval fl κ none X := by
  rw [sum_comm]
  let Φ : (closed_ball_in_X × (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ⊕ Fin (2 * κ) × H × L → F) → nnreal_weighted_index := fun a =>
    ite_one_zero (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = nth_element (fun b => a (.inl (b, fail)) = 1) X i) *
      (ite_one_zero (count_in_range κ none fun b k => a (.inl (b, k))) * T.zmod_digit_extraction (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : closed_ball_in_X → (H × G) × Y → F, ∏ b, ∏ v, T.lift_modular v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (map_2 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : closed_ball_in_X → (H × G) × Y → F, T.H_sq_root e Θ *
      ∏ v, T.twisted_filtration e v Θ (fun b l => X b (v, l)) (fun b p => u b (map_2 fl v p.1, p.2)) =
      ite_one_zero (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [tensor_decomposition_data.H_sq_root, tensor_decomposition_data.twisted_filtration, Φ, prod_mul_distrib, prod_ite_eq_ite_all, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, prop_to_field_indicator_iff (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = nth_element (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : closed_ball_in_X → Prop) i v l, nth_element S (fun b l => X b (v, l)) i l = nth_element S X i (v, l) := fun S i v l => by
        unfold nth_element; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [sum_extend_by_default 0 e e.injective Φ, sum_split_sum_type_circuit_complexity_encoding_2, tensor_decomposition_data.multivariate_eval, ← sum_curry_pair_type]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_curry_pair_type fun sl : Fin (2 * κ) → H × L → F => ite_one_zero (∀ i : Fin (2 * κ), sl i =
    nth_element (fun b => c (b, fail) = 1) X i) * (ite_one_zero (count_in_range κ none fun b k => c (b, k)) * T.zmod_digit_extraction (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => nth_element (fun b => c (b, fail) = 1) X i), sum_ite_eq_right]
  by_cases hc : count_in_range κ none fun b k => c (b, k)
  · rw [T.tensor_decomposition_constrained_eq hc, mul_assoc, sum_prod_distrib_finite fun b (u : (H × G) × Y → F) => ∏ v, T.lift_modular v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (map_2 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [tensor_decomposition_data.component_eval_map, mul_sum]
  · simp only [indicator_of_false hc, zero_mul]

def group_action_transitive (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma transitive_action_product_sum {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : group_action_transitive fl) (i₀ : G) (f : H → Z → nnreal_weighted_index) :
    ∑ θ : H × G → Z, ∏ v, (ite_one_zero (∀ p, θ (map_2 fl v p) = θ (map_2 fl v (false, i₀))) * f v (θ (map_2 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra kernel_nonzero_3
  have h1 : ∀ v p, θ (map_2 fl v p) = θ (v, i₀) := fun v =>
    prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul fun h0 => kernel_nonzero_3 (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [map_2, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
