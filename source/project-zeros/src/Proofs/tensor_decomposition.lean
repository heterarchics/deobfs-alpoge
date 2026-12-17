module
public import Proofs.embedding_complexity_bounds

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

variable {H G closed_ball_in_X is_norm_on_R2 L Y P : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype is_norm_on_R2] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def core_morphism_map (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure tensor_decomposition_data (H G is_norm_on_R2 L Y : Type) where
  subsequence_convergence : ((weight_support_and_adic_conditions ⊕ is_norm_on_R2) ⊕ H × L → F) → valuation_and_derivative_properties
  lift_modular : H → ((weight_support_and_adic_conditions ⊕ is_norm_on_R2) ⊕ L ⊕ (Bool × G) × Y → F) → valuation_and_derivative_properties
  good : ∀ c y, c fail ≠ 1 → subsequence_convergence (Sum.elim c y) = 1

variable (T : tensor_decomposition_data H G is_norm_on_R2 L Y) (fl : G → Equiv.Perm H)

def tensor_decomposition_data.block_diagonal_matrix_house_bound_infrastructure (c : weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) (x : H × L → F) (u : (H × G) × Y → F) : valuation_and_derivative_properties :=
  T.subsequence_convergence (Sum.elim c x) * ∏ v, T.lift_modular v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (core_morphism_map fl v p.1, p.2)))
def tensor_decomposition_data.multivariate_eval (κ : ℕ) (s : optional_bool) (X : closed_ball_in_X → H × L → F) : valuation_and_derivative_properties :=
  ∑ c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F, of_submodule (count_in_range κ s c) * ∏ b, ∑ u, T.block_diagonal_matrix_house_bound_infrastructure fl (c b) (X b) u

def tensor_decomposition_data.tensor_decomposition_constrained (c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) (sl : Fin (2 * κ) → H × L → F) : valuation_and_derivative_properties :=
  ∑ y : closed_ball_in_X × H × L → F, of_submodule ((∀ q : closed_ball_in_X × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = nth_element (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.subsequence_convergence (Sum.elim (c b) fun p => y (b, p))

lemma tensor_decomposition_data.tensor_product_decomposition_complexity_degree_bounds {c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F} (h : count_in_range κ none c) (X : closed_ball_in_X → H × L → F) :
    T.tensor_decomposition_constrained (κ := κ) c (fun i => nth_element (fun b => c b fail = 1) X i) = ∏ b, T.subsequence_convergence (Sum.elim (c b) (X b)) := by
  classical
  let _ : Val := Val.sub_base_case
  have key : ∀ y : closed_ball_in_X × H × L → F, ((∀ q : closed_ball_in_X × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), nth_element (fun b => c b fail = 1) X i = nth_element (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨rank_in_subset (fun b => c b fail = 1) b, (enumeration_index_lt_card (S := fun b => c b fail = 1) hb).trans_le (by convert h.fail_count_le_2kappa)⟩
        simp only [enumeration_lookup_at_index (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [sectional_currying, sectional_currying]
      exact congrFun (extend_congr_on_support fun j hj => by simp [hj]) _
  simp only [tensor_decomposition_data.tensor_decomposition_constrained, key, indicator_delta_right]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev complex_structure_circuit_complexity_encoding (κ : ℕ) (H closed_ball_in_X is_norm_on_R2 L P : Type) := closed_ball_in_X × (weight_support_and_adic_conditions ⊕ is_norm_on_R2) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X is_norm_on_R2 L P)
def tensor_decomposition_data.tensor_decomposition_full (Θ : P → F) : valuation_and_derivative_properties :=
  of_submodule (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (of_submodule (count_in_range κ none fun b k => Θ (e (.inl (b, k)))) *
    T.tensor_decomposition_constrained (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def tensor_decomposition_data.slope_at_prime (v : H) (Θ : P → F) (x : closed_ball_in_X → L → F) (w : closed_ball_in_X → (Bool × G) × Y → F) : valuation_and_derivative_properties :=
  of_submodule (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = nth_element (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.lift_modular v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma tensor_decomposition_data.ring (X : closed_ball_in_X → H × L → F) :
    ∑ u : closed_ball_in_X → (H × G) × Y → F, ∑ Θ : P → F, T.tensor_decomposition_full e Θ *
      ∏ v, T.slope_at_prime e v Θ (fun b l => X b (v, l)) (fun b p => u b (core_morphism_map fl v p.1, p.2)) = T.multivariate_eval fl κ none X := by
  classical
  let _ : Val := Val.sub_base_case
  let Ψ : (closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F) → (Fin (2 * κ) → H × L → F) → valuation_and_derivative_properties := fun c sl =>
    of_submodule (sl = fun i : Fin (2 * κ) => nth_element (fun b => c b fail = 1) X i) * (of_submodule (count_in_range κ none c) * (T.tensor_decomposition_constrained c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.lift_modular v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (core_morphism_map fl v p.1, p.2)))))
  have hS : ∀ (S : closed_ball_in_X → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = nth_element S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => nth_element S X i := by
    intro S sl
    simp only [funext_iff, sectional_currying, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F, (∑ u : closed_ball_in_X → (H × G) × Y → F, ∏ v, ∏ b,
      T.lift_modular v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (core_morphism_map fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.lift_modular v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (core_morphism_map fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sum_prod_distrib_finite (X := fun _ : closed_ball_in_X => (H × G) × Y → F) fun b w => ∏ v,
        T.lift_modular v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (core_morphism_map fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : closed_ball_in_X → (H × G) × Y → F, T.tensor_decomposition_full e Θ *
      ∏ v, T.slope_at_prime e v Θ (fun b l => X b (v, l)) (fun b p => u b (core_morphism_map fl v p.1, p.2)) =
      of_submodule (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [tensor_decomposition_data.slope_at_prime, Finset.prod_mul_distrib, indicator_prod_eq_forall]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      prop_to_field_indicator_iff (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, tensor_decomposition_data.tensor_decomposition_full]
    ring
  have hD : ∀ c : closed_ball_in_X → weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F, ∑ sl, Ψ c sl = of_submodule (count_in_range κ none c) * ∏ b, ∑ u, T.block_diagonal_matrix_house_bound_infrastructure fl (c b) (X b) u := by
    intro c
    simp only [Ψ, indicator_delta_right]
    by_cases h : count_in_range κ none c
    · rw [T.tensor_product_decomposition_complexity_degree_bounds h X]
      congr 1
      simp only [tensor_decomposition_data.block_diagonal_matrix_house_bound_infrastructure, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [negative_eq_zero h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, of_submodule (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : closed_ball_in_X × (weight_support_and_adic_conditions ⊕ is_norm_on_R2) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        sum_extend_by_default (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : closed_ball_in_X × (weight_support_and_adic_conditions ⊕ is_norm_on_R2) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := sum_split_sum_type_circuit_complexity_encoding_2 _
    _ = ∑ c' : closed_ball_in_X × (weight_support_and_adic_conditions ⊕ is_norm_on_R2) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sum_curry_pair_type fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sum_curry_pair_type fun c => ∑ sl, Ψ c sl
    _ = T.multivariate_eval fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def group_action_transitive (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma group_action_sum_factorization {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : group_action_transitive fl) (i₀ : G) (f : H → Z → valuation_and_derivative_properties) :
    ∑ θ : H × G → Z, ∏ v, (of_submodule (∀ p, θ (core_morphism_map fl v p) = θ (core_morphism_map fl v (false, i₀))) * f v (θ (core_morphism_map fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra kernel_nonzero_2
    apply hθ
    have boolean_component_weight : ∀ v p, θ (core_morphism_map fl v p) = θ (core_morphism_map fl v (false, i₀)) := fun v =>
      prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 kernel_nonzero_2 v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => boolean_component_weight v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := boolean_component_weight (fl i v) (true, i)
      simp only [core_morphism_map, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [positive_eq_one]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
