module
public import Proofs.embedding_complexity_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G closed_ball_in_X seminorm_structure L Y P : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype seminorm_structure] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def core_morphism_map (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure tensor_decomposition_data (H G seminorm_structure L Y : Type) where
  subsequence_convergence : ((filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) ⊕ H × L → F) → p_adic_condition
  type_one_condition : H → ((filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) ⊕ L ⊕ (Bool × G) × Y → F) → p_adic_condition
  good : ∀ c y, c fail ≠ 1 → subsequence_convergence (Sum.elim c y) = 1

variable (T : tensor_decomposition_data H G seminorm_structure L Y) (fl : G → Equiv.Perm H)

def tensor_decomposition_data.fromBlocks_2 (c : filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F) (x : H × L → F) (u : (H × G) × Y → F) : p_adic_condition :=
  T.subsequence_convergence (Sum.elim c x) * ∏ v, T.type_one_condition v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (core_morphism_map fl v p.1, p.2)))
def tensor_decomposition_data.multivariate_eval (κ : ℕ) (s : optional_bool) (X : closed_ball_in_X → H × L → F) : p_adic_condition :=
  ∑ c : closed_ball_in_X → filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F, lift_equiv (count_in_range κ s c) * ∏ b, ∑ u, T.fromBlocks_2 fl (c b) (X b) u

def tensor_decomposition_data.distribution_concentration_property (c : closed_ball_in_X → filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F) (sl : Fin (2 * κ) → H × L → F) : p_adic_condition :=
  ∑ y : closed_ball_in_X × H × L → F, lift_equiv ((∀ q : closed_ball_in_X × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = nth_element (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.subsequence_convergence (Sum.elim (c b) fun p => y (b, p))

lemma tensor_decomposition_data.tensor_product_decomposition_complexity_degree_bounds {c : closed_ball_in_X → filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F} (h : count_in_range κ none c) (X : closed_ball_in_X → H × L → F) :
    T.distribution_concentration_property (κ := κ) c (fun i => nth_element (fun b => c b fail = 1) X i) = ∏ b, T.subsequence_convergence (Sum.elim (c b) (X b)) := by
  classical
  let _ : Val := Val.multiplicative_map_preserves_nilpotent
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
  simp only [tensor_decomposition_data.distribution_concentration_property, key, indicator_delta_right]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev complex_structure_circuit_complexity_encoding (κ : ℕ) (H closed_ball_in_X seminorm_structure L P : Type) := closed_ball_in_X × (filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X seminorm_structure L P)
def tensor_decomposition_data.factorization_exponent_stability_result (Θ : P → F) : p_adic_condition :=
  lift_equiv (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (lift_equiv (count_in_range κ none fun b k => Θ (e (.inl (b, k)))) *
    T.distribution_concentration_property (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def tensor_decomposition_data.negated_fin_embedding (v : H) (Θ : P → F) (x : closed_ball_in_X → L → F) (w : closed_ball_in_X → (Bool × G) × Y → F) : p_adic_condition :=
  lift_equiv (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = nth_element (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.type_one_condition v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma tensor_decomposition_data.ring (X : closed_ball_in_X → H × L → F) :
    ∑ u : closed_ball_in_X → (H × G) × Y → F, ∑ Θ : P → F, T.factorization_exponent_stability_result e Θ *
      ∏ v, T.negated_fin_embedding e v Θ (fun b l => X b (v, l)) (fun b p => u b (core_morphism_map fl v p.1, p.2)) = T.multivariate_eval fl κ none X := by
  classical
  let _ : Val := Val.multiplicative_map_preserves_nilpotent
  let Ψ : (closed_ball_in_X → filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F) → (Fin (2 * κ) → H × L → F) → p_adic_condition := fun c sl =>
    lift_equiv (sl = fun i : Fin (2 * κ) => nth_element (fun b => c b fail = 1) X i) * (lift_equiv (count_in_range κ none c) * (T.distribution_concentration_property c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.type_one_condition v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (core_morphism_map fl v p.1, p.2)))))
  have hS : ∀ (S : closed_ball_in_X → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = nth_element S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => nth_element S X i := by
    intro S sl
    simp only [funext_iff, sectional_currying, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : closed_ball_in_X → filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F, (∑ u : closed_ball_in_X → (H × G) × Y → F, ∏ v, ∏ b,
      T.type_one_condition v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (core_morphism_map fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.type_one_condition v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (core_morphism_map fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sum_prod_distrib_finite (X := fun _ : closed_ball_in_X => (H × G) × Y → F) fun b w => ∏ v,
        T.type_one_condition v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (core_morphism_map fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : closed_ball_in_X → (H × G) × Y → F, T.factorization_exponent_stability_result e Θ *
      ∏ v, T.negated_fin_embedding e v Θ (fun b l => X b (v, l)) (fun b p => u b (core_morphism_map fl v p.1, p.2)) =
      lift_equiv (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [tensor_decomposition_data.negated_fin_embedding, Finset.prod_mul_distrib, indicator_prod_eq_forall]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      prop_to_field_indicator_iff (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, tensor_decomposition_data.factorization_exponent_stability_result]
    ring
  have hD : ∀ c : closed_ball_in_X → filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure → F, ∑ sl, Ψ c sl = lift_equiv (count_in_range κ none c) * ∏ b, ∑ u, T.fromBlocks_2 fl (c b) (X b) u := by
    intro c
    simp only [Ψ, indicator_delta_right]
    by_cases h : count_in_range κ none c
    · rw [T.tensor_product_decomposition_complexity_degree_bounds h X]
      congr 1
      simp only [tensor_decomposition_data.fromBlocks_2, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [negative_eq_zero h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, lift_equiv (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : closed_ball_in_X × (filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        sum_extend_by_default (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : closed_ball_in_X × (filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := sum_split_sum_type_circuit_complexity_encoding_2 _
    _ = ∑ c' : closed_ball_in_X × (filtration_structure_filtration_weight_decomposition ⊕ seminorm_structure) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sum_curry_pair_type fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sum_curry_pair_type fun c => ∑ sl, Ψ c sl
    _ = T.multivariate_eval fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def analytic_connection_data (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma group_action_sum_factorization {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : analytic_connection_data fl) (i₀ : G) (f : H → Z → p_adic_condition) :
    ∑ θ : H × G → Z, ∏ v, (lift_equiv (∀ p, θ (core_morphism_map fl v p) = θ (core_morphism_map fl v (false, i₀))) * f v (θ (core_morphism_map fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra kernel_nonzero
    apply hθ
    have boolean_component_weight : ∀ v p, θ (core_morphism_map fl v p) = θ (core_morphism_map fl v (false, i₀)) := fun v =>
      prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 kernel_nonzero v (Finset.mem_univ _)))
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
