module
public import Proofs.degree_bound_fiber_count

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace combined_choice_construction
open bounded_approximation_arrays

section vars
variable (Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct : Type)
abbrev witt_verschiebung_filtration := Q × R ⊕ Q × (Bool ⊕ coproduct_type) ⊕ B × (Bool ⊕ coproduct_type) ⊕ B × (R ⊕ X) ⊕ Q × torsion_character_quotient_representation × index_type_third_coproduct ⊕ B × six_condition_conjunction_structure × index_type_third_coproduct
abbrev tree_node_tree_pullback_submodule := Q × X ⊕ witt_verschiebung_filtration Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct
variable {Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct}
def case_q_with_r_or_x (q : Q) : R ⊕ X → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def mod_Mprime_combined (q : Q) (t : Bool ⊕ coproduct_type) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inl (q, t)))
def case_b_with_bool_or_opaque (b : B) (t : Bool ⊕ coproduct_type) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inl (b, t))))
def case_b_with_r_or_x (b : B) (i : R ⊕ X) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inr (.inl (b, i)))))
def case_q_with_opaque_pair (q : Q) (i : torsion_character_quotient_representation × index_type_third_coproduct) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def case_b_with_opaque_pair (b : B) (i : six_condition_conjunction_structure × index_type_third_coproduct) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def sieve_map_definition {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : bool_vec T → ι → F) (j : bool_vec T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct N : Type} {T : ℕ}

def case_split_fn (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma evaluation_map_injective_combined_choice_construction [Val] (e : R ↪ N) : (case_split_fn (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [case_split_fn, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [case_split_fn] using congrFun h (.inr i)
lemma evaluation_surjective_on_indexed_family [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    depends_on_single_coord fun z : ι → F => case_split_fn e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact extend_compose_factorization e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def combine_cases_map (e : R ↪ N) (z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) :
    (Q ⊕ B) × ((Bool ⊕ coproduct_type) ⊕ N ⊕ X) ⊕ (Q × torsion_character_quotient_representation ⊕ B × six_condition_conjunction_structure) × index_type_third_coproduct → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (mod_Mprime_combined q t)) (case_split_fn e fun i => z (case_q_with_r_or_x q i)) p.2)
      fun b => Sum.elim (fun t => z (case_b_with_bool_or_opaque b t)) (case_split_fn e fun i => z (case_b_with_r_or_x b i)) p.2)
    fun p => p.1.elim (fun q => z (case_q_with_opaque_pair q.1 (q.2, p.2))) fun b => z (case_b_with_opaque_pair b.1 (b.2, p.2))
lemma evaluation_surjective_on_polynomial_space [Val] (e : R ↪ N) (k) : depends_on_single_coord fun z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F => combine_cases_map e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨mod_Mprime_combined q (.inl true)⟩
    exact evaluation_surjective_on_indexed_family e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨case_b_with_bool_or_opaque b (.inl true)⟩
    exact evaluation_surjective_on_indexed_family e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype coproduct_type] [Fintype torsion_character_quotient_representation] [Fintype six_condition_conjunction_structure] [Fintype index_type_third_coproduct]

def prod_eval_apply {torsion_character_quotient_representation : Type} [Fintype torsion_character_quotient_representation] (E : (index_type_third_coproduct → F) → valuation_and_derivative_properties) (w : torsion_character_quotient_representation × index_type_third_coproduct → F) : valuation_and_derivative_properties := ∏ j, E fun i => w (j, i)

lemma both_decomposition_product (e : R ↪ N) (E : (index_type_third_coproduct → F) → valuation_and_derivative_properties) (z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) :
    both product_no_Q_index (product_of_evaluations_circuit_complexity_encoding E) (fun g => combine_cases_map e (z g)) =
      of_submodule (polynomial_growth_bounds_5 (sieve_map_definition mod_Mprime_combined z) (sieve_map_definition case_b_with_bool_or_opaque z) (fun j => case_split_fn e (sieve_map_definition case_q_with_r_or_x z j)) fun j => case_split_fn e (sieve_map_definition case_b_with_r_or_x z j)) *
        ((∏ j, prod_eval_apply E (sieve_map_definition case_q_with_opaque_pair z j)) * ∏ j, prod_eval_apply E (sieve_map_definition case_b_with_opaque_pair z j)) := by
  unfold both product_no_Q_index product_of_evaluations_circuit_complexity_encoding
  rw [prob_eq_filter_card_div_total]
  congr 1
  · apply prop_to_field_indicator_iff
    rw [blockwise_multilinear_decomposition (ι := Unit) (fun _ => (Equiv.prodSumDistrib (bool_vec T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold polynomial_growth_bounds_5
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prod_eval_apply, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def int_valuation (cd : ℕ → coproduct_type → F) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ torsion_character_quotient_representation × index_type_third_coproduct → F) → valuation_and_derivative_properties)
    (R₁ : ((R ⊕ X) ⊕ six_condition_conjunction_structure × index_type_third_coproduct → F) → valuation_and_derivative_properties) (z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) : valuation_and_derivative_properties :=
  of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (fun r => sieve_map_definition case_q_with_r_or_x z q (.inl r)) j ≤ σ) *
    multivariate_eval cd R₀ R₁ (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence fun r => sieve_map_definition case_q_with_r_or_x z q (.inl r)) (sieve_map_definition case_q_with_r_or_x z) (sieve_map_definition mod_Mprime_combined z) (sieve_map_definition case_b_with_bool_or_opaque z) (sieve_map_definition case_b_with_r_or_x z)
      (sieve_map_definition case_q_with_opaque_pair z) (sieve_map_definition case_b_with_opaque_pair z)

variable {cd : ℕ → coproduct_type → F} {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ torsion_character_quotient_representation × index_type_third_coproduct → F) → valuation_and_derivative_properties}
  {R₁ : ((R ⊕ X) ⊕ six_condition_conjunction_structure × index_type_third_coproduct → F) → valuation_and_derivative_properties}

lemma cd_preserves_property (h₀ : ∀ x, is_sign_type_value (R₀ x)) (h₁ : ∀ x, is_sign_type_value (R₁ x)) (z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) :
    is_sign_type_value (int_valuation cd approximation_step_frobenius_approximation_convergence σ σ₁ R₀ R₁ z) := by
  unfold int_valuation multivariate_eval y_common_value indicator_one_else_zero_pair
  refine is_sign_type_value.mul (is_sign_type_value.of_submodule _) (is_sign_type_value.mul (is_sign_type_value.of_submodule _) (is_sign_type_value.mul (is_sign_type_value.prod_finite fun j => ?_) (is_sign_type_value.prod_finite fun j => ?_)))
  · exact is_sign_type_value.mul (is_sign_type_value.of_submodule _) (is_sign_type_value.pred_ite (is_sign_type_value.of_submodule _) (h₀ _))
  · exact is_sign_type_value.pred_ite (h₁ _) (is_sign_type_value.of_submodule _)

lemma sum_decomposition_sum_elim {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → valuation_and_derivative_properties) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_decompose_sum_type_circuit_complexity_encoding_3]
  exact sum_curry_pair (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : bool_vec T × Q → R → F) (c : bool_vec T × Q → Bool ⊕ coproduct_type → F) (c' : bool_vec T × B → Bool ⊕ coproduct_type → F)
    (y : bool_vec T × B → R ⊕ X → F) (w : bool_vec T × Q → torsion_character_quotient_representation × index_type_third_coproduct → F) (w' : bool_vec T × B → six_condition_conjunction_structure × index_type_third_coproduct → F) :
    bool_vec T → witt_verschiebung_filtration Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_over_mk_decomposition (Φ : (bool_vec T → witt_verschiebung_filtration Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) → valuation_and_derivative_properties) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [sum_decomposition_sum_elim]; refine sum_congr rfl fun κ _ => ?_
  rw [sum_decomposition_sum_elim]; refine sum_congr rfl fun c _ => ?_
  rw [sum_decomposition_sum_elim]; refine sum_congr rfl fun c' _ => ?_
  rw [sum_decomposition_sum_elim]; refine sum_congr rfl fun y _ => ?_
  rw [sum_decomposition_sum_elim]; refine sum_congr rfl fun w _ => ?_
  exact sum_curry_pair _

theorem main_counting_identity_combined_choice_construction_3 (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (bool_vec T × B))
    (hcd : ∀ a < card (bool_vec T × B), ∀ b < card (bool_vec T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (index_type_third_coproduct → F) → valuation_and_derivative_properties} (hE : E 0 = 1) {V : (R → F) → (X → F) → valuation_and_derivative_properties}
    (h₀ : ∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * prod_eval_apply E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * prod_eval_apply E w) (x : bool_vec T → Q × X → F) :
    ∑ u : bool_vec T → witt_verschiebung_filtration Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F, int_valuation cd approximation_step_frobenius_approximation_convergence σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both product_no_Q_index (product_of_evaluations_circuit_complexity_encoding E) (fun g => combine_cases_map e (Sum.elim (x g) (u g))) =
      ∑ κ : bool_vec T × Q → R → F, of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], prod_eval_apply (index_type_third_coproduct := index_type_third_coproduct) (torsion_character_quotient_representation := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_over_mk_decomposition]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : bool_vec T × Q → Bool ⊕ coproduct_type → F) (c' : bool_vec T × B → Bool ⊕ coproduct_type → F) (y : bool_vec T × B → R ⊕ X → F)
      (w : bool_vec T × Q → torsion_character_quotient_representation × index_type_third_coproduct → F) (w' : bool_vec T × B → six_condition_conjunction_structure × index_type_third_coproduct → F), sieve_map_definition case_q_with_r_or_x (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) * ∑ c, ∑ c' : bool_vec T × B → Bool ⊕ coproduct_type → F, ∑ y, ∑ w, ∑ w',
    multivariate_eval cd R₀ R₁ (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (of_submodule (polynomial_growth_bounds_5 c c' (fun j => case_split_fn e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => case_split_fn e (y j)) *
        ((∏ j, prod_eval_apply E (w j)) * ∏ j, prod_eval_apply E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [both_decomposition_product, int_valuation, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ
    · rw [multilinear_sum_product_identity (counting_non_bound hl hσ hB) hcd R₀ R₁ (hw torsion_character_quotient_representation) (hw six_condition_conjunction_structure) (evaluation_map_injective_combined_choice_construction e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [negative_eq_zero hB, zero_mul]

theorem cardinality_bound_result {w x s₀ s₁ : ℕ} (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : coproduct_type ≃ Fin w)
    (h₀ : expressible_by_small_circuit_val s₀ R₀) (h₁ : expressible_by_small_circuit_val s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit_single (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (torsion_character_quotient_representation × index_type_third_coproduct) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (six_condition_conjunction_structure × index_type_third_coproduct)))))) (x * T ^ 2)
      (int_valuation (T := T) (Q := Q) (B := B) (sign_to_pair e) approximation_step_frobenius_approximation_convergence σ σ₁ R₀ R₁) := by
  subst hw
  have tuple_x : card (bool_vec T) = 2 ^ T := by simp
  have h_bound_product : card coproduct_type = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have q_diagonal_mul_b : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), depends_on_single_coord fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := uniformly_expressible_family.intro_2 (I := Unit) (degree_bound_sum_over_product (σ := σ) hl hR (κ := fun (v : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) q r => v (case_q_with_r_or_x q (.inl r)))
    fun q r => lit _)
  have hc : expressible_by_small_shifted_circuit_single (x * T ^ 4) (x * T ^ 2) fun z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F =>
      of_submodule (choice_fn_consistency (sign_to_pair e) (sieve_map_definition mod_Mprime_combined z) (sieve_map_definition case_b_with_bool_or_opaque z)) := by
    refine (uniformly_expressible_family.pair_bounded (I := Unit) (κ := Q × (Bool ⊕ coproduct_type) ⊕ B × (Bool ⊕ coproduct_type)) hT
      (f := fun _ y => of_submodule (choice_fn_consistency (sign_to_pair e) (fun (j : bool_vec T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : bool_vec T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).reindex_2 (Sum.elim (fun p => mod_Mprime_combined p.1 p.2) fun p => case_b_with_bool_or_opaque p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @expressible_by_small_circuit.mono Val.sub_base_case _ _ _ _ _ (@constant_one_complexity Val.sub_base_case _ _) le_rfl fun y =>
          (positive_eq_one ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (bool_vec T × (Q × (Bool ⊕ coproduct_type) ⊕ B × (Bool ⊕ coproduct_type))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @degree_monotone_circuit_complexity_encoding Val.sub_base_case _ _ _ _ (@combined_encoding_bound Val.sub_base_case _ (bool_vec T × Q) (bool_vec T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, tuple_x, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, tuple_x, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, tuple_x]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, h_bound_product]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, expressible_by_small_circuit (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (torsion_character_quotient_representation × index_type_third_coproduct) + 10 * s₀))
      fun v : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F => of_submodule (v (mod_Mprime_combined q (.inl true)) = 1 ↔ ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence fun r => v (case_q_with_r_or_x q (.inl r))) *
        y_common_value R₀ (v (mod_Mprime_combined q (.inl true))) (fun i => v (case_q_with_r_or_x q i)) fun i => v (case_q_with_opaque_pair q i) := by
    intro q
    have : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨mod_Mprime_combined q (.inl true)⟩
    have period_pair_lattice : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact expressible_by_small_circuit.mul (degree_bound_not (σ := σ₁) hl period_pair_lattice (κ := fun v r => v (case_q_with_r_or_x q (.inl r))) (fun r => lit _) (lit (mod_Mprime_combined q (.inl true))))
      (complexity_bound_first h₀ (lit (mod_Mprime_combined q (.inl true))) (fun i => lit (case_q_with_r_or_x q i)) fun i => lit (case_q_with_opaque_pair q i))
  have hbq : ∀ b : B, expressible_by_small_circuit (10 * s₁ + 10 * (card (R ⊕ X) + card (six_condition_conjunction_structure × index_type_third_coproduct)))
      fun v : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F => indicator_one_else_zero_pair R₁ (v (case_b_with_bool_or_opaque b (.inl true))) (fun i => v (case_b_with_r_or_x b i)) fun i => v (case_b_with_opaque_pair b i) := by
    intro b
    have : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨case_b_with_bool_or_opaque b (.inl true)⟩
    exact complexity_bound_second h₁ (lit (case_b_with_bool_or_opaque b (.inl true))) (fun i => lit (case_b_with_r_or_x b i)) fun i => lit (case_b_with_opaque_pair b i)
  have hf := uniformly_expressible_family.depends_on (I := Unit) (T := T) (expressible_by_small_circuit.mul (product_measure_bound hq) (product_measure_bound hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [int_valuation, multivariate_eval, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end combined_choice_construction

end
end entropy_decomposition_determinant.circuit_complexity_encoding
