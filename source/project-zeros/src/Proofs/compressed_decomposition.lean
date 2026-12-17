module
public import Proofs.box_parameter_encoding
public import Proofs.compression_reindex_product

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

lemma eliminate_auxiliary_type {T s : ℕ} {ι B : Type} [Fintype B] {p : (bool_vec T → ι ⊕ B → F) → Prop} {q : (bool_vec T → ι → F) → Prop}
    (h : expressible_by_small_shifted_circuit s fun x => of_submodule (p x)) (f : (bool_vec T → ι → F) → bool_vec T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : expressible_by_small_shifted_circuit (card B + s) fun x => of_submodule (q x) :=
  approx_monotone_increasing (approx_sum_type_extend h) le_rfl fun x => (h_sum_indicator_eq.indicator_delta_left (f x) (e x)).symm

lemma reindex_with_finite_type {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (bool_vec T → ι → F) → valuation_and_derivative_properties} {g : (bool_vec T → κ → F) → valuation_and_derivative_properties}
    {P : (bool_vec T → ι → F) → Prop} (U : (bool_vec T → ι → F) → bool_vec T → A → F) (hA : card A ≤ a)
    (hL : expressible_by_small_shifted_circuit_single s 0 fun x : bool_vec T → ι ⊕ A → F =>
      of_submodule (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, depends_on_single_coord (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    decomposition_property_circuit_complexity_encoding_4 s 0 a (fun x => of_submodule (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun x => is_sign_type_value.of_submodule _, hr, fun x => ?_⟩
  show of_submodule (P x) * f x = ∑ u, of_submodule (P x ∧ u = U x) * g fun h => r (Sum.elim (x h) (u h))
  by_cases hP : P x
  · simp only [hP, true_and, indicator_delta_right]
    simp [of_submodule, e x hP]
  · simp [hP, of_submodule]

lemma polynomial_inequality_bound_combinatorial_factorization {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  set L := j + 1 with hL
  set u := P * a * (t + k + 1) with hu
  have L1 : 1 ≤ L := by omega
  have u1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n * (2 + t) ≤ 2 * c * L * u := by
    calc n * (2 + t) ≤ c * L * P * a * (2 * (t + k + 1)) := Nat.mul_le_mul hn (by omega)
      _ = 2 * c * L * u := by rw [hu]; ring
  have hT' : T ≤ L * u := by
    calc T ≤ a * (t + 1) := hT
      _ ≤ 1 * (P * a * (t + k + 1)) := by
        rw [one_mul, mul_assoc]; exact Nat.le_mul_of_pos_left _ P0 |>.trans' (Nat.mul_le_mul_left _ (by omega))
      _ ≤ L * u := Nat.mul_le_mul_right _ L1
  have hs : n * (2 + t) + T + 1 ≤ (2 * c + 2) * L * u := by nlinarith
  have gram_matrix_determinant : L ≤ L ^ 5 := Nat.le_self_pow (by norm_num) _
  have L2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right L1 (by norm_num)
  have e1 : q * (1 + n * (2 + t)) ≤ W * ((1 + 2 * c) * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.mul_le_mul gram_matrix_determinant (le_refl u))]
  have e2 : q * (c * L ^ 2 * P * a * (t + k + 1)) ≤ W * (c * L ^ 5 * u) := by
    apply Nat.mul_le_mul hq
    rw [hu]; have := Nat.mul_le_mul_left c L2
    calc c * L ^ 2 * P * a * (t + k + 1) = c * L ^ 2 * (P * a * (t + k + 1)) := by ring
      _ ≤ c * L ^ 5 * (P * a * (t + k + 1)) := Nat.mul_le_mul_right _ this
  have eval_rename_sum_inr_eq_aeval_map : d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ W * (d * (2 * c + 2) * L ^ 5 * u) := by
    calc d * L ^ 4 * W * (n * (2 + t) + T + 1) ≤ d * L ^ 4 * W * ((2 * c + 2) * L * u) := Nat.mul_le_mul_left _ hs
      _ = W * (d * (2 * c + 2) * L ^ 5 * u) := by ring
  calc _ ≤ W * ((1 + 2 * c) * L ^ 5 * u) + (W * (c * L ^ 5 * u) + W * (d * (2 * c + 2) * L ^ 5 * u)) :=
        Nat.add_le_add e1 (Nat.add_le_add e2 eval_rename_sum_inr_eq_aeval_map)
    _ = ((1 + 3 * c) + d * (2 * c + 2)) * (L ^ 5 * W * u) := by ring
    _ ≤ (d + 1) * (3 * c + 2) * (L ^ 5 * W * u) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by rw [hu]; ring

lemma finite_product_over_index : ∃ c, ∀ (T W a j k κ : ℕ) (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card coproduct_type + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J → F) → Prop)
      (Z : (bool_vec T → Q × J × encoding_type coproduct_type Kv → F) → bool_vec T → Q₁ × J₁ × encoding_type coproduct_type Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
      (∀ x, good_function_structure_probabilistic_independence_bounds (fun p => x p.1 (p.2.1, p.2.2, base_tag_true)) → product_with_bool_split (Z x) =
        ∏ g, ∏ q, if quotient_valid_sections a κ (wt fun i => x g (q, i, base_tag_true)) then well_typed_assignment fun p => x g (q, p) else 1) ∧
      expressible_by_small_shifted_circuit (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card coproduct_type + card Kv + k + 1))
        fun x : bool_vec T → Q × J × encoding_type coproduct_type Kv ⊕ Q₁ × J₁ × encoding_type coproduct_type Kv → F =>
          of_submodule (good_function_structure_probabilistic_independence_bounds (fun p => x p.1 (.inl (p.2.1, p.2.2, base_tag_true))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, hc⟩ := exists_bounded_compression_scheme
  obtain ⟨d, hd⟩ := global_assignment_equiv_product
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hak a0 hκ implies_sum_bounds inv_decomp_hypotheses hT => ?_⟩
  obtain ⟨J₁, _, Y, one_le_y_x, y2, h_zero_set_cover⟩ := hc a j k κ J coproduct_type Kv left_kernel_of_one_minus_eps hak a0 hκ
  obtain ⟨Q₁, _, quadruple_with_auxiliary_type, ν, d1, d2, d3, linear_combination_bounded_by_exponential⟩ := hd T W j κ Q (J₁ × encoding_type coproduct_type Kv) hQ hκ implies_sum_bounds inv_decomp_hypotheses
  have cd : c ≤ (d + 1) * (3 * c + 2) := by nlinarith
  have shifted_val_difference : d ≤ (d + 1) * (3 * c + 2) := by nlinarith
  let fl : (bool_vec T → Q × J × encoding_type coproduct_type Kv → F) → bool_vec T × Q → F :=
    fun x p => of_submodule (quotient_valid_sections a κ (wt fun i => x p.1 (p.2, i, base_tag_true)))
  let Z : (bool_vec T → Q × J × encoding_type coproduct_type Kv → F) → bool_vec T → Q₁ × J₁ × encoding_type coproduct_type Kv → F :=
    fun x g p => quotient_shifted_product (fl x) (ν (fl x)) (fun r => Y (fun i => x r.1 (r.2, i)) p.2) (g, p.1)
  refine ⟨Q₁, J₁, inferInstance, inferInstance,
    fun S => quadruple_with_auxiliary_type fun p => of_submodule (quotient_valid_sections a κ (wt fun i => S (p.1, p.2, i))), Z, ?_, ?_, ?_, ?_, ?_⟩
  · exact d1.trans (Nat.mul_le_mul_right W (Nat.mul_le_mul_right _ shifted_val_difference))
  · exact one_le_y_x.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cd)))
  · intro S hS
    apply d2
    have hb : Fintype.card (bool_vec T) = 2 ^ T := by simp
    have hN : Fintype.card (bool_vec T) * Fintype.card Q ≤ W * 2 ^ T := by
      rw [hb, Nat.mul_comm W]; exact Nat.mul_le_mul_left _ hQ
    have := weighted_sum_bound_combinatorial_factorization (κ := κ) a0 hN S (by rw [← Nat.mul_assoc]; exact hS)
    rwa [← Nat.mul_assoc] at this
  · intro x hG
    have hinj := d3 (fl x) hG
    have h0 : well_typed_assignment (0 : J₁ × encoding_type coproduct_type Kv → F) = 1 := product_ne_one_everywhere fun i => by simp
    have key := prod_eq_prod_if_inj_on (P := bool_vec T × Q₁) hinj (fun r => Y fun i => x r.1 (r.2, i)) well_typed_assignment h0
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
    refine key.trans (Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_)
    by_cases hc' : quotient_valid_sections a κ (wt fun i => x g (q, i, base_tag_true))
    · simp [fl, of_submodule, hc', y2 (fun p => x g (q, p)) hc']
    · simp [fl, of_submodule, hc']
  ·
    let fin_n_vector : Q ⊕ (Q ⊕ Q₁) × (J₁ × encoding_type coproduct_type Kv) →
        (Q × J × encoding_type coproduct_type Kv ⊕ Q₁ × J₁ × encoding_type coproduct_type Kv) ⊕ Q × (Unit ⊕ J₁ × encoding_type coproduct_type Kv) :=
      Sum.elim (fun q => .inr (q, .inl ()))
        (fun p => Sum.elim (fun q => .inr (q, .inr p.2)) (fun q' => .inl (.inr (q', p.2))) p.1)
    have hA : expressible_by_small_shifted_circuit (Fintype.card Q * (c * (j + 1) ^ 2 * 2 ^ j * a * (Fintype.card coproduct_type + Fintype.card Kv + k + 1)))
        fun y : bool_vec T → (Q × J × encoding_type coproduct_type Kv ⊕ Q₁ × J₁ × encoding_type coproduct_type Kv) ⊕ Q × (Unit ⊕ J₁ × encoding_type coproduct_type Kv) → F =>
          ∏ g, of_submodule (∀ q, (fun o => y g (.inr (q, o))) =
            Sum.elim (fun _ => of_submodule (quotient_valid_sections a κ (wt fun i => y g (.inl (.inl (q, i, base_tag_true))))))
              (Y fun i => y g (.inl (.inl (q, i))))) :=
      complexity_class_axioms_instance.loc (universal_quantifier_measure_bound (J := Q) fun q => reindex_preserves_measure h_zero_set_cover (Sum.elim
        (fun i => (Sum.inl (Sum.inl (q, i)) : (Q × J × encoding_type coproduct_type Kv ⊕ Q₁ × J₁ × encoding_type coproduct_type Kv) ⊕ Q × (Unit ⊕ J₁ × encoding_type coproduct_type Kv)))
        (fun b => Sum.inr (q, b))))
    have hD : expressible_by_small_shifted_circuit (d * (j + 1) ^ 4 * W * (Fintype.card (J₁ × encoding_type coproduct_type Kv) + T + 1))
        fun y : bool_vec T → (Q × J × encoding_type coproduct_type Kv ⊕ Q₁ × J₁ × encoding_type coproduct_type Kv) ⊕ Q × (Unit ⊕ J₁ × encoding_type coproduct_type Kv) → F =>
          of_submodule (quadruple_with_auxiliary_type (fun p => y p.1 (fin_n_vector (.inl p.2))) ∧ ∀ g q m, y g (fin_n_vector (.inr (.inr q, m))) =
            quotient_shifted_product (fun p => y p.1 (fin_n_vector (.inl p.2))) (ν fun p => y p.1 (fin_n_vector (.inl p.2)))
              (fun p => y p.1 (fin_n_vector (.inr (.inl p.2, m)))) (g, q)) :=
      complexity_class_axioms_instance.comp linear_combination_bounded_by_exponential (f := fun w o => w (fin_n_vector o)) fun o => ⟨fin_n_vector o, id, fun _ => rfl⟩
    have h := approx_monotone_increasing (complexity_class_axioms_instance.mul hA hD) le_rfl fun y => by rw [← truth_value_universal_product, ← truth_value_conjunction_multiplicative]
    refine complexity_class_axioms_instance.mono (eliminate_auxiliary_type h (fun x g countable_alg_closed => Sum.elim
      (fun _ => of_submodule (quotient_valid_sections a κ (wt fun i => x g (.inl (countable_alg_closed.1, i, base_tag_true))))) (Y fun i => x g (.inl (countable_alg_closed.1, i))) countable_alg_closed.2)
      fun x b => ⟨fun ⟨hA', hD'⟩ => ?_, fun ⟨hb, hG, one_point_weighted_sum_probabilistic_independence_bounds⟩ => ?_⟩) ?_
    · have hb : b = fun g countable_alg_closed => Sum.elim
          (fun _ => of_submodule (quotient_valid_sections a κ (wt fun i => x g (.inl (countable_alg_closed.1, i, base_tag_true))))) (Y fun i => x g (.inl (countable_alg_closed.1, i))) countable_alg_closed.2 := by
        funext g countable_alg_closed
        exact congrFun (hA' g countable_alg_closed.1) countable_alg_closed.2
      subst hb
      exact ⟨rfl, hD'.1, funext fun g => funext fun p => hD'.2 g p.1 p.2⟩
    · subst hb
      exact ⟨fun g q => funext fun o => by cases o <;> rfl, hG,
        fun g q m => congrFun (congrFun one_point_weighted_sum_probabilistic_independence_bounds g) (q, m)⟩
    · have hn : Fintype.card J₁ ≤ c * (j + 1) * 2 ^ j * a :=
        one_le_y_x.trans (Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hκ)))
      have := polynomial_inequality_bound_combinatorial_factorization (c := c) (d := d) (k := k) hQ hn hT a0 (by positivity)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      linarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
