module

public import Proofs.permutation_collision
public import Proofs.coefficient_abs_sum_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev indexed_product_type (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev subexponential_growth (R : Type) := Bool ⊕ Bool × Option R
abbrev option_bool_fin_sum_type (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev nested_bool_fin_sum_type (R : Type) (τ w : ℕ) := (Bool ⊕ option_bool_fin_sum_type R τ) ⊕ Fin w
abbrev option_bool_fin_pair_type (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev algebraic_extension_properties (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × indexed_product_type R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (indexed_product_type R w ⊕ Bool × L → F) → nnreal_weighted_index)

def slice_u (u : Bool × Fin 3 × Fin k → F) (b i) := fin_function_fin_equiv_combinatorics fun j => u (b, i, j)
def tuple_x (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (is_unit_of_is_unit_submodule (slice_u u false 0 < e)) fun p => is_unit_of_is_unit_submodule (cond p.2 (slice_u u false 1 < slice_u u p.1 2) (slice_u u p.1 2 < slice_u u false 1)))
def extend_by_branch (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def build_triple (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × indexed_product_type R w → F)
    (g : Option (Bool × Bool) → F) : subexponential_growth R → nested_bool_fin_sum_type R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (is_unit_of_is_unit_submodule b)) (Sum.elim (is_unit_of_is_unit_submodule <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (is_unit_of_is_unit_submodule <| some p = ·) (extend_by_branch e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def constraint_poly_masking_complexity_framework (g g' : F) (m : indexed_product_type R w → F) (x : Bool × L → F) : nnreal_weighted_index :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else is_unit_of_is_unit_submodule (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def solution_condition_masking_complexity_framework (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : subexponential_growth R × nested_bool_fin_sum_type R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × indexed_product_type R w → F) : Prop :=
  (∀ p, y p = build_triple e₁ e₂ e₃ c u m (tuple_x e u) p.1 p.2) ∧ triple_complementary_flag e (slice_u u true) (slice_u u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def pair_index_to_nat (e : ℕ) (x : option_bool_fin_pair_type τ L ⊕ subexponential_growth R × nested_bool_fin_sum_type R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × indexed_product_type R w → F) : nnreal_weighted_index :=
  is_unit_of_is_unit_submodule (solution_condition_masking_complexity_framework e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, constraint_poly_masking_complexity_framework A (tuple_x e u (s, true)) (tuple_x e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def state_type_bounded_approximation_arrays (e : ℕ) (x : option_bool_fin_pair_type τ L ⊕ subexponential_growth R × nested_bool_fin_sum_type R τ w → F) : nnreal_weighted_index := ∑ u, ∑ v, ∑ m, pair_index_to_nat e₁ e₂ e₃ A e x u v m

lemma constraint_poly_degree_bound {ι : Type} [Nonempty ι] (hA : ∀ b, expressible_by_small_circuit s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → indexed_product_type R w → F}
    {x : (ι → F) → Bool × L → F} (hg : depends_on_single_coord g) (hg' : depends_on_single_coord g') (hm : ∀ j, depends_on_single_coord (m · j)) (hx : ∀ j, depends_on_single_coord (x · j)) :
    expressible_by_small_circuit (10 * s + 10 * (10 * s + 10 * (card (indexed_product_type R w) + card L))) fun z => constraint_poly_masking_complexity_framework A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, expressible_by_small_circuit s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact complexity_if_then_else_circuit_complexity_encoding hg (host _) (complexity_if_then_else_circuit_complexity_encoding hg' (host _) (measurable_and (agreement_indicator_degree_bound hm fun _ => .const 0)
    (agreement_indicator_degree_bound (fun i => hx (false, i)) fun i => hx (true, i))))

lemma eval_comparison_degree_bound {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    transcendental_extension_class_valuation_derivation_degree (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => tuple_x e fun p => x (r p) := by
  let _ := Val.valuation_trivial
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, depends_on_single_coord (a · i)) → (∀ i, depends_on_single_coord (b · i)) →
      expressible_by_small_circuit (5 * k + 1) fun x => is_unit_of_is_unit_submodule (x o = is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x))) := fun o a b =>
    measurable_congr_circuit_complexity_encoding (h_sum_indicator_eq.lexicographic_order_comparison k a b (.const 0) (.block_to_move o)) fun x => by simp [eq_one_iff_prop]
  have lie_subalgebra_from_embedding : ∀ b i j, depends_on_single_coord fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .block_to_move _
  refine measurable_congr_circuit_complexity_encoding (measurable_forall ?_) fun x => prop_to_field_indicator_iff funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [measurable_congr_circuit_complexity_encoding (lt (b := fun _ => inv_fun_decode k e) _ (lie_subalgebra_from_embedding false 0) fun _ => .const _) fun x => by rw [encode_decode_roundtrip_combinatorics he]; rfl,
    lt _ (lie_subalgebra_from_embedding s 2) (lie_subalgebra_from_embedding false 1), lt _ (lie_subalgebra_from_embedding false 1) (lie_subalgebra_from_embedding s 2)]

lemma system_poly_degree_bound {ι : Type} (rc : Option (Bool × Fin τ) → ι) (uniform_exponent_for_power_equality_in_number_fields : Bool × Fin 3 × Fin k → ι) (multiplication_is_invariant : Bool × indexed_product_type R w → ι)
    (subfield_contains_elliptic_data : Option (Bool × Bool) → ι) (o : ι) (p : subexponential_growth R × nested_bool_fin_sum_type R τ w) : expressible_by_small_circuit 128 fun x : ι → F => is_unit_of_is_unit_submodule (x o =
      build_triple e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) (fun i => x (multiplication_is_invariant i)) (fun i => x (subfield_contains_elliptic_data i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : depends_on_single_coord fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, depends_on_single_coord f → expressible_by_small_circuit 128 fun x => is_unit_of_is_unit_submodule (x o = f x) := fun h =>
    encode_quadruple_predicate (.block_to_move o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.block_to_move _)
  · exact v (.const _)
  · exact v (.block_to_move _)
  · exact v (extend_preserves_finite_rank e₂ (fun p => uniform_exponent_for_power_equality_in_number_fields (b, p)) i)
  · exact v (.block_to_move _)
  · exact encode_quadruple_predicate (.block_to_move _) (.block_to_move _) (.block_to_move _) (by cases t; exacts [.const _, .block_to_move _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact encode_quadruple_predicate (.block_to_move _) (.block_to_move _) (extend_preserves_finite_rank e₁ (fun q => uniform_exponent_for_power_equality_in_number_fields (false, cond q.1 1 0, q.2)) i)
      (extend_preserves_finite_rank e₁ (fun q => uniform_exponent_for_power_equality_in_number_fields (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [extend_preserves_finite_rank e₃ (fun j => multiplication_is_invariant (s, .inl j)) i, .block_to_move _])

lemma existence_of_witness_poly {ι : Type} {e : ℕ} (he : e < 2 ^ k) (uniform_exponent_for_power_equality_in_number_fields : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → nnreal_weighted_index, expressible_by_small_circuit (200 * k + 100) Φ ∧ ∀ x, x g = is_unit_of_is_unit_submodule (slice_u (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) false 0 < e) →
      Φ x = is_unit_of_is_unit_submodule (triple_complementary_flag e (slice_u (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) true) (slice_u (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : depends_on_single_coord fun _ : ι → F => (0 : F) := .const _
  have lie_subalgebra_from_embedding : ∀ b i j, depends_on_single_coord fun x : ι → F => x (uniform_exponent_for_power_equality_in_number_fields (b, i, j)) := fun _ _ _ => .block_to_move _
  refine ⟨_, degree_monotone_circuit_complexity_encoding ((agreement_indicator_degree_bound (lie_subalgebra_from_embedding false 0) (lie_subalgebra_from_embedding true 0)).mul (complexity_if_then_else_circuit_complexity_encoding (.block_to_move g)
    (measurable_and (linear_combination_witness k (lie_subalgebra_from_embedding true 1) (fun _ => c0) (lie_subalgebra_from_embedding false 1) (.const 1))
      (linear_combination_witness k (lie_subalgebra_from_embedding false 2) (fun _ => c0) (lie_subalgebra_from_embedding true 2) (.const 1)))
    (measurable_and (agreement_indicator_degree_bound (lie_subalgebra_from_embedding false 0) fun i => .const (inv_fun_decode k e i))
      (measurable_and (agreement_indicator_degree_bound (lie_subalgebra_from_embedding false 1) fun _ => c0) (agreement_indicator_degree_bound (lie_subalgebra_from_embedding true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : fin_function_fin_equiv_combinatorics (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.encode_eq_sum]
  rw [ite_eq_conditional_conjunction, prop_to_field_indicator_mul, hx]
  refine prop_to_field_indicator_iff ?_
  simp only [← encode_injective_combinatorics.eq_iff, z, encode_decode_roundtrip_combinatorics he, triple_complementary_flag, slice_u, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, ZMod.val_one]
  omega

lemma bounded_degree_triple_composition (hA : ∀ b, expressible_by_small_circuit s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    expressible_by_small_circuit (1000 * (s + card (subexponential_growth R × nested_bool_fin_sum_type R τ w) + card (algebraic_extension_properties R k w L) + 1)) (state_type_bounded_approximation_arrays e₁ e₂ e₃ A e) := by
  let ι := (option_bool_fin_pair_type τ L ⊕ subexponential_growth R × nested_bool_fin_sum_type R τ w) ⊕ algebraic_extension_properties R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let uniform_exponent_for_power_equality_in_number_fields : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := existence_of_witness_poly he uniform_exponent_for_power_equality_in_number_fields (.inr none)
  have slots := measurable_forall fun p => system_poly_degree_bound e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) uniform_exponent_for_power_equality_in_number_fields
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := measurable_forall fun p : Fin 3 × Fin k => measurable_ternary_op (ι := κ) (.block_to_move (.inl (.inl (.inl (.inl none)))))
    (.block_to_move (uniform_exponent_for_power_equality_in_number_fields (true, p))) (.block_to_move (uniform_exponent_for_power_equality_in_number_fields (false, p))) fun a b c => a ≠ 1 → b = c
  have seq_elem := measurable_finprod fun s : Bool => constraint_poly_degree_bound A (ι := κ) hA (.block_to_move (.inr (some (s, true))))
    (.block_to_move (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .block_to_move _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .block_to_move _
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (measurable_sum_elim ((eval_comparison_degree_bound he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul seq_elem))) fun x => ?_) (by simp; omega)
  simp only [sum_split_sum_type_circuit_complexity_encoding_2, state_type_bounded_approximation_arrays, pair_index_to_nat]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, uniform_exponent_for_power_equality_in_number_fields, prop_to_field_indicator_mul, solution_condition_masking_complexity_framework, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma constraint_poly_bound_preservation (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ poly_resultant D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    support_in_range i (i + 1) (constraint_poly_masking_complexity_framework A g g' m x) ∧ poly_resultant D (constraint_poly_masking_complexity_framework A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold constraint_poly_masking_complexity_framework
  split_ifs
  exacts [hA .., hA .., ⟨(is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain, (weight_valuation_le_one _).trans (one_le_pow₀ one_le_two)⟩]

lemma sum_degree_bound_masking_complexity_framework {B : Type} [Fintype B] {f : (B → F) → nnreal_weighted_index} {n : ℕ} (h : ∀ b, poly_resultant D (f b) ≤ 2 ^ n) :
    poly_resultant D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (weight_finset_sum_le_public _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma norm_product_bound_masking_complexity_framework {B : Type} [Fintype B] {f : B → nnreal_weighted_index} {n : ℕ} (h : ∀ b, poly_resultant D (f b) ≤ 2 ^ n) :
    poly_resultant D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (weight_finset_prod_le_circuit_complexity_encoding _ _).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma norm_indicator_mul_le {p : Prop} {a : nnreal_weighted_index} : poly_resultant D (is_unit_of_is_unit_submodule p * a) ≤ poly_resultant D a :=
  weight_mul_le_circuit_complexity_encoding.trans (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_2 _ _) (weight_valuation_le_one _))

lemma recursive_step_bound (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ poly_resultant D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    support_in_range i (i + 1) (state_type_bounded_approximation_arrays e₁ e₂ e₃ A e x) ∧ poly_resultant D (state_type_bounded_approximation_arrays e₁ e₂ e₃ A e x) ≤ 2 ^ (card (algebraic_extension_properties R k w L) + 4 * s) := by
  refine ⟨.eval_finset_sum_valuation_height_bounds_5 fun _ _ => .eval_finset_sum_valuation_height_bounds_5 fun _ _ => .eval_finset_sum_valuation_height_bounds_5 fun _ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul
    (.finset_prod_x fun _ _ => (constraint_poly_bound_preservation A hA ..).1), ?_⟩
  refine (sum_degree_bound_masking_complexity_framework fun _ => sum_degree_bound_masking_complexity_framework fun _ => sum_degree_bound_masking_complexity_framework fun _ =>
    norm_indicator_mul_le.trans (norm_product_bound_masking_complexity_framework fun _ => (constraint_poly_bound_preservation A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
