module

public import Proofs.permutation_multilinear_decomp
public import Proofs.finsupp_weight_norm

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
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

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (indexed_product_type R w ⊕ Bool × L → F) → valuation_and_derivative_properties)

def slice_u (u : Bool × Fin 3 × Fin k → F) (b i) := fin_function_fin_equiv_combinatorics fun j => u (b, i, j)
def tuple_x (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (of_submodule (slice_u u false 0 < e)) fun p => of_submodule (cond p.2 (slice_u u false 1 < slice_u u p.1 2) (slice_u u p.1 2 <
    slice_u u false 1)))
def extend_by_branch (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def build_triple (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × indexed_product_type R w → F)
    (g : Option (Bool × Bool) → F) : subexponential_growth R → nested_bool_fin_sum_type R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (of_submodule b)) (Sum.elim (of_submodule <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (of_submodule <| some p = ·) (extend_by_branch e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def constraint_poly_masking_complexity_framework (g g' : F) (m : indexed_product_type R w → F) (x : Bool × L → F) : valuation_and_derivative_properties :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else of_submodule (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def field_function_consistency_property (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : subexponential_growth R × nested_bool_fin_sum_type R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × indexed_product_type R w → F) : Prop :=
  (∀ p, y p = build_triple e₁ e₂ e₃ c u m (tuple_x e u) p.1 p.2) ∧ triple_complementary_flag e (slice_u u true) (slice_u u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def slope_at_prime (e : ℕ) (x : option_bool_fin_pair_type τ L ⊕ subexponential_growth R × nested_bool_fin_sum_type R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × indexed_product_type R w → F) : valuation_and_derivative_properties :=
  of_submodule (field_function_consistency_property e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, constraint_poly_masking_complexity_framework A (tuple_x e u (s, true)) (tuple_x e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def state_type_bounded_approximation_arrays (e : ℕ) (x : option_bool_fin_pair_type τ L ⊕ subexponential_growth R × nested_bool_fin_sum_type R τ w → F) : valuation_and_derivative_properties := ∑ u, ∑ v, ∑ m, slope_at_prime e₁ e₂ e₃ A e x u v m

lemma bounded_combination_of_functions {ι : Type} [Nonempty ι] (hA : ∀ b, expressible_by_small_circuit s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → indexed_product_type
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : depends_on_single_coord g) (hg' : depends_on_single_coord g') (hm : ∀ j, depends_on_single_coord (m · j)) (hx : ∀ j, depends_on_single_coord
      (x · j)) :
    expressible_by_small_circuit (10 * s + 10 * (10 * s + 10 * (card (indexed_product_type R w) + card L))) fun z => constraint_poly_masking_complexity_framework A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, depends_on_single_coord fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact measurable_congr_circuit_complexity_encoding (ite_complexity_bound_circuit_complexity_encoding hg ((hA true).comp hy) (ite_complexity_bound_circuit_complexity_encoding hg' ((hA false).comp hy)
    (conjunction_measure_additive (equality_indicator_bound (K := indexed_product_type R w) hm fun _ => depends_on_single_coord.const 0)
      (equality_indicator_bound (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma bounded_complexity_via_indexing {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    expressible_with_equality_constraint (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => tuple_x e fun p => x (r p) := by
  letI := Val.sub_base_case
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, depends_on_single_coord (a · i)) →
      (∀ i, depends_on_single_coord (b · i)) → expressible_by_small_circuit (5 * k + 1) fun x => of_submodule (x (.inr o) = of_submodule (fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x))) :=
    fun o ha hb => measurable_congr_circuit_complexity_encoding (h_sum_indicator_eq.vector_comparison_complexity k ha hb (depends_on_single_coord.const 0) (depends_on_single_coord.block_to_move (.inr o))) fun x =>
      prop_to_field_indicator_iff <| eq_ite_iff_eq_one_iff.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun o => ?_) fun x => prop_to_field_indicator_iff funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [tuple_x, slice_u, cond, Option.elim]
  · simpa only [binary_inverse_left he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => inv_fun_decode k e) none (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.const _
  all_goals exact hc _ (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _

lemma complexity_bound_with_multiple_indexings {ι : Type} (rc : Option (Bool × Fin τ) → ι) (uniform_exponent_for_power_equality_in_number_fields : Bool × Fin 3 × Fin k → ι) (multiplication_is_invariant :
    Bool × indexed_product_type R w → ι)
    (m_theorem : Option (Bool × Bool) → ι) (o : ι) (p : subexponential_growth R × nested_bool_fin_sum_type R τ w) : expressible_by_small_circuit 128 fun x : ι → F => of_submodule (x
      o =
      build_triple e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) (fun i => x (multiplication_is_invariant i)) (fun i => x (m_theorem i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, depends_on_single_coord f → expressible_by_small_circuit 128 fun x : ι → F => of_submodule (x o = f x) := fun hf =>
    four_argument_predicate_bound (depends_on_single_coord.block_to_move o) hf (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [build_triple, extend_by_branch, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact depends_on_single_coord.block_to_move _ | exact depends_on_single_coord.const _ | exact extend_compose_factorization _ _ _)
    | exact four_argument_predicate_bound (depends_on_single_coord.block_to_move o) (depends_on_single_coord.block_to_move _) (depends_on_single_coord.block_to_move _) (by first | exact depends_on_single_coord.block_to_move _ | exact depends_on_single_coord.const _)
        fun a b c e => a = (b + c) * e
    | exact four_argument_predicate_bound (depends_on_single_coord.block_to_move o) (depends_on_single_coord.block_to_move _) (extend_compose_factorization _ _ _) (extend_compose_factorization _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma comparison_encoding_with_400w {ι : Type} {e : ℕ} (he : e < 2 ^ k) (uniform_exponent_for_power_equality_in_number_fields : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → valuation_and_derivative_properties, expressible_by_small_circuit (200 * k + 100) Φ ∧ ∀ x, x g = of_submodule (slice_u (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) false 0 < e) →
      Φ x = of_submodule (triple_complementary_flag e (slice_u (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) true) (slice_u (fun i => x (uniform_exponent_for_power_equality_in_number_fields i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : fin_function_fin_equiv_combinatorics (inv_fun_decode k 0) = 0 := binary_inverse_left (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, depends_on_single_coord fun x : ι → F => x (uniform_exponent_for_power_equality_in_number_fields (b, i, j)) := fun _ _ _ => depends_on_single_coord.block_to_move _
  have c : ∀ n, ∀ j : Fin k, depends_on_single_coord fun _ : ι → F => inv_fun_decode k n j := fun _ _ => depends_on_single_coord.const _
  refine ⟨_, degree_monotone_circuit_complexity_encoding ((equality_indicator_bound (l false 0) (l true 0)).mul (ite_complexity_bound_circuit_complexity_encoding (depends_on_single_coord.block_to_move g)
    ((field_element_equality_decoding k (l true 1) (c 0) (l false 1) (depends_on_single_coord.const 1)).and_complexity
      (field_element_equality_decoding k (l false 2) (c 0) (l true 2) (depends_on_single_coord.const 1)))
    ((equality_indicator_bound (l false 0) (c e)).and_complexity ((equality_indicator_bound (l false 1) (c 0)).and_complexity (equality_indicator_bound (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [ite_indicator_decomposition, prop_to_field_indicator_mul]
  refine prop_to_field_indicator_iff ?_
  simp only [hx, indicator_prop_eq_one_iff, triple_complementary_flag, slice_u, ← encoding_injective_combinatorics.eq_iff, binary_inverse_left he, h0, h1, add_zero]
  omega

lemma complexity_of_parametrized_family (hA : ∀ b, expressible_by_small_circuit s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    expressible_by_small_circuit (1000 * (s + card (subexponential_growth R × nested_bool_fin_sum_type R τ w) + card (algebraic_extension_properties R k w L) + 1)) (state_type_bounded_approximation_arrays e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, boolean_component_weight⟩ := comparison_encoding_with_400w (ι := ((option_bool_fin_pair_type τ L ⊕ subexponential_growth R × nested_bool_fin_sum_type R τ w) ⊕ algebraic_extension_properties R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (measurable_sum_elim (expressible_with_equality_constraint.use (bounded_complexity_via_indexing he fun p => .inr (.inl p)) (expressible_by_small_circuit.mul (expressible_by_small_circuit.mul
    (expressible_by_small_circuit.mul (universal_quantifier_measure_bound fun q => complexity_bound_with_multiple_indexings e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (universal_quantifier_measure_bound fun q : Fin 3 × Fin k =>
      measurable_ternary_op (depends_on_single_coord.block_to_move (.inl (.inl (.inl (.inl none))))) (depends_on_single_coord.block_to_move (.inl (.inr (.inl (true, q)))))
        (depends_on_single_coord.block_to_move (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (product_measure_bound fun t => bounded_combination_of_functions A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (depends_on_single_coord.block_to_move (.inr (some (t, true)))) (depends_on_single_coord.block_to_move (.inr (some (t, false)))) (fun _ => depends_on_single_coord.block_to_move _)
      fun _ => depends_on_single_coord.block_to_move _))))
    fun x => ?_) ?_
  · simp only [state_type_bounded_approximation_arrays, slope_at_prime, sum_split_sum_type_circuit_complexity_encoding_2, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [boolean_component_weight]
    · simp only [field_function_consistency_property, prop_to_field_indicator_mul, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (algebraic_extension_properties R k w L) = 6 * k + card L + 2 * card (indexed_product_type R w) := by
      simp only [algebraic_extension_properties, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma preservation_of_degree_and_bound (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    support_in_range i (i + 1) (constraint_poly_masking_complexity_framework A g g' m x) ∧ norm_from_origin D (constraint_poly_masking_complexity_framework A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold constraint_poly_masking_complexity_framework
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(is_sign_type_value.of_submodule _).bounded_complexity_in_range, (unit_norm_leq_one _).trans (one_le_pow₀ (by norm_num))⟩]

lemma sum_size_bound {B : Type} [Fintype B] {f : (B → F) → valuation_and_derivative_properties} {n : ℕ} (h : ∀ b, norm_from_origin D (f b) ≤ 2 ^ n) :
    norm_from_origin D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma product_size_bound {B : Type} [Fintype B] {f : B → valuation_and_derivative_properties} {n : ℕ} (h : ∀ b, norm_from_origin D (f b) ≤ 2 ^ n) :
    norm_from_origin D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (norm_finset_prod_le_circuit_complexity_encoding _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => norm_nonneg_normed_cone_structure_3 _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma indicator_mul_commute {p : Prop} {a : valuation_and_derivative_properties} : norm_from_origin D (of_submodule p * a) ≤ norm_from_origin D a := by
  exact norm_mul_le_circuit_complexity_encoding.trans
    (by simpa using mul_le_mul_of_nonneg_right (unit_norm_leq_one (D := D) p) (norm_nonneg_normed_cone_structure_3 D a))

lemma degree_and_bound_of_parametrized_family (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    support_in_range i (i + 1) (state_type_bounded_approximation_arrays e₁ e₂ e₃ A e x) ∧ norm_from_origin D (state_type_bounded_approximation_arrays e₁ e₂ e₃ A e x) ≤ 2 ^ (card (algebraic_extension_properties R k w L) + 4 * s)
      := by
  unfold state_type_bounded_approximation_arrays slope_at_prime
  refine ⟨support_in_range.marginalize fun u _ => support_in_range.marginalize fun v _ => support_in_range.marginalize fun m _ =>
    (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (support_in_range.prod_finite fun b _ => (preservation_of_degree_and_bound A hA _ _ _ _).1), ?_⟩
  refine (sum_size_bound fun u => sum_size_bound fun v => sum_size_bound fun m => indicator_mul_commute.trans
    (product_size_bound fun b => (preservation_of_degree_and_bound A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [algebraic_extension_properties, Fintype.card_sum, Fintype.card_bool]
  ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
