module

public import Proofs.function_encoding_boundedness
public import Proofs.finsupp_weight_norm
import Proofs.iterate_sum_periodicity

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma circuit_element.ball_bounds (f : circuit_element) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (v) : norm_from_origin D (f.ev v) ≤ 2 := by
  rcases f with f | c <;> simp only [circuit_element.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (is_sign_type_value.coe _).ball_bounds.trans one_le_two
  · split_ifs
    exacts [norm_mono_le_two ((hV c.1).2.2 _), by norm_num]
lemma circuit_element.bounded_complexity_in_range (f : circuit_element) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (v) : support_in_range lo hi (f.ev v) := by
  rcases f with f | c <;> simp only [circuit_element.ev, Sum.elim_inl, Sum.elim_inr]
  · exact (is_sign_type_value.coe _).bounded_complexity_in_range
  · split_ifs
    exacts [mono_is_bounded _ (hV c.1).1 (hV c.1).2.1, is_sign_type_value.stab_one.bounded_complexity_in_range]

lemma expressible_by_small_circuit.ball_bounds {Φ : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (x) :
    norm_from_origin D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := h
  rw [e]
  calc _ ≤ ∑ _a : A → F, ∏ _c : C, (2 : ℝ) := (norm_finset_sum_le_circuit_complexity_encoding _ _).trans <| sum_le_sum fun a _ =>
        (norm_finset_prod_le_circuit_complexity_encoding _ _).trans <|
          prod_le_prod₀ (fun c _ => norm_nonneg_normed_cone_structure_3 _ _) fun c _ => (rel c).ball_bounds hV _
    _ = 2 ^ (card A + card C) := by simp [Fintype.card_fun, ZMod.card, pow_add]
    _ ≤ 2 ^ (2 * s) := pow_le_pow_right₀ one_le_two (by omega)
lemma expressible_by_small_circuit.bounded_complexity_in_range {Φ : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) (hV : V.valid_encoding_structure_conditional_midpoint_protocol D lo hi) (x) : support_in_range lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, e⟩ := h
  rw [e]
  exact support_in_range.marginalize fun a _ => support_in_range.prod_finite fun c _ => (rel c).bounded_complexity_in_range hV _
omit V in
lemma Val.val_domain_valid_circuit_complexity_encoding_3 : Val.sub_base_case.valid_encoding_structure_conditional_midpoint_protocol D lo hi :=
  fun t => t.elim

lemma equality_decoding_complexity [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F}
    {o : (ι → F) → Fin w → F}
    (ha : ∀ j, depends_on_single_coord (a · j)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (1000 * (card J + w + 1)) fun x => of_submodule (fin_function_fin_equiv_combinatorics (o x) = wt (a x)) :=
  degree_monotone_circuit_complexity_encoding (bounded_complexity_framework.fiber_card ha ho) (by omega)
lemma sum_decoding_complexity [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_single_coord (a · j i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (1000 * (card J * (v + 1) + w + 1)) fun x => of_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j, fin_function_fin_equiv_combinatorics (a x j)) :=
  degree_monotone_circuit_complexity_encoding (bounded_complexity_framework.sum_encoding_bound_weight_encoding_bounds ha ho) (by generalize card J * (v + 1) = m; omega)
lemma weight_sum_indicator_complexity {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (a · j)) (σ : ℕ)
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ T) : expressible_by_small_shifted_circuit (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : bool_vec T → ι → F =>
      of_submodule (∑ g, wt (a (x g)) ≤ σ) :=
  approx_monotone_increasing (bounded_complexity_framework.sum_of_ratios_bound ha σ left_kernel_of_one_minus_eps) (by generalize card J + (T + 1) ^ 2 = m; omega) fun _ => rfl
lemma comparison_decoding_complexity [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F}
    (ha : ∀ i, depends_on_single_coord (a · i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (1000 * (n + w + 1)) fun x => of_submodule (∀ j, o x j = of_submodule (j.1 < fin_function_fin_equiv_combinatorics (a x))) :=
  degree_monotone_circuit_complexity_encoding (bounded_complexity_framework.threshold_encoding_bound ha ho) (by omega)

namespace uniformly_expressible_family
variable {Φ Ψ : I → (bool_vec T → ι → F) → valuation_and_derivative_properties}
lemma intro_2 {Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_shifted_circuit s Θ) : uniformly_expressible_family s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, fun _ _ => Empty.elim, by simp,
    approx_compose (f := (· ∘ Sum.inr)) h fun i => depends_on_single_coord.block_to_move (Sum.inr i), fun _ _ => rfl⟩
lemma depends_on {f : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s f) :
    uniformly_expressible_family s 0 fun (_ : I) (x : bool_vec T → ι → F) => ∏ g, f (x g) :=
  intro_2 (approx_monotone_increasing (approx_product_shift (reindex_preserves_measure h fun i => ((0 : bool_vec T), i))) le_rfl fun x => by simp)
lemma mono (h : uniformly_expressible_family s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : uniformly_expressible_family s' α' Ψ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  exact ⟨D, _, Θ, d, hD.trans b, approx_monotone_increasing hΘ a fun _ => rfl, fun i x => Eq.trans (r i x) (e i x)⟩
lemma flat_case_split {I' : Type} (h : uniformly_expressible_family s α Φ) (r : I' → I) : uniformly_expressible_family s α fun i => Φ (r i) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := h
  exact ⟨D, _, Θ, fun i => d (r i), hD, hΘ, fun i => e (r i)⟩
lemma comp (h : uniformly_expressible_family s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, depends_on_single_coord (f · i)) :
    uniformly_expressible_family s α fun i x => Φ i fun g => f (x g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, approx_compose (f := fun z => Sum.elim (z ∘ Sum.inl) (f (z ∘ Sum.inr))) hΘ ?_,
    fun i x => r _ _⟩
  rintro (c | i)
  exacts [depends_on_single_coord.block_to_move (Sum.inl c), (hf i).reindex_2 Sum.inr]
lemma reindex_2 (h : uniformly_expressible_family s α Φ) (r : ι → κ) : uniformly_expressible_family s α fun i x => Φ i fun g j => x g (r j) :=
  h.comp (fun z j => z (r j)) fun j => depends_on_single_coord.block_to_move (r j)
lemma mul (h : uniformly_expressible_family s α Φ) (h' : uniformly_expressible_family s' α' Ψ) : uniformly_expressible_family (s + s') (α + α') fun i x => Φ i x * Ψ i x := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  obtain ⟨D', _, tiling_type, d', hD', coeff_zero_eq, r'⟩ := h'
  refine ⟨D ⊕ D', _, _, fun i g => Sum.elim (d i g) (d' i g), by rw [Fintype.card_sum]; omega,
    approx_mul_circuit_complexity_encoding_3 (approx_compose (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) hΘ ?_)
      (approx_compose (f := fun z => Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr)) coeff_zero_eq ?_),
    fun i x => congrArg₂ (· * ·) (r i x) (r' i x)⟩
  all_goals rintro (c | j) <;> exact depends_on_single_coord.block_to_move _
lemma prod_finite {J : Type} [Fintype J] {Φ : J → I → (bool_vec T → ι → F) → valuation_and_derivative_properties} (h : ∀ j, uniformly_expressible_family s α (Φ j)) :
    uniformly_expressible_family (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key (S : Finset J) : uniformly_expressible_family (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := by
    induction S using Finset.induction_on with
    | empty => exact (depends_on (constant_one_complexity (s := 0))).mono (by simp) (by simp) fun _ _ => by simp
    | @insert a S ha ih =>
      exact ((h a).mul ih).mono (by simp [ha, add_mul, add_comm]) (by simp [ha, add_mul, add_comm])
        fun i x => (prod_insert (f := (Φ · i x)) ha).symm
  simpa using key univ
lemma marginalize [Fintype κ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → valuation_and_derivative_properties} (h : uniformly_expressible_family s α Φ) :
    uniformly_expressible_family (card κ + s) α fun i x => ∑ b : bool_vec T → κ → F, Φ i fun g => Sum.elim (x g) (b g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D, _, _, d, hD, approx_sum_type_extend (approx_compose (f := fun z =>
    Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (z ∘ Sum.inr))) hΘ ?_),
    fun i x => sum_congr rfl fun b _ => r i _⟩
  rintro (c | i | k) <;> exact depends_on_single_coord.block_to_move _
lemma sum_elim_right_multivariate_poly_family [Fintype κ] {Φ : I → (bool_vec T → ι ⊕ κ → F) → valuation_and_derivative_properties} (h : uniformly_expressible_family s α Φ) (c : I → bool_vec T → κ → F) :
    uniformly_expressible_family s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := h
  refine ⟨D ⊕ κ, _, _, fun i g => Sum.elim (d i g) (c i g), by rw [Fintype.card_sum]; omega,
    approx_compose (f := fun z =>
      Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl ∘ Sum.inr))) hΘ ?_,
    fun i x => r i _⟩
  rintro (a | i | k) <;> exact depends_on_single_coord.block_to_move _
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @uniformly_expressible_family V _ _ _ s α Φ) : @uniformly_expressible_family V' _ _ _ s α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, r⟩ := H
  exact ⟨D, _, Θ, d, hD, expressible_by_small_shifted_circuit.lift' h hΘ, r⟩
lemma pair_bounded [Fintype κ] (T_ge_ten_pow_eight : 10 ^ 8 ≤ T) {f : I → (bool_vec T × κ → F) → valuation_and_derivative_properties}
    (h : ∀ i, expressible_by_small_circuit_val (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    uniformly_expressible_family (x * T ^ 4) (x * T ^ 2) fun i (y : bool_vec T → κ → F) => f i fun p => y p.1 p.2 := by
  have T1 : 100000000 ≤ T := by simpa using T_ge_ten_pow_eight
  have := T.lt_two_pow_self
  obtain ⟨D, _, Θ, hD, hΘ, hU⟩ :=
    secondary_result_domain_expansion κ T x (T + 2) (by rw [pow_succ, pow_succ]; omega) (by omega)
  choose d hd using fun i => hU (f i) (h i)
  refine ⟨D, _, Θ, d, hD.trans ?_, approx_monotone_increasing hΘ ?_ fun _ => rfl, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ x * T ^ 2 := by nlinarith [Nat.mul_le_mul_left (x * T) (show 600 ≤ T by omega)]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ x * T ^ 4 := by nlinarith [Nat.mul_le_mul_left (x * T ^ 3) (show 54000000 ≤ T by omega)]
lemma of_Over_pair [Fintype κ] (T_ge_ten_pow_eight : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ]
    {Φ : I → (bool_vec T → ι ⊕ κ → F) → valuation_and_derivative_properties} (H : uniformly_expressible_family s α Φ)
    (r : μ → ι) (G : I → (bool_vec T × μ → F) → bool_vec T × κ → F) (h : ∀ i, expressible_with_equality_constraint (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : uniformly_expressible_family (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) := by
  have hp := pair_bounded (κ := μ ⊕ κ) T_ge_ten_pow_eight
    (fun i => reindex_preserves_measure (V₀ := Val.sub_base_case) (h i) (Equiv.prodSumDistrib _ _ _).symm)
    (by simpa using h1) h2
  refine (((hp.reindex_2 (Sum.map r id)).mul H).marginalize).mono (Nat.add_le_add_right (by omega) _) le_rfl
    fun i y => (sum_congr rfl fun b _ => ?_).trans (indicator_delta_right
      (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) fun b => Φ i fun g => Sum.elim (y g) (b g))
  try dsimp only
  congr 1
  exact prop_to_field_indicator_iff ⟨fun e => by ext g k; exact congrFun e (g, k), by rintro rfl; rfl⟩
end uniformly_expressible_family

end
end entropy_decomposition_determinant.circuit_complexity_encoding
