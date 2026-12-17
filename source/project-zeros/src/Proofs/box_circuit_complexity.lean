module
public import Proofs.circuit_complexity_encoding_3
public import Proofs.circuit_complexity_encoding_10
import Proofs.pushforward_sum_bound
import Proofs.circuit_complexity_encoding_4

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

variable {ι κ κ' : Type} {T : ℕ}

def box_property_definition [Val] (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (i c : ℕ) (p : box_parameter) [Fintype ι] (f : (bool_vec T → ι → F) → valuation_and_derivative_properties)
    (g : (bool_vec T → κ → F) → valuation_and_derivative_properties) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (bool_vec T → ι ⊕ A → F) → valuation_and_derivative_properties) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    expressible_by_small_shifted_circuit_single p.s p.α L ∧ (∀ x, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ support_in_range 0 (i + p.bounded_complexity_in_range) (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧
    ∀ h, approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p.bounded_complexity_in_range c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : bool_vec T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma vp_comp_preserves_property {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : depends_on_single_coord φ) (hr : ∀ k, depends_on_single_coord (r · k)) :
    depends_on_single_coord fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma sum_weight_bound_circuit_complexity_encoding_3 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (bool_vec T → A → F) → valuation_and_derivative_properties}
    (hw : ∀ u, norm_from_origin D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm_from_origin D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (sum_bound_exponential hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma pow_two_mul_mono {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma approximation_property_circuit_complexity_encoding.frame_reduce_step {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → valuation_and_derivative_properties} (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → valuation_and_derivative_properties)
    (r : Z' → A → Z) (he : ∀ z y, support_in_range 0 i (M z y)) (hn : ∀ z, ∑ y, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (M z y) ≤ 2 ^ m) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.derivative_region (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).transport_by_equiv (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.box_monotone_circuit_complexity_encoding [Val] [Fintype ι] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i : ℕ} {p q : box_parameter} {f : (bool_vec T → ι → F) → valuation_and_derivative_properties}
    (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (h0 : p.bounded_complexity_in_range = q.bounded_complexity_in_range) (e : p.Le q) : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := e
  refine ⟨S, inferInstance, B, hS.trans bounded_height_and_index_main_implication, uniformly_expressible_family.mono hB eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_two_mul_mono e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {i c c' s α a : ℕ} {p q : box_parameter}
  {f : (bool_vec T → ι → F) → valuation_and_derivative_properties} {g : (bool_vec T → κ → F) → valuation_and_derivative_properties} {k : (bool_vec T → κ' → F) → valuation_and_derivative_properties}
lemma box_property_definition.mono (H : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c p f g) (hc : c' ≤ c) (h0 : p.bounded_complexity_in_range = q.bounded_complexity_in_range) (h : p.Le q) : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans bounded_height_and_index_main_implication, uniformly_expressible_family.mono hL eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_two_mul_mono e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma box_property_definition.intro_2 (H : decomposition_property_circuit_complexity_encoding_4 s α a f g) : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, uniformly_expressible_family.property_unfolding hL, fun x => ⟨by simpa using (hs x).ball_bounds, (hs x).bounded_complexity_in_range⟩, hr,
    fun h => (approximation_property_circuit_complexity_encoding.norm_self_le _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma box_property_definition.trans (H : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c p f g) (H' : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms (i + p.bounded_complexity_in_range) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, depends_on_single_coord (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have choice_q_H_pi_bound : ∀ j, depends_on_single_coord (f2 · j) := by
    rintro (j | a)
    exacts [vp_comp_preserves_property (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 choice_q_H_pi_bound), fun x => ⟨?_, ?_⟩, fun j => vp_comp_preserves_property (hr' j) choice_q_H_pi_bound, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := mul_valuation_add (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.bounded_complexity_in_range ≤ i + (p.bounded_complexity_in_range + q.bounded_complexity_in_range); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.bounded_complexity_in_range + q.bounded_complexity_in_range ≤ i + (p.bounded_complexity_in_range + q.bounded_complexity_in_range); omega))
  · have H2 := approximation_property_circuit_complexity_encoding.frame_reduce_step (hR' h) (fun (z : bool_vec T → ι → F) (u : bool_vec T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : bool_vec T → ι → F) (u : bool_vec T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_weight_bound_circuit_complexity_encoding_3 hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [sum_decompose_sum_type_circuit_complexity_encoding_3]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma box_property_definition.both (H : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c p f g) (hk : ∀ x, is_sign_type_value (k x)) : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, depends_on_single_coord (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have choice_q_H_pi_bound : ∀ j, depends_on_single_coord fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, vp_comp_preserves_property (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, choice_q_H_pi_bound, fun h => ?_⟩
  refine (approximation_property_circuit_complexity_encoding.frame_reduce_step (m := 0) (hR h) (fun (z : bool_vec T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).bounded_complexity_in_range) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).ball_bounds
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma lattice_function_bound_circuit_complexity_encoding (𝓛 : complex_structure_circuit_complexity_encoding) (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties) :
    decomposition_property_circuit_complexity_encoding_4 (card 𝓛.W_x_T_l * card 𝓛.subexponential_growth * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.W_x_T_l * card 𝓛.subexponential_growth * 2 ^ (𝓛.l + 1)) (𝓛.div_nat_map Φ)
      (both (product_no_Q_index (J := 𝓛.pair_of_type) (coproduct_type := 𝓛.coproduct_type) (Kv := bool_vec (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.sub_base_case
  let P : (𝓛.type_c ⊕ (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : expressible_by_small_circuit (card 𝓛.W_x_T_l * card 𝓛.subexponential_growth * 2 ^ (𝓛.l + 1)) fun z => of_submodule (P z) := by
    refine degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun s => universal_quantifier_measure_bound fun j => measurable_ternary_op
      (f := fun z : 𝓛.type_c ⊕ (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.type_c ⊕ (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.type_c ⊕ (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.type_c ⊕ (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) →
      (𝓛.pair_of_type × ((Bool ⊕ 𝓛.coproduct_type) ⊕ bool_vec (𝓛.l + 1))) ⊕ 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.case_split_fn (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, depends_on_single_coord (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1), inferInstance, fun x => ∏ g, of_submodule (P (x g)), r, le_of_eq ?_, uniformly_expressible_family.depends_on hP,
    fun x => is_sign_type_value.prod_finite fun _ => is_sign_type_value.of_submodule _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [indicator_prod_eq_forall]
  exact Finset.sum_congr rfl fun u _ => rfl

def box_decomposition_property [Val] (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (𝓛 : complex_structure_circuit_complexity_encoding) (E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties) (h i₁ k₁ c m i₂ r : ℕ) (p : box_parameter) : Prop :=
  ∃ mid : (bool_vec 𝓛.T → 𝓛.type_c → F) → valuation_and_derivative_properties,
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) z) (fun z _ _ => mid z) ∧
    (∀ x, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ support_in_range 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.bounded_complexity_in_range ≤ r → Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p mid

theorem main_composition_theorem_circuit_complexity_encoding [Val] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {𝓛 : complex_structure_circuit_complexity_encoding} {E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties} [Fintype κ] {g : (bool_vec 𝓛.T → κ → F) → valuation_and_derivative_properties}
    {h i₁ c i₂ r : ℕ} {p q : box_parameter} (H : box_property_definition dual_pair_condition_orthogonal_partial_sums_bilinear_forms i₁ c p (𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E)) g) (hg : ∀ x, is_sign_type_value (g x))
    (hi : i₁ + p.bounded_complexity_in_range ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.bounded_complexity_in_range ≤ r → Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i q g) :
    box_decomposition_property dual_pair_condition_orthogonal_partial_sums_bilinear_forms 𝓛 E h i₁ p.bounded_complexity_in_range c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (bool_vec 𝓛.T → 𝓛.type_c → F) → valuation_and_derivative_properties :=
    fun z => ∑ u : bool_vec 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, support_in_range.marginalize fun u _ => (hn _).2.mul (hg _).bounded_complexity_in_range⟩, fun i norm_inv_two_i_complex_le_one hir => ?_⟩
  · calc _ ≤ _ := norm_finset_sum_le_circuit_complexity_encoding _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => norm_mul_le_circuit_complexity_encoding.trans (mul_le_of_le_one_right (norm_nonneg_normed_cone_structure_3 _ _) (hg _).ball_bounds)
      _ ≤ _ := sum_weight_bound_circuit_complexity_encoding_3 hA fun u => (hn _).1
  let f1 : ((𝓛.type_c ⊕ Bool × Empty) ⊕ A → F) → 𝓛.type_c ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, depends_on_single_coord (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.box_extend (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => vp_comp_preserves_property (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (approximation_property_circuit_complexity_encoding.norm_self_le _).congr (fun z a b => by
      rw [Subsingleton.elim a b, positive_eq_one rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i norm_inv_two_i_complex_le_one (le_trans (by show i + q.bounded_complexity_in_range ≤ i + (q.bounded_complexity_in_range + 0); omega) hir))
  refine Box.box_monotone_circuit_complexity_encoding this (by show 0 + q.bounded_complexity_in_range = q.bounded_complexity_in_range + 0; omega) ?_
  show 0 + q.bounded_complexity_in_range ≤ q.bounded_complexity_in_range + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma product_trivial_bound {Q index_type_third_coproduct : Type} [Fintype Q] {t : ℕ} (E : (index_type_third_coproduct → F) → valuation_and_derivative_properties) :
    decomposition_property_circuit_complexity_encoding_4 0 0 0 (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q × bool_vec t) E)
      (product_of_evaluations_circuit_complexity_encoding (J := Q) fun x : bool_vec t × index_type_third_coproduct → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × bool_vec t × index_type_third_coproduct, depends_on_single_coord fun y : (Q × bool_vec t) × index_type_third_coproduct → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert decomposition_property_circuit_complexity_encoding_4.comp (T := T) (g := product_of_evaluations_circuit_complexity_encoding (J := Q) fun x : bool_vec t × index_type_third_coproduct → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [product_of_evaluations_circuit_complexity_encoding, Fintype.prod_prod_type]

end
end entropy_decomposition_determinant.circuit_complexity_encoding
