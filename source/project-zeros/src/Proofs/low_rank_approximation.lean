module

public import Proofs.boolean_approximation
import Proofs.transfer_operator_bounds
import Proofs.indicator_sum_reindex

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (h i : ℕ) : ℝ := 2 * (2 * (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D * h) + 1) ^ i

section
variable {Z T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype T]
structure low_rank_decomposition_circuit_complexity_encoding_3 (D i c : ℕ) (n : ℝ) (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → valuation_and_derivative_properties) : Prop where
  bounded_complexity_in_range : ∀ xl neg_twice_imag_part z tail_sum_term tr, support_in_range 0 i (L xl neg_twice_imag_part z tail_sum_term tr)
  norm : ∀ xl neg_twice_imag_part, ∑ z, ∑ tail_sum_term, ∑ tr, norm_from_origin D (L xl neg_twice_imag_part z tail_sum_term tr) ≤ 2 ^ c
  left : tensor_rank n fun (p : doubly_stoch_matrix_field × T) (q : ratio_polynomial_range_property × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : tensor_rank n fun (p : doubly_stoch_matrix_field × Z × T) (q : ratio_polynomial_range_property × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def contract_with_phi (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → valuation_and_derivative_properties) (Φ : Z → T → T → valuation_and_derivative_properties) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) : valuation_and_derivative_properties :=
  ∑ z, ∑ tail_sum_term, ∑ tr, L xl neg_twice_imag_part z tail_sum_term tr * Φ z tail_sum_term tr
end

def corner_distance_structure {doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype ratio_polynomial_range_property] (s h k : ℕ) (r : ℝ) (A B : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ) : Prop :=
  ∃ hensel_lift_main : Matrix doubly_stoch_matrix_field ratio_polynomial_range_property ℚ, (hensel_lift_main.rank : ℝ) ≤ r ∧ (∀ x y, |hensel_lift_main x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, approx_mod_integer (2 * k / 2 ^ s) (A x y) (B x y + hensel_lift_main x y)

namespace corner_distance_structure
variable {doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype ratio_polynomial_range_property] {s h k k' : ℕ} {r r' : ℝ} {A B C : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ}
lemma mono (H : corner_distance_structure s h k r A B) (e : r ≤ r') : corner_distance_structure s h k r' A B := by
  obtain ⟨hensel_lift_main, h1, h2, h3⟩ := H
  exact ⟨hensel_lift_main, h1.trans e, h2, h3⟩
lemma of_pointwise_bound (hr : 0 ≤ r) (H : ∀ x y, approx_mod_integer (2 * k / 2 ^ s) (A x y) (B x y)) : corner_distance_structure s h k r A B :=
    by
  exact ⟨0, by simpa using hr, fun _ _ => by rw [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_equality (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : corner_distance_structure s h k r A B := by
  exact of_pointwise_bound hr fun x y => by rw [H]; exact approx_mod_integer.norm_self_le (by positivity) _
lemma congr {A' B' : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ} (H : corner_distance_structure s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    corner_distance_structure s h k r A' B' := by
  obtain ⟨hensel_lift_main, h1, h2, h3⟩ := H
  exact ⟨hensel_lift_main, h1, h2, fun x y => by rw [e, e']; exact h3 x y⟩
lemma trans (H : corner_distance_structure s h k r A B) (H' : corner_distance_structure s h k' r' B C) : corner_distance_structure s h (k + k') (r + r') A C := by
  obtain ⟨D1, r1, choice_2_aI1_n1_le_k0_2T, c1⟩ := H
  obtain ⟨D2, r2, choice_a_n1_bound, c2⟩ := H'
  refine ⟨D1 + D2, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (matrix_rank_subadditivity_circuit_complexity_encoding_3 D1 D2)).trans (by push_cast; exact add_le_add r1 r2)
  · rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := choice_2_aI1_n1_le_k0_2T x y
    have := choice_a_n1_bound x y
    push_cast
    linarith
  · convert (c1 x y).trans ((c2 x y).approx_add_shift (D1 x y)) using 1
    all_goals first | (rw [Matrix.add_apply]; ring) | (push_cast; ring)
end corner_distance_structure

lemma Frame.frame_rho_monotone_circuit_complexity_encoding_3 (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h i ≤ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

section
variable {Z T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T
    → T → valuation_and_derivative_properties}
  {Φ : Z → T → T → valuation_and_derivative_properties}
lemma low_rank_decomposition_circuit_complexity_encoding_3.mono (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (e : i ≤ i') (e' : c ≤ c') : low_rank_decomposition_circuit_complexity_encoding_3 D i' c' n L := by
  exact ⟨fun _ _ _ _ _ => (H.bounded_complexity_in_range _ _ _ _ _).mono le_rfl e,
    fun xl neg_twice_imag_part => (H.norm xl neg_twice_imag_part).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma low_rank_decomposition_circuit_complexity_encoding_3.s_nonneg (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) : 0 ≤ n := by
  exact H.left.s_nonneg
private lemma low_rank_decomposition_circuit_complexity_encoding_3.product_nonneg (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (h j k : ℕ) :
    0 ≤ k * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h j * n * card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ := by
  have := H.s_nonneg
  unfold Frame.ρ
  positivity
lemma low_rank_decomposition_circuit_complexity_encoding_3.preserves_circuit_complexity_encoding (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (e : i ≤ i') (he : ∀ z a b, support_in_range 0 i' (Φ z a b)) (xl neg_twice_imag_part) :
    support_in_range 0 i' (contract_with_phi L Φ xl neg_twice_imag_part) := by
  unfold contract_with_phi
  exact support_in_range.marginalize fun z _ => support_in_range.marginalize fun a _ => support_in_range.marginalize fun b _ => ((H.bounded_complexity_in_range _ _ _ _ _).mono le_rfl e).mul
      (he z a b)
lemma low_rank_decomposition_circuit_complexity_encoding_3.linear_combination_norm_bound_circuit_complexity_encoding (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hn : ∀ z a b, norm_from_origin D (Φ z a b) ≤ 2 ^ m) (xl neg_twice_imag_part) :
    norm_from_origin D (contract_with_phi L Φ xl neg_twice_imag_part) ≤ 2 ^ (c + m) := by
  unfold contract_with_phi
  refine ((norm_finset_sum_le_circuit_complexity_encoding _ _).trans (sum_le_sum fun z _ => (norm_finset_sum_le_circuit_complexity_encoding _ _).trans
    (sum_le_sum fun a _ => norm_finset_sum_le_circuit_complexity_encoding _ _))).trans ?_
  have := double_sum_product_bound_circuit_complexity_encoding_3 (D := D) (L := fun a : Z × T × T => L xl neg_twice_imag_part a.1 a.2.1 a.2.2)
    (M := fun a (_ : Unit) => Φ a.1 a.2.1 a.2.2)
    (by simpa only [Fintype.sum_prod_type] using H.norm xl neg_twice_imag_part) fun a => by simpa using hn _ _ _
  simpa [Fintype.sum_prod_type] using this
private lemma linear_combination_of_product {Y : Type} [Fintype Y] (M G : Z → T → T → Y → valuation_and_derivative_properties) (xl neg_twice_imag_part) :
    contract_with_phi L (fun z a b => ∑ y, M z a b y * G z a b y) xl neg_twice_imag_part = ∑ q : (Z × T × T) × Y,
      L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 :=
          by
  simp only [contract_with_phi, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma low_rank_decomposition_circuit_complexity_encoding_3.linear_combination_product_norm_bound {Y : Type} [Fintype Y] (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) {M : Z → T → T → Y → valuation_and_derivative_properties}
    (hn : ∀ z a b, ∑ y, norm_from_origin D (M z a b y) ≤ 2 ^ m) (xl neg_twice_imag_part) : ∑ q : (Z × T × T) × Y,
      norm_from_origin D (L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact double_sum_product_bound_circuit_complexity_encoding_3 (L := fun a : Z × T × T => L xl neg_twice_imag_part a.1 a.2.1 a.2.2)
    (M := fun a y => M a.1 a.2.1 a.2.2 y) (by simpa only [Fintype.sum_prod_type] using H.norm xl neg_twice_imag_part)
    fun a => hn _ _ _
private lemma low_rank_decomposition_circuit_complexity_encoding_3.linear_combination_left_smoothness {n' : ℝ} (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hl : tensor_rank n' fun a (q : Z × T) => Φ q.1 a q.2)
    :
    tensor_rank (n * n') (contract_with_phi L Φ) := by
  refine ((H.left.mul (hl.comp Prod.snd Prod.snd)).marginalize).congr fun x y => ?_
  simp only [contract_with_phi, Fintype.sum_prod_type]
  exact sum_comm
private lemma low_rank_decomposition_circuit_complexity_encoding_3.linear_combination_right_smoothness {n' : ℝ} (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hr : tensor_rank n' fun (q : Z × T) b => Φ q.1 q.2
    b) :
    tensor_rank (n * n') (contract_with_phi L Φ) := by
  refine ((H.right.mul (hr.comp Prod.snd Prod.snd)).marginalize).congr fun x y => ?_
  simp only [contract_with_phi, Fintype.sum_prod_type]
private lemma low_rank_decomposition_circuit_complexity_encoding_3.matrix_rank_and_entry_bound_circuit_complexity_encoding_3 [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hD
    : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, support_in_range 0 i (Φ z a b)) (hn : ∀ z a b, norm_from_origin D (Φ z a b) ≤ 2 ^ m) (hc : c +
        m ≤ h)
    (hw : tensor_rank n' (contract_with_phi L Φ)) :
    ((Matrix.of fun x y => phi_from_scaled H i (contract_with_phi L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |phi_from_scaled H i (contract_with_phi L Φ x y)| ≤ 2 ^ h := by
  have bounded_complexity_in_range := fun x y => hL.preserves_circuit_complexity_encoding le_rfl he x y
  have nb : ∀ x y, norm_from_origin D (contract_with_phi L Φ x y) ≤ 2 ^ h := fun x y =>
    (hL.linear_combination_norm_bound_circuit_complexity_encoding hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => by exact_mod_cast (abs_partial_sum_bounded hi (bounded_complexity_in_range x y)).trans (nb x y)⟩
  have := matrix_rank_bound_circuit_complexity_encoding_3 (index_in_range H i) _ hw bounded_complexity_in_range fun x y e he => support_exponent_le_of_norm_le_pow hD (nb x y) he
  push_cast at this
  exact this
end

section
variable {Z Z' T T' A doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D
    i c m : ℕ}
  {n : ℝ} {L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z' → T' × T → T' × T → valuation_and_derivative_properties} {M : Z' → T' → T' → A → valuation_and_derivative_properties}
private def compose_linear_combination (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z' → T' × T → T' × T → valuation_and_derivative_properties) (M : Z' → T' → T' → A → valuation_and_derivative_properties)
    (r : Z' → T' → T' → A → Z) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) (z : Z) (a b : T) : valuation_and_derivative_properties :=
  pushforward_sum (fun q : (Z' × T' × T') × A => L xl neg_twice_imag_part q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma compose_linear_combination_expand (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → valuation_and_derivative_properties) (xl neg_twice_imag_part) :
    contract_with_phi L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl neg_twice_imag_part = contract_with_phi (compose_linear_combination L M
        r) Φ xl neg_twice_imag_part := by
  refine (linear_combination_of_product (L := L) (fun z a b y => M z a.1 b.1 y) (fun z a b y => Φ (r z a.1 b.1 y) a.2
      b.2)
    xl neg_twice_imag_part).trans ?_
  rw [curried_sum_reindex]
  conv_rhs => rw [contract_with_phi, triple_sum_commute]
  simp only [compose_linear_combination, sum_comap_eq_sum_pushforward]

private lemma low_rank_decomposition_circuit_complexity_encoding_3.derivative_region (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, support_in_range 0 i (M z a
    b y))
    (hn : ∀ z a b, ∑ y, norm_from_origin D (M z a b y) ≤ 2 ^ m) : low_rank_decomposition_circuit_complexity_encoding_3 D i (c + m) (card T' * n) (compose_linear_combination L M r) :=
        by
  refine ⟨fun xl neg_twice_imag_part z a b => preserved_under_comap_circuit_complexity_encoding (fun q => (H.bounded_complexity_in_range _ _ _ _ _).mul (he _ _ _ _)) _ _, fun xl neg_twice_imag_part =>
      ?_, ?_, ?_⟩
  · unfold compose_linear_combination
    rw [triple_sum_commute]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_bound_via_reindexing_circuit_complexity_encoding _ _).trans ?_
    have := H.linear_combination_product_norm_bound (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl neg_twice_imag_part
    rw [curried_sum_reindex] at this
    exact this
  · refine (tensor_rank.sum_finite_index fun t : T' => ((H.left.comp (fun x : doubly_stoch_matrix_field × T => (x.1, (t, x.2)))
      fun y : (ratio_polynomial_range_property × Z × T) × (Z' × T' × A) => (y.1.1, y.2.1, (y.2.2.1, y.1.2.2))).le_mul_right_mono
      fun y => M y.2.1 t y.2.2.1 y.2.2.2 * of_submodule (y.1.2.1 = r y.2.1 t y.2.2.1
          y.2.2.2)).rank_partial_trace).congr
      fun x y => ?_
    simp only [compose_linear_combination, pushforward_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · refine (tensor_rank.sum_finite_index fun t : T' => ((H.right.swap.comp (fun y : ratio_polynomial_range_property × T => (y.1, (t, y.2)))
      fun x : (doubly_stoch_matrix_field × Z × T) × (Z' × T' × A) => (x.1.1, x.2.1, (x.2.2.1, x.1.2.2))).le_mul_right_mono
      fun x => M x.2.1 x.2.2.1 t x.2.2.2 * of_submodule (x.1.2.1 = r x.2.1 x.2.2.1 t
          x.2.2.2)).rank_partial_trace.swap).congr
      fun x y => ?_
    simp only [compose_linear_combination, pushforward_sum, Fintype.sum_prod_type]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

def approximation_property_circuit_complexity_encoding (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → valuation_and_derivative_properties) :
    Prop :=
  ∀ (doubly_stoch_matrix_field ratio_polynomial_range_property : Type) [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] (n : ℝ) (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → valuation_and_derivative_properties), low_rank_decomposition_circuit_complexity_encoding_3 dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i c n L
      →
    corner_distance_structure dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s h k (k * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k) * n * card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ)
      (fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (contract_with_phi L Φ xl neg_twice_imag_part)) fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (i + k) (contract_with_phi L Φ' xl neg_twice_imag_part)

namespace approximation_property_circuit_complexity_encoding
variable {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' weight_data_hypothesis : Z → T → T → valuation_and_derivative_properties}
lemma norm_self_le (Φ : Z → T → T → valuation_and_derivative_properties) : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i 0 c Φ Φ := by
  intro _ _ _ _ _ _ _
  exact corner_distance_structure.of_equality (by simp) fun _ _ => rfl
lemma mono (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (e : c' ≤ c) : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c' Φ Φ' := by
  intro _ _ _ _ n L hL
  exact H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ ker_cod_restrict} (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, ker_cod_restrict z a b
    = Φ' z a b) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Ψ ker_cod_restrict := by
  rwa [funext₃ e, funext₃ e']
lemma trans (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (H' : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h (i + k) k' c Φ' weight_data_hypothesis) : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i (k + k') c Φ weight_data_hypothesis
    := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  have h1 := H doubly_stoch_matrix_field ratio_polynomial_range_property n L hL
  have h2 := H' doubly_stoch_matrix_field ratio_polynomial_range_property n L (hL.mono (Nat.le_add_right _ _) le_rfl)
  rw [← add_assoc]
  refine (h1.trans h2).mono ?_
  have := hL.s_nonneg
  have := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.frame_rho_monotone_circuit_complexity_encoding_3 h (Nat.le_add_right (i + k) k')
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
lemma entropy_weight {h'} (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + k) h') (he : ∀ z a b, support_in_range 0 i (Φ z a b)) : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ :=
    by
  intro _ _ _ _ n L hL
  exact corner_distance_structure.of_equality (hL.product_nonneg dual_pair_condition_orthogonal_partial_sums_bilinear_forms h _ k) fun x y => (flat_height_constant hF (hL.preserves_circuit_complexity_encoding le_rfl he x
      y)).symm
lemma approximation_property_one_step {m h'} (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 1) h') (hE : ∀ z a b, equiv_modulo_i i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, support_in_range 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h') :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  refine corner_distance_structure.of_pointwise_bound (hL.product_nonneg dual_pair_condition_orthogonal_partial_sums_bilinear_forms h _ 1) fun x y => ?_
  have e : equiv_modulo_i i (contract_with_phi L Φ' x y) (contract_with_phi L Φ x y) := by
    unfold contract_with_phi
    exact equiv_modulo_i.marginalize fun z _ => equiv_modulo_i.marginalize fun a _ => equiv_modulo_i.marginalize fun b _ => (equiv_modulo_i.norm_self_le _).mul (hE z a b)
  have := e.phi_from_scaled (H := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H) 1
  rw [one_mul, one_mul] at this
  rw [← this]
  refine (trunc (s := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (hL.preserves_circuit_complexity_encoding (Nat.le_succ i) he x y) (hL.linear_combination_norm_bound_circuit_complexity_encoding hn x y) ?_).mono ?_
  · rw [hF.2.2 i le_rfl (Nat.lt_succ_self i)]; omega
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    norm_num
lemma flat_product_sum_inequality {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → valuation_and_derivative_properties) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → optional_bool → valuation_and_derivative_properties)
    (hL : ∀ z a b y, support_in_range 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, smoothness_data_structure dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h') (hp : p.parameter_constraints_modular_lift_approximations h' u σ) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, of_submodule (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n good_point_analytic_differentiability hC
  obtain ⟨period_matrix_col0, geodesic_triangle_bound, weight_vector_root_height_bounds_3_3⟩ := hF.weight_formula_mid_range le_rfl (Nat.lt_succ_self i)
  refine corner_distance_structure.of_pointwise_bound (hC.product_nonneg dual_pair_condition_orthogonal_partial_sums_bilinear_forms h _ 1) fun x y => ?_
  rw [linear_combination_of_product, linear_combination_of_product]
  exact (iterative_approximation_step_circuit_complexity_encoding (fun q : (Z × T × T) × Y => good_point_analytic_differentiability x y q.1.1 q.1.2.1 q.1.2.2 * L q.1.1 q.1.2.1 q.1.2.2
      q.2)
    (fun q => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2) period_matrix_col0 geodesic_triangle_bound weight_vector_root_height_bounds_3_3
    (fun q => (hC.bounded_complexity_in_range _ _ _ _ _).mul (hL _ _ _ _)) (hC.linear_combination_product_norm_bound hn x y) (fun q => hg _ _ _ _) hU
        (by omega) hp).mono
    (by simp)
lemma drop {m : ℕ} {schmidt_subspace_conditions polynomial_approximation_and_separation : Z → T → T → valuation_and_derivative_properties} (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + schmidt_subspace_conditions z a b + polynomial_approximation_and_separation z a b)
    (he : ∀ z a b, support_in_range 0 i (Φ' z a b) ∧ support_in_range 0 i (schmidt_subspace_conditions z a b) ∧ support_in_range 0 i (polynomial_approximation_and_separation z a b))
    (hn : ∀ z a b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (schmidt_subspace_conditions z a b) ≤ 2 ^ m ∧ norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (polynomial_approximation_and_separation z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : tensor_rank (card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ) fun a (q : Z × T) => schmidt_subspace_conditions q.1 a q.2)
    (hr : tensor_rank (card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ) fun (q : Z × T) b => polynomial_approximation_and_separation q.1 q.2 b) : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  obtain ⟨l1, choice_q_H_pi_bound⟩ := hL.matrix_rank_and_entry_bound_circuit_complexity_encoding_3 dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D_positive hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1)
      hc
    (hL.linear_combination_left_smoothness hl)
  obtain ⟨r1, r2⟩ := hL.matrix_rank_and_entry_bound_circuit_complexity_encoding_3 dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D_positive hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2)
      hc
    (hL.linear_combination_right_smoothness hr)
  refine ⟨Matrix.of (fun x y => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (contract_with_phi L schmidt_subspace_conditions x y)) + Matrix.of fun x y => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i
      (contract_with_phi L polynomial_approximation_and_separation x y),
    ?_, fun x y => ?_, fun x y => ?_⟩
  · have h3 : 0 ≤ n * (card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ) := mul_nonneg hL.s_nonneg (by positivity)
    calc _ ≤ ((Matrix.of fun x y => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (contract_with_phi L schmidt_subspace_conditions x y)).rank : ℝ) +
          (Matrix.of fun x y => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (contract_with_phi L polynomial_approximation_and_separation x y)).rank := by
          exact_mod_cast matrix_rank_subadditivity_circuit_complexity_encoding_3 _ _
      _ ≤ _ := add_le_add l1 r1
      _ = dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h i * (n * (card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ)) := by unfold Frame.ρ; ring
      _ ≤ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + 1) * (n * (card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ)) :=
          mul_le_mul_of_nonneg_right (dual_pair_condition_orthogonal_partial_sums_bilinear_forms.frame_rho_monotone_circuit_complexity_encoding_3 h (Nat.le_succ i)) h3
      _ = _ := by ring
  · rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℚ) ^ h + 2 ^ h := add_le_add (choice_q_H_pi_bound x y) (r2 x y)
      _ = _ := by push_cast; ring
  · have : contract_with_phi L Φ x y = contract_with_phi L Φ' x y + contract_with_phi L schmidt_subspace_conditions x y + contract_with_phi L polynomial_approximation_and_separation x y := by
      simp only [contract_with_phi, e, mul_add, sum_add_distrib]
    dsimp only
    rw [flat_height_constant hF (hL.preserves_circuit_complexity_encoding le_rfl (fun z a b => (he z a b).1) x y), this]
    simp only [phi_from_scaled, evaluation_additive_circuit_complexity_encoding, Matrix.add_apply, Matrix.of_apply, add_assoc]
    exact approx_mod_integer.norm_self_le (by positivity) _
lemma derivative_region {A : Type} [Fintype A] {m : ℕ} (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    valuation_and_derivative_properties)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, support_in_range 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (M z a b y) ≤ 2 ^ m) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L hL
  have e : (k : ℝ) * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k) * n * card (T' × T) / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ =
      k * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k) * (card T' * n) * card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [e]
  exact (H _ _ _ _ (hL.derivative_region r he hn)).congr (fun x y => by rw [compose_linear_combination_expand r Φ])
    fun x y => by rw [compose_linear_combination_expand r Φ']
lemma transport_by_equiv (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (e : T' ≃ T) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  have hL' : low_rank_decomposition_circuit_complexity_encoding_3 dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i c n fun xl neg_twice_imag_part z a b => L xl neg_twice_imag_part z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.bounded_complexity_in_range _ _ _ _ _, fun xl neg_twice_imag_part => Eq.trans_le (sum_congr rfl fun z _ => (sum_congr
        rfl fun a _ =>
      e.symm.sum_comp fun b => norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L xl neg_twice_imag_part z (e.symm a) b)).trans
      (e.symm.sum_comp fun a => ∑ b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L xl neg_twice_imag_part z a b))) (hL.norm xl neg_twice_imag_part),
      hL.left.comp (fun p : doubly_stoch_matrix_field × T => (p.1, e.symm p.2)) fun q : ratio_polynomial_range_property × Z × T => (q.1, q.2.1, e.symm
          q.2.2),
      hL.right.comp (fun p : doubly_stoch_matrix_field × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : ratio_polynomial_range_property × T => (q.1,
          e.symm q.2)⟩
  rw [Fintype.card_congr e]
  refine (H _ _ n _ hL').congr (fun x y => ?_) fun x y => ?_ <;> simp only [contract_with_phi] <;> congr 1 <;>
    exact sum_congr rfl fun z _ => Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
        by simp
end approximation_property_circuit_complexity_encoding

def span_single {Γ type_e O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype type_e] {B : ℕ} (e : Fin B → (type_e ≃ O × T))
    (Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties) (Lr : Γ → ratio_polynomial_range_property → type_e → valuation_and_derivative_properties) (number_field_discriminant_height_bounds : Fin B → Γ × O × O → T → T → valuation_and_derivative_properties) (xl : doubly_stoch_matrix_field)
        (neg_twice_imag_part : ratio_polynomial_range_property) : valuation_and_derivative_properties :=
  ∑ γ, ∑ sg : Fin (B + 1) → type_e, Ll γ xl (sg 0) * Lr γ neg_twice_imag_part (sg (.last B)) *
    ∏ c, number_field_discriminant_height_bounds c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ type_e O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype type_e] [Fintype O] [Fintype T]
private def div_nat_map (e : type_e ≃ O × T) (C : Γ × O × O → T → T → valuation_and_derivative_properties) (γ : Γ) (s s' : type_e) : valuation_and_derivative_properties :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def edge_kernel_def (e : type_e ≃ O × T) (Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties) (R : Γ → ratio_polynomial_range_property → type_e → valuation_and_derivative_properties) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part :
    ratio_polynomial_range_property)
    (z : Γ × O × O) (a b : T) : valuation_and_derivative_properties := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 neg_twice_imag_part (e.symm (z.2.2, b))

private lemma reindex_via_equiv {K : Type} [AddCommMonoid K] (e : type_e ≃ O × T) (G : Γ → type_e → type_e → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s
        s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private lemma edge_kernel_sum_decomp (e : type_e ≃ O × T) (Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties) (R : Γ → ratio_polynomial_range_property → type_e → valuation_and_derivative_properties)
    (C : Γ × O × O → T → T → valuation_and_derivative_properties) (xl neg_twice_imag_part) :
    contract_with_phi (edge_kernel_def e Ll R) C xl neg_twice_imag_part = ∑ γ, ∑ s', (∑ s, Ll γ xl s * div_nat_map e C γ s s') * R γ neg_twice_imag_part s' := by
  have := reindex_via_equiv e fun γ s s' => Ll γ xl s * R γ neg_twice_imag_part s' * div_nat_map e C γ s s'
  simp only [div_nat_map, Equiv.apply_symm_apply, Prod.mk.eta] at this
  simp only [contract_with_phi, edge_kernel_def, div_nat_map, sum_mul]
  rw [this]
  exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by ring)

private lemma edge_kernel_norm_bound {D i g a b : ℕ} (e : type_e ≃ O × T) {Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties} {R : Γ → ratio_polynomial_range_property → type_e →
    valuation_and_derivative_properties}
    (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (R γ x s)) (n1 : ∀ γ x s, norm_from_origin D (Ll γ x
        s) ≤ 2 ^ a)
    (composite_ceil : ∀ γ x s, norm_from_origin D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card type_e ≤ 2 ^ g) :
    low_rank_decomposition_circuit_complexity_encoding_3 D i (g + g + g + (a + b)) (card (Γ × O)) (edge_kernel_def e Ll R) := by
  refine ⟨fun _ _ z _ _ => (e1 _ _ _).mul (e2 _ _ _), fun xl neg_twice_imag_part => ?_,
    tensor_rank.index (fun (j : Γ × O) (p : doubly_stoch_matrix_field × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
      (fun q : ratio_polynomial_range_property × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1,
          q.2.1.2.1),
    (tensor_rank.index (fun (j : Γ × O) (q : ratio_polynomial_range_property × T) => R j.1 q.1 (e.symm (j.2, q.2)))
      (fun p : doubly_stoch_matrix_field × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
      fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _⟩
  refine (reindex_via_equiv e fun γ s s' => norm_from_origin D (Ll γ xl s * R γ neg_twice_imag_part s')).trans_le ?_
  have := cardinality_weighted_sum_bound (D := D) (f := fun p : Γ × type_e × type_e => Ll p.1 xl p.2.1 * R p.1 neg_twice_imag_part p.2.2)
    (g := g + g + g) (m := a + b) (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact (Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS)).trans_eq (by ring))
    fun p => mul_valuation_add (n1 _ _ _) (composite_ceil _ _ _)
  simpa only [Fintype.sum_prod_type] using this

private lemma path_integral_inequality_private {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] {B h i k c l m g : ℕ} (e : Fin B →
    (type_e ≃ O × T))
    (Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties) (Lr : Γ → ratio_polynomial_range_property → type_e → valuation_and_derivative_properties) (number_field_discriminant_height_bounds h_idempotent_2 : Fin B → Γ × O × O → T → T → valuation_and_derivative_properties)
    (H : ∀ j, approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h (i + j.1 * k) k c (number_field_discriminant_height_bounds j) (h_idempotent_2 j))
    (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (Lr γ x s)) (eval_rename_sum_inr_eq_aeval_map : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds
        j z a b))
    (bounded_rational_projection_from_linear_map : ∀ j z a b, support_in_range 0 (i + (j.1 + 1) * k) (h_idempotent_2 j z a b))
    (n1 : ∀ γ x s, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (Ll γ x s) ≤ 2 ^ l) (composite_ceil : ∀ γ x s, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (square_cubic_bound : ∀ j z a b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (h_idempotent_2 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card type_e ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    corner_distance_structure dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s h (B * k) (B * k * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + B * k) * card Γ * card type_e / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ)
      (fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => div_nat_map (e j) (number_field_discriminant_height_bounds j) γ) (Lr γ
          neg_twice_imag_part) s))
      fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => div_nat_map (e j) (h_idempotent_2 j) γ) (Lr γ neg_twice_imag_part) s) := by
  induction B generalizing i l Ll with
  | zero => exact corner_distance_structure.of_equality (by simp) fun _ _ => by simp [iterated_matrix_product]
  | succ B ih =>
    have hsg : card type_e = card O * card T := by rw [Fintype.card_congr (e 0), Fintype.card_prod]
    have h_bounded_projection : ∀ z a b, support_in_range 0 (i + k) (h_idempotent_2 0 z a b) := by simpa using bounded_rational_projection_from_linear_map 0
    have h0 := H 0 _ _ _ _ ((edge_kernel_norm_bound (e 0) (R := fun γ x => iterated_matrix_product (fun j => div_nat_map (e j.succ) (number_field_discriminant_height_bounds
        j.succ) γ) (Lr γ x))
      e1 (fun γ x s => iterated_product_interval_preservation (fun j _ _ => eval_rename_sum_inr_eq_aeval_map _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => transfer_operator_coefficient_bound hS (fun j _ _ => degree_triple _ _ _ _) (composite_ceil γ x) s) hΓ hS).mono (Nat.le_add_right
          _ _)
      (by rw [add_one_mul] at hc; linarith))
    simp only [Fin.val_zero, zero_mul, add_zero] at h0
    have h1 := h0.congr (fun x y => by simp only [edge_kernel_sum_decomp, transfer_operator_reindexing])
      (A' := fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => div_nat_map (e j) (number_field_discriminant_height_bounds j) γ)
          (Lr γ neg_twice_imag_part) s))
      (B' := fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (i + k) (∑ γ, ∑ s', (∑ s, Ll γ xl s * div_nat_map (e 0) (h_idempotent_2 0) γ s s')
          *
        iterated_matrix_product (fun j => div_nat_map (e j.succ) (number_field_discriminant_height_bounds j.succ) γ) (Lr γ neg_twice_imag_part) s')) fun x y =>
            by simp only [edge_kernel_sum_decomp]
    have ih' := ih (i := i + k) (l := g + l + m) (e := fun j => e j.succ) (number_field_discriminant_height_bounds := fun j => number_field_discriminant_height_bounds j.succ)
      (h_idempotent_2 := fun j => h_idempotent_2 j.succ) (Ll := fun γ x s' => ∑ s, Ll γ x s * div_nat_map (e 0) (h_idempotent_2 0) γ s s')
      (fun j => by
        have := H j.succ
        rwa [Fin.val_succ, show i + (j.1 + 1) * k = i + k + j.1 * k by ring] at this)
      (fun γ x s' => support_in_range.marginalize fun s _ => ((e1 γ x s).mono le_rfl (Nat.le_add_right i k)).mul (h_bounded_projection _ _
          _))
      (fun γ x s => (e2 γ x s).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => (eval_rename_sum_inr_eq_aeval_map j.succ z a b).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => by
        have := bounded_rational_projection_from_linear_map j.succ z a b
        rwa [Fin.val_succ, show i + (j.1 + 1 + 1) * k = i + k + (j.1 + 1) * k by ring] at this)
      (fun γ x s' => (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((cardinality_weighted_sum_bound hS fun s =>
        mul_valuation_add (n1 γ x s) (square_cubic_bound 0 _ _ _)).trans_eq (by rw [add_assoc])))
      (fun j => degree_triple j.succ) (fun j => square_cubic_bound j.succ) (by rw [add_one_mul] at hc; linarith)
    rw [show i + (B + 1) * k = i + k + B * k by ring, show (B + 1) * k = k + B * k by ring]
    have hρ := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.frame_rho_monotone_circuit_complexity_encoding_3 h (Nat.le_add_right (i + k) (B * k))
    have hY : (k : ℝ) * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k) * ↑(card (Γ × O)) * card T / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ ≤
        k * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k + B * k) * card Γ * card type_e / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ :=
      calc _ = (k * (card Γ * card type_e) / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ : ℝ) * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k) := by
            rw [Fintype.card_prod, hsg]; push_cast; ring
        _ ≤ (k * (card Γ * card type_e) / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ : ℝ) * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + k + B * k) := by gcongr
        _ = _ := by ring
    refine ((h1.trans ih').congr (fun _ _ => rfl) fun x y => by simp only [transfer_operator_reindexing]).mono
      ((add_le_add hY le_rfl).trans_eq ?_)
    push_cast
    ring
end

theorem path_integral_inequality {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {Γ type_e O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype type_e] [Fintype O] [Fintype
    T] [Fintype doubly_stoch_matrix_field]
    [Fintype ratio_polynomial_range_property] {B h i k c m g : ℕ} (e : Fin B → (type_e ≃ O × T)) (Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties) (Lr : Γ → ratio_polynomial_range_property
        → type_e → valuation_and_derivative_properties)
    (number_field_discriminant_height_bounds h_idempotent_2 : Fin B → Γ × O × O → T → T → valuation_and_derivative_properties) (H : ∀ j, approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h (i + j.1 * k) k c (number_field_discriminant_height_bounds j) (h_idempotent_2 j))
    (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (Lr γ x s)) (eval_rename_sum_inr_eq_aeval_map : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds
        j z a b))
    (bounded_rational_projection_from_linear_map : ∀ j z a b, support_in_range 0 (i + (j.1 + 1) * k) (h_idempotent_2 j z a b))
    (n1 : ∀ γ x s, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (Ll γ x s) ≤ 2 ^ m) (composite_ceil : ∀ γ x s, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (square_cubic_bound : ∀ j z a b, norm_from_origin dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (h_idempotent_2 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card type_e ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    corner_distance_structure dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s h (B * k) (B * k * dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h (i + B * k) * card Γ * card type_e / 2 ^ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ)
      (fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H i (span_single e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part))
      fun xl neg_twice_imag_part => phi_from_scaled dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (i + B * k) (span_single e Ll Lr h_idempotent_2 xl neg_twice_imag_part) := by
  refine (path_integral_inequality_private e Ll Lr number_field_discriminant_height_bounds h_idempotent_2 H e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map n1 composite_ceil degree_triple square_cubic_bound hΓ hS
    (le_trans (by rw [add_mul]; omega) hc)).congr (fun x y => ?_) fun x y => ?_ <;>
    simp only [span_single, ← path_sum_equals_transfer_operator, div_nat_map]

def min_as_double_indicator_sum {R : Type} [Fintype R] (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | approximation_step_frobenius_approximation_convergence r = some j ∧ κ r = 1}

structure approx_params where
  dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def constraint_satisfaction_property (p : approx_params) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → valuation_and_derivative_properties) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → valuation_and_derivative_properties) : Prop :=
  (∀ r j, approximation_step_frobenius_approximation_convergence r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → valuation_and_derivative_properties, (∀ x, support_in_range 0 p.i₀ (L x)) →
    ∑ x, norm_from_origin p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (L x) ≤ 2 ^ p.c →
    approx_mod_integer (2 * k / 2 ^ p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (phi_from_scaled p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (phi_from_scaled p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace constraint_satisfaction_property
variable {p : approx_params} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → valuation_and_derivative_properties}
  {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {V : (R → F) → X → valuation_and_derivative_properties}
lemma norm_self_le (f : X → valuation_and_derivative_properties) : constraint_satisfaction_property p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simpa [min_as_double_indicator_sum, of_submodule] using approx_mod_integer.norm_self_le le_rfl (phi_from_scaled p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
lemma entropy_weight (H : constraint_satisfaction_property p k f approximation_step_frobenius_approximation_convergence V) (hF : p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, support_in_range 0 (p.i₀ +
    k) (V κ x)) :
    constraint_satisfaction_property p (k + 1) f approximation_step_frobenius_approximation_convergence V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨period_matrix_col0, geodesic_triangle_bound, weight_vector_root_height_bounds_3_3⟩ := hF.weight_formula_mid_range (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, partial_sum_stabilizes period_matrix_col0 ?_ (geodesic_triangle_bound.trans weight_vector_root_height_bounds_3_3)]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  · exact support_in_range.marginalize fun x _ => ((hL x).mono le_rfl (Nat.le_add_right _ _)).mul
      (support_in_range.marginalize fun κ _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (support_in_range.prod_finite fun q _ => he _ _))
private lemma sum_elim_decomposition_inductive_data_structure {U B : Type} [Fintype U] [Fintype B] (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    min_as_double_indicator_sum (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 :=
                                  by
  rcases j with ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩
  simp only [min_as_double_indicator_sum, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
  congr 1
  by_cases h : aeval_ring_hom_transcendence_composite_result = n
  · subst h; simp [ite_and, -sum_boole]
  · simp [h, Ne.symm h]
private lemma constraint_sum_equiv {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, min_as_double_indicator_sum (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤
        σ) ↔
      (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have h0 : ∀ q c, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (fun r => ω q (.inl r)) (n, c) = 0 := fun q c =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have hc : ∀ c, ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} = #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) =
      1} :=
    fun c => by simp only [card_filter, Fintype.sum_prod_type]
  simp only [sum_elim_decomposition_inductive_data_structure, sum_add_distrib]
  constructor
  · intro H'
    refine ⟨fun j => le_self_add.trans (H' j), fun c => ?_⟩
    simpa [h0, hc] using H' (n, c)
  · rintro ⟨h1, h2⟩ ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩
    by_cases hj : aeval_ring_hom_transcendence_composite_result = n
    · subst hj; simpa [h0, hc] using h2 j_cusp_form_discriminant_decay
    · simpa [hj] using h1 (aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay)
theorem nat_cast_shift (H : constraint_satisfaction_property p k f approximation_step_frobenius_approximation_convergence V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    parameter_tuple_circuit_complexity_encoding}
    (hF : p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → valuation_and_derivative_properties) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → optional_bool → valuation_and_derivative_properties) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → valuation_and_derivative_properties)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, of_submodule (I κ x a u))
    (hM : ∀ κ x a, support_in_range 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, norm_from_origin p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, smoothness_data_structure p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, of_submodule (∀ c, b (.inl c) = of_submodule (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ p.h) (ht : t.parameter_constraints_modular_lift_approximations p.h
        (p.Q * u) p.σ) :
    constraint_satisfaction_property p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨fun r j hr => ?_, fun Q _ hQ L hL struct_factor_bound_def => ?_⟩
  · rcases r with r | ⟨u, c | b⟩ <;> simp at hr
    · exact (H.1 r j hr).imp_right Nat.lt_succ_of_lt
    · subst hr; simp
  obtain ⟨period_matrix_col0, geodesic_triangle_bound, weight_vector_root_height_bounds_3_3⟩ := hF.weight_formula_mid_range (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  have hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → j.1 < p.i₀ + k := fun r j h => (H.1 r j h).2
  have hS : ∀ (x : Q → X) (κ : Q → R → F) (α : Q → A),
      ∑ st : Q × U → optional_bool, of_submodule (bounded_fiber_count_circuit_complexity_encoding p.σ st) * ∏ v, g (κ v.1) (x v.1) (α v.1) v.2 (st v) =
        ∑ β : Q × U → Bool ⊕ B → F, of_submodule (∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
          ∏ v, g' (κ v.1) (x v.1) (α v.1) v.2 (β v) := fun x κ α =>
    sum_reindex_with_sum_type p.σ _ _ (fun v s => hg' _ _ _ _ s) fun v b => hz _ _ _ _ b
  have hO : ∀ x : Q → X, ∑ ω : Q → R ⊕ U × (Bool ⊕ B) → F,
      of_submodule (∀ j, ∑ q, min_as_double_indicator_sum (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ =>
                   none) (ω q) j
        ≤ p.σ) * ∏ q, ∑ a, M (fun r => ω q (.inl r)) (x q) a *
          ∏ u, g' (fun r => ω q (.inl r)) (x q) a u (fun b => ω q (.inr (u, b))) =
      ∑ κ : Q → R → F, ∑ β : Q × U → Bool ⊕ B → F, of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ p.σ) * of_submodule (∀ c,
          #{v : Q × U | β v (.inl c) = 1} ≤ p.σ) *
        ∑ α : Q → A, ∏ q, (M (κ q) (x q) (α q) * ∏ u, g' (κ q) (x q) (α q) u (β (q, u))) := fun x =>
            by
    rw [← sum_split_sum_type_circuit_complexity_encoding_3]
    refine sum_congr rfl fun ω _ => ?_
    rw [constraint_sum_equiv hl, ← prop_to_field_indicator_mul, ← sum_prod_distrib_finite]
  refine (approx_mod_integer.trans (ε' := 2 / 2 ^ p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (H.2 Q hQ L hL struct_factor_bound_def) ?_).mono (le_of_eq
      (by push_cast; ring))
  convert iterative_approximation_step_circuit_complexity_encoding (D := p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D) (H := p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H) (s := p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s) (σ := p.σ) (u := p.Q * u) (c := p.c + p.Q
      * m)
      (p := t) (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * (of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (y.2.1 q)
          j ≤ p.σ) *
        ∏ q, M (y.2.1 q) (y.1 q) (y.2.2 q)))
      (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
      (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) period_matrix_col0 geodesic_triangle_bound weight_vector_root_height_bounds_3_3
      (fun y => ((hL y.1).mono le_rfl (Nat.le_add_right _ _)).mul
        ((is_sign_type_value.of_submodule _).bounded_complexity_in_range.mul (support_in_range.prod_finite fun q _ => hM _ _ _)))
      (by
        rw [Fintype.sum_prod_type]
        dsimp only
        refine double_sum_product_bound_circuit_complexity_encoding_3 (L := L) (M := fun x (z : (Q → R → F) × (Q → A)) =>
          of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (z.1 q) j ≤ p.σ) * ∏ q, M (z.1 q) (x q) (z.2 q)) struct_factor_bound_def fun x => ?_
        refine (sum_le_sum fun z _ => ?_).trans (pair_function_product_bound (M := fun q κ a => M κ (x q) a) hQ
            fun q => hn (x q))
        exact norm_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 _ _) (unit_norm_leq_one _)).trans
            (norm_finset_prod_le_circuit_complexity_encoding _ _)))
      (fun y v => hg _ _ _ _) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht using 2
  · simp only [hV, ← sum_prod_distrib_finite, prod_mul_distrib, mul_sum, Fintype.sum_prod_type,
      Fintype.prod_prod_type,
      mul_assoc]
  · simp only [Fintype.sum_prod_type, hS, hO, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun κ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_prod_type]
    ring
theorem rw (H : constraint_satisfaction_property p k f approximation_step_frobenius_approximation_convergence V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → valuation_and_derivative_properties) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, support_in_range 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, norm_from_origin p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    approximation_property_circuit_complexity_encoding p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, of_submodule (∀ j, ∑ q, min_as_double_indicator_sum approximation_step_frobenius_approximation_convergence (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n good_point_analytic_differentiability hC
  refine corner_distance_structure.of_pointwise_bound (hC.product_nonneg p.dual_pair_condition_orthogonal_partial_sums_bilinear_forms h _ k) fun x y => ?_
  have := H.2 Q hQ (pushforward_sum (fun q : (Z × T × T) × Y => good_point_analytic_differentiability x y q.1.1 q.1.2.1 q.1.2.2 * M q.1.1
      q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (preserved_under_comap_circuit_complexity_encoding (fun q => (hC.bounded_complexity_in_range _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_bound_via_reindexing_circuit_complexity_encoding _ _).trans ((hC.linear_combination_product_norm_bound hn x y).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_comap_eq_sum_pushforward, sum_comap_eq_sum_pushforward] at this
  rwa [linear_combination_of_product, linear_combination_of_product]
end constraint_satisfaction_property

end
end entropy_decomposition_determinant.circuit_complexity_encoding
