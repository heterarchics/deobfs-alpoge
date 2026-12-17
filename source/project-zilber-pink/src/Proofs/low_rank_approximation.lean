module

public import Proofs.boolean_approximation
import Proofs.transfer_operator_bounds_2
import Proofs.indicator_sum_reindex

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (period_domain_seminorm_axiom_bundle : Frame) (h i : ℕ) : ℝ := 2 * (2 * (period_domain_seminorm_axiom_bundle.D * h) + 1) ^ i

section
variable {Z T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype T]
structure bound_predicate (D i c : ℕ) (n : ℝ) (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → p_adic_condition) : Prop where
  term_soudpy : ∀ xl neg_twice_imag_part z drop_prefix_x tr, central_idempotent_structure 0 i (L xl neg_twice_imag_part z drop_prefix_x tr)
  norm : ∀ xl neg_twice_imag_part, ∑ z, ∑ drop_prefix_x, ∑ tr, p_adic_norm_formula D (L xl neg_twice_imag_part z drop_prefix_x tr) ≤ 2 ^ c
  left : tensor_rank n fun (p : doubly_stoch_matrix_field × T) (q : ratio_polynomial_range_property × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : tensor_rank n fun (p : doubly_stoch_matrix_field × Z × T) (q : ratio_polynomial_range_property × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def contract_with_phi (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → p_adic_condition) (Φ : Z → T → T → p_adic_condition) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) : p_adic_condition :=
  ∑ z, ∑ drop_prefix_x, ∑ tr, L xl neg_twice_imag_part z drop_prefix_x tr * Φ z drop_prefix_x tr
end

def witt_congruence_pair {doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype ratio_polynomial_range_property] (s h k : ℕ) (r : ℝ) (A B : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ) : Prop :=
  ∃ data_structure_height_bounds_and_theta_series_approximation : Matrix doubly_stoch_matrix_field ratio_polynomial_range_property ℚ, (data_structure_height_bounds_and_theta_series_approximation.rank : ℝ) ≤ r ∧ (∀ x y, |data_structure_height_bounds_and_theta_series_approximation x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, approx_mod_integer (2 * k / 2 ^ s) (A x y) (B x y + data_structure_height_bounds_and_theta_series_approximation x y)

namespace witt_congruence_pair
variable {doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype ratio_polynomial_range_property] {s h k k' : ℕ} {r r' : ℝ} {A B C : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ}
lemma mono (H : witt_congruence_pair s h k r A B) (e : r ≤ r') : witt_congruence_pair s h k r' A B := by
  obtain ⟨data_structure_height_bounds_and_theta_series_approximation, h1, h2, h3⟩ := H
  exact ⟨data_structure_height_bounds_and_theta_series_approximation, h1.trans e, h2, h3⟩
lemma of_pointwise_bound (hr : 0 ≤ r) (H : ∀ x y, approx_mod_integer (2 * k / 2 ^ s) (A x y) (B x y)) : witt_congruence_pair s h k r A B :=
    by
  exact ⟨0, by simpa using hr, fun _ _ => by rw [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_equality (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : witt_congruence_pair s h k r A B := by
  exact of_pointwise_bound hr fun x y => by rw [H]; exact approx_mod_integer.identity_2 (by positivity) _
lemma congr {A' B' : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ} (H : witt_congruence_pair s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    witt_congruence_pair s h k r A' B' := by
  obtain ⟨data_structure_height_bounds_and_theta_series_approximation, h1, h2, h3⟩ := H
  exact ⟨data_structure_height_bounds_and_theta_series_approximation, h1, h2, fun x y => by rw [e, e']; exact h3 x y⟩
lemma trans (H : witt_congruence_pair s h k r A B) (H' : witt_congruence_pair s h k' r' B C) : witt_congruence_pair s h (k + k') (r + r') A C := by
  obtain ⟨D1, r1, bound_iterated, c1⟩ := H
  obtain ⟨D2, r2, k_leq_R_bound, c2⟩ := H'
  refine ⟨D1 + D2, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (matrix_rank_subadditivity_circuit_complexity_encoding_3 D1 D2)).trans (by push_cast; exact add_le_add r1 r2)
  · rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := bound_iterated x y
    have := k_leq_R_bound x y
    push_cast
    linarith
  · convert (c1 x y).trans ((c2 x y).approx_add_shift (D1 x y)) using 1
    all_goals first | (rw [Matrix.add_apply]; ring) | (push_cast; ring)
end witt_congruence_pair

lemma Frame.frame_rho_monotone_circuit_complexity_encoding_3 (period_domain_seminorm_axiom_bundle : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : period_domain_seminorm_axiom_bundle.ρ h i ≤ period_domain_seminorm_axiom_bundle.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

section
variable {Z T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T
    → T → p_adic_condition}
  {Φ : Z → T → T → p_adic_condition}
lemma bound_predicate.mono (H : bound_predicate D i c n L) (e : i ≤ i') (e' : c ≤ c') : bound_predicate D i' c' n L := by
  exact ⟨fun _ _ _ _ _ => (H.term_soudpy _ _ _ _ _).mono le_rfl e,
    fun xl neg_twice_imag_part => (H.norm xl neg_twice_imag_part).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma bound_predicate.s_nonneg (H : bound_predicate D i c n L) : 0 ≤ n := by
  exact H.left.s_nonneg
private lemma bound_predicate.product_nonneg (H : bound_predicate D i c n L) (period_domain_seminorm_axiom_bundle : Frame) (h j k : ℕ) :
    0 ≤ k * period_domain_seminorm_axiom_bundle.ρ h j * n * card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ := by
  have := H.s_nonneg
  unfold Frame.ρ
  positivity
lemma bound_predicate.preserves_circuit_complexity_encoding (H : bound_predicate D i c n L) (e : i ≤ i') (he : ∀ z a b, central_idempotent_structure 0 i' (Φ z a b)) (xl neg_twice_imag_part) :
    central_idempotent_structure 0 i' (contract_with_phi L Φ xl neg_twice_imag_part) := by
  unfold contract_with_phi
  exact central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun z _ => central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun a _ => central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun b _ => ((H.term_soudpy _ _ _ _ _).mono le_rfl e).mul
      (he z a b)
lemma bound_predicate.linear_combination_norm_bound_circuit_complexity_encoding (H : bound_predicate D i c n L) (hn : ∀ z a b, p_adic_norm_formula D (Φ z a b) ≤ 2 ^ m) (xl neg_twice_imag_part) :
    p_adic_norm_formula D (contract_with_phi L Φ xl neg_twice_imag_part) ≤ 2 ^ (c + m) := by
  unfold contract_with_phi
  refine ((norm_finset_sum_le_circuit_complexity_encoding _ _).trans (sum_le_sum fun z _ => (norm_finset_sum_le_circuit_complexity_encoding _ _).trans
    (sum_le_sum fun a _ => norm_finset_sum_le_circuit_complexity_encoding _ _))).trans ?_
  have := double_sum_product_bound_circuit_complexity_encoding_3 (D := D) (L := fun a : Z × T × T => L xl neg_twice_imag_part a.1 a.2.1 a.2.2)
    (M := fun a (_ : Unit) => Φ a.1 a.2.1 a.2.2)
    (by simpa only [Fintype.sum_prod_type] using H.norm xl neg_twice_imag_part) fun a => by simpa using hn _ _ _
  simpa [Fintype.sum_prod_type] using this
private lemma linear_combination_of_product {Y : Type} [Fintype Y] (M G : Z → T → T → Y → p_adic_condition) (xl neg_twice_imag_part) :
    contract_with_phi L (fun z a b => ∑ y, M z a b y * G z a b y) xl neg_twice_imag_part = ∑ q : (Z × T × T) × Y,
      L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 :=
          by
  simp only [contract_with_phi, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma bound_predicate.linear_combination_product_norm_bound {Y : Type} [Fintype Y] (H : bound_predicate D i c n L) {M : Z → T → T → Y → p_adic_condition}
    (hn : ∀ z a b, ∑ y, p_adic_norm_formula D (M z a b y) ≤ 2 ^ m) (xl neg_twice_imag_part) : ∑ q : (Z × T × T) × Y,
      p_adic_norm_formula D (L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact double_sum_product_bound_circuit_complexity_encoding_3 (L := fun a : Z × T × T => L xl neg_twice_imag_part a.1 a.2.1 a.2.2)
    (M := fun a y => M a.1 a.2.1 a.2.2 y) (by simpa only [Fintype.sum_prod_type] using H.norm xl neg_twice_imag_part)
    fun a => hn _ _ _
private lemma bound_predicate.linear_combination_left_smoothness {n' : ℝ} (H : bound_predicate D i c n L) (hl : tensor_rank n' fun a (q : Z × T) => Φ q.1 a q.2)
    :
    tensor_rank (n * n') (contract_with_phi L Φ) := by
  refine ((H.left.mul (hl.comp Prod.snd Prod.snd)).height_sum_le_bounded_arithmetic_instances_3).congr fun x y => ?_
  simp only [contract_with_phi, Fintype.sum_prod_type]
  exact sum_comm
private lemma bound_predicate.linear_combination_right_smoothness {n' : ℝ} (H : bound_predicate D i c n L) (hr : tensor_rank n' fun (q : Z × T) b => Φ q.1 q.2
    b) :
    tensor_rank (n * n') (contract_with_phi L Φ) := by
  refine ((H.right.mul (hr.comp Prod.snd Prod.snd)).height_sum_le_bounded_arithmetic_instances_3).congr fun x y => ?_
  simp only [contract_with_phi, Fintype.sum_prod_type]
private lemma bound_predicate.matrix_rank_and_entry_bound_circuit_complexity_encoding_3 [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : bound_predicate D i c n L) (hD
    : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, central_idempotent_structure 0 i (Φ z a b)) (hn : ∀ z a b, p_adic_norm_formula D (Φ z a b) ≤ 2 ^ m) (hc : c +
        m ≤ h)
    (hw : tensor_rank n' (contract_with_phi L Φ)) :
    ((Matrix.of fun x y => phi_from_scaled H i (contract_with_phi L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |phi_from_scaled H i (contract_with_phi L Φ x y)| ≤ 2 ^ h := by
  have term_soudpy := fun x y => hL.preserves_circuit_complexity_encoding le_rfl he x y
  have nb : ∀ x y, p_adic_norm_formula D (contract_with_phi L Φ x y) ≤ 2 ^ h := fun x y =>
    (hL.linear_combination_norm_bound_circuit_complexity_encoding hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => by exact_mod_cast (abs_partial_sum_bounded hi (term_soudpy x y)).trans (nb x y)⟩
  have := matrix_rank_bound_circuit_complexity_encoding_3 (partial_sum_bound_circuit_complexity_encoding H i) _ hw term_soudpy fun x y e he => s_limit_upper_bound hD (nb x y) he
  push_cast at this
  exact this
end

section
variable {Z Z' T T' A doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D
    i c m : ℕ}
  {n : ℝ} {L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z' → T' × T → T' × T → p_adic_condition} {M : Z' → T' → T' → A → p_adic_condition}
private def compose_linear_combination (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z' → T' × T → T' × T → p_adic_condition) (M : Z' → T' → T' → A → p_adic_condition)
    (r : Z' → T' → T' → A → Z) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) (z : Z) (a b : T) : p_adic_condition :=
  pushforward_sum (fun q : (Z' × T' × T') × A => L xl neg_twice_imag_part q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma compose_linear_combination_expand (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → p_adic_condition) (xl neg_twice_imag_part) :
    contract_with_phi L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl neg_twice_imag_part = contract_with_phi (compose_linear_combination L M
        r) Φ xl neg_twice_imag_part := by
  refine (linear_combination_of_product (L := L) (fun z a b y => M z a.1 b.1 y) (fun z a b y => Φ (r z a.1 b.1 y) a.2
      b.2)
    xl neg_twice_imag_part).trans ?_
  rw [curried_sum_reindex]
  conv_rhs => rw [contract_with_phi, triple_sum_commute]
  simp only [compose_linear_combination, sum_comap_eq_sum_pushforward]

private lemma bound_predicate.derivative_region (H : bound_predicate D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, central_idempotent_structure 0 i (M z a
    b y))
    (hn : ∀ z a b, ∑ y, p_adic_norm_formula D (M z a b y) ≤ 2 ^ m) : bound_predicate D i (c + m) (card T' * n) (compose_linear_combination L M r) :=
        by
  refine ⟨fun xl neg_twice_imag_part z a b => preserved_under_comap_circuit_complexity_encoding (fun q => (H.term_soudpy _ _ _ _ _).mul (he _ _ _ _)) _ _, fun xl neg_twice_imag_part =>
      ?_, ?_, ?_⟩
  · unfold compose_linear_combination
    rw [triple_sum_commute]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_bound_via_reindexing_circuit_complexity_encoding _ _).trans ?_
    have := H.linear_combination_product_norm_bound (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl neg_twice_imag_part
    rw [curried_sum_reindex] at this
    exact this
  · refine (tensor_rank.sum_finite_index fun t : T' => ((H.left.comp (fun x : doubly_stoch_matrix_field × T => (x.1, (t, x.2)))
      fun y : (ratio_polynomial_range_property × Z × T) × (Z' × T' × A) => (y.1.1, y.2.1, (y.2.2.1, y.1.2.2))).Z_mul_right
      fun y => M y.2.1 t y.2.2.1 y.2.2.2 * lift_equiv (y.1.2.1 = r y.2.1 t y.2.2.1
          y.2.2.2)).rank_partial_trace).congr
      fun x y => ?_
    simp only [compose_linear_combination, pushforward_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · refine (tensor_rank.sum_finite_index fun t : T' => ((H.right.swap.comp (fun y : ratio_polynomial_range_property × T => (y.1, (t, y.2)))
      fun x : (doubly_stoch_matrix_field × Z × T) × (Z' × T' × A) => (x.1.1, x.2.1, (x.2.2.1, x.1.2.2))).Z_mul_right
      fun x => M x.2.1 x.2.2.1 t x.2.2.2 * lift_equiv (x.1.2.1 = r x.2.1 x.2.2.1 t
          x.2.2.2)).rank_partial_trace.swap).congr
      fun x y => ?_
    simp only [compose_linear_combination, pushforward_sum, Fintype.sum_prod_type]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

def is_morphism_data (period_domain_seminorm_axiom_bundle : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → p_adic_condition) :
    Prop :=
  ∀ (doubly_stoch_matrix_field ratio_polynomial_range_property : Type) [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] (n : ℝ) (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → p_adic_condition), bound_predicate period_domain_seminorm_axiom_bundle.D i c n L
      →
    witt_congruence_pair period_domain_seminorm_axiom_bundle.s h k (k * period_domain_seminorm_axiom_bundle.ρ h (i + k) * n * card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ)
      (fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (contract_with_phi L Φ xl neg_twice_imag_part)) fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + k) (contract_with_phi L Φ' xl neg_twice_imag_part)

namespace is_morphism_data
variable {period_domain_seminorm_axiom_bundle : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' weight_data_hypothesis : Z → T → T → p_adic_condition}
lemma identity_2 (Φ : Z → T → T → p_adic_condition) : is_morphism_data period_domain_seminorm_axiom_bundle h i 0 c Φ Φ := by
  intro _ _ _ _ _ _ _
  exact witt_congruence_pair.of_equality (by simp) fun _ _ => rfl
lemma mono (H : is_morphism_data period_domain_seminorm_axiom_bundle h i k c Φ Φ') (e : c' ≤ c) : is_morphism_data period_domain_seminorm_axiom_bundle h i k c' Φ Φ' := by
  intro _ _ _ _ n L hL
  exact H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ ker_cod_restrict} (H : is_morphism_data period_domain_seminorm_axiom_bundle h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, ker_cod_restrict z a b
    = Φ' z a b) :
    is_morphism_data period_domain_seminorm_axiom_bundle h i k c Ψ ker_cod_restrict := by
  rwa [funext₃ e, funext₃ e']
lemma trans (H : is_morphism_data period_domain_seminorm_axiom_bundle h i k c Φ Φ') (H' : is_morphism_data period_domain_seminorm_axiom_bundle h (i + k) k' c Φ' weight_data_hypothesis) : is_morphism_data period_domain_seminorm_axiom_bundle h i (k + k') c Φ weight_data_hypothesis
    := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  have h1 := H doubly_stoch_matrix_field ratio_polynomial_range_property n L hL
  have h2 := H' doubly_stoch_matrix_field ratio_polynomial_range_property n L (hL.mono (Nat.le_add_right _ _) le_rfl)
  rw [← add_assoc]
  refine (h1.trans h2).mono ?_
  have := hL.s_nonneg
  have := period_domain_seminorm_axiom_bundle.frame_rho_monotone_circuit_complexity_encoding_3 h (Nat.le_add_right (i + k) k')
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
lemma entropy_weight {h'} (hF : period_domain_seminorm_axiom_bundle.Flat i (i + k) h') (he : ∀ z a b, central_idempotent_structure 0 i (Φ z a b)) : is_morphism_data period_domain_seminorm_axiom_bundle h i k c Φ Φ :=
    by
  intro _ _ _ _ n L hL
  exact witt_congruence_pair.of_equality (hL.product_nonneg period_domain_seminorm_axiom_bundle h _ k) fun x y => (flat_height_constant hF (hL.preserves_circuit_complexity_encoding le_rfl he x
      y)).symm
lemma mv_polynomial_eval {m h'} (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 1) h') (hE : ∀ z a b, equiv_modulo_i i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, central_idempotent_structure 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + period_domain_seminorm_axiom_bundle.s ≤ h') :
    is_morphism_data period_domain_seminorm_axiom_bundle h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  refine witt_congruence_pair.of_pointwise_bound (hL.product_nonneg period_domain_seminorm_axiom_bundle h _ 1) fun x y => ?_
  have e : equiv_modulo_i i (contract_with_phi L Φ' x y) (contract_with_phi L Φ x y) := by
    unfold contract_with_phi
    exact equiv_modulo_i.height_sum_le_bounded_arithmetic_instances_3 fun z _ => equiv_modulo_i.height_sum_le_bounded_arithmetic_instances_3 fun a _ => equiv_modulo_i.height_sum_le_bounded_arithmetic_instances_3 fun b _ => (equiv_modulo_i.identity_2 _).mul (hE z a b)
  have := e.phi_from_scaled (H := period_domain_seminorm_axiom_bundle.H) 1
  rw [one_mul, one_mul] at this
  rw [← this]
  refine (trunc (s := period_domain_seminorm_axiom_bundle.s) (hL.preserves_circuit_complexity_encoding (Nat.le_succ i) he x y) (hL.linear_combination_norm_bound_circuit_complexity_encoding hn x y) ?_).mono ?_
  · rw [hF.2.2 i le_rfl (Nat.lt_succ_self i)]; omega
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    norm_num
lemma three_term_max_bound {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → p_adic_condition) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → optional_bool → p_adic_condition)
    (hL : ∀ z a b y, central_idempotent_structure 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, principal_element_conditions period_domain_seminorm_axiom_bundle.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + period_domain_seminorm_axiom_bundle.s ≤ h') (hp : p.parameter_constraints_modular_lift_approximations h' u σ) :
    is_morphism_data period_domain_seminorm_axiom_bundle h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, lift_equiv (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → optional_bool, lift_equiv (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n good_point_structure_analytic_rigidity_jet_transfer hC
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := hF.weight_formula_mid_range le_rfl (Nat.lt_succ_self i)
  refine witt_congruence_pair.of_pointwise_bound (hC.product_nonneg period_domain_seminorm_axiom_bundle h _ 1) fun x y => ?_
  rw [linear_combination_of_product, linear_combination_of_product]
  exact (iterative_approximation_step_circuit_complexity_encoding (fun q : (Z × T × T) × Y => good_point_structure_analytic_rigidity_jet_transfer x y q.1.1 q.1.2.1 q.1.2.2 * L q.1.1 q.1.2.1 q.1.2.2
      q.2)
    (fun q => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2) w_of_EE_identity w_of_WEx_identity W_cubed_zero
    (fun q => (hC.term_soudpy _ _ _ _ _).mul (hL _ _ _ _)) (hC.linear_combination_product_norm_bound hn x y) (fun q => hg _ _ _ _) hU
        (by omega) hp).mono
    (by simp)
lemma drop {m : ℕ} {schmidt_subspace_conditions jacobian_criterion_structure : Z → T → T → p_adic_condition} (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + schmidt_subspace_conditions z a b + jacobian_criterion_structure z a b)
    (he : ∀ z a b, central_idempotent_structure 0 i (Φ' z a b) ∧ central_idempotent_structure 0 i (schmidt_subspace_conditions z a b) ∧ central_idempotent_structure 0 i (jacobian_criterion_structure z a b))
    (hn : ∀ z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (schmidt_subspace_conditions z a b) ≤ 2 ^ m ∧ p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (jacobian_criterion_structure z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : tensor_rank (card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ) fun a (q : Z × T) => schmidt_subspace_conditions q.1 a q.2)
    (hr : tensor_rank (card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ) fun (q : Z × T) b => jacobian_criterion_structure q.1 q.2 b) : is_morphism_data period_domain_seminorm_axiom_bundle h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  obtain ⟨l1, choice_q_H_pi_bound⟩ := hL.matrix_rank_and_entry_bound_circuit_complexity_encoding_3 period_domain_seminorm_axiom_bundle.D_positive hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1)
      hc
    (hL.linear_combination_left_smoothness hl)
  obtain ⟨r1, r2⟩ := hL.matrix_rank_and_entry_bound_circuit_complexity_encoding_3 period_domain_seminorm_axiom_bundle.D_positive hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2)
      hc
    (hL.linear_combination_right_smoothness hr)
  refine ⟨Matrix.of (fun x y => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (contract_with_phi L schmidt_subspace_conditions x y)) + Matrix.of fun x y => phi_from_scaled period_domain_seminorm_axiom_bundle.H i
      (contract_with_phi L jacobian_criterion_structure x y),
    ?_, fun x y => ?_, fun x y => ?_⟩
  · have h3 : 0 ≤ n * (card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ) := mul_nonneg hL.s_nonneg (by positivity)
    calc _ ≤ ((Matrix.of fun x y => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (contract_with_phi L schmidt_subspace_conditions x y)).rank : ℝ) +
          (Matrix.of fun x y => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (contract_with_phi L jacobian_criterion_structure x y)).rank := by
          exact_mod_cast matrix_rank_subadditivity_circuit_complexity_encoding_3 _ _
      _ ≤ _ := add_le_add l1 r1
      _ = period_domain_seminorm_axiom_bundle.ρ h i * (n * (card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ)) := by unfold Frame.ρ; ring
      _ ≤ period_domain_seminorm_axiom_bundle.ρ h (i + 1) * (n * (card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ)) :=
          mul_le_mul_of_nonneg_right (period_domain_seminorm_axiom_bundle.frame_rho_monotone_circuit_complexity_encoding_3 h (Nat.le_succ i)) h3
      _ = _ := by ring
  · rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℚ) ^ h + 2 ^ h := add_le_add (choice_q_H_pi_bound x y) (r2 x y)
      _ = _ := by push_cast; ring
  · have : contract_with_phi L Φ x y = contract_with_phi L Φ' x y + contract_with_phi L schmidt_subspace_conditions x y + contract_with_phi L jacobian_criterion_structure x y := by
      simp only [contract_with_phi, e, mul_add, sum_add_distrib]
    dsimp only
    rw [flat_height_constant hF (hL.preserves_circuit_complexity_encoding le_rfl (fun z a b => (he z a b).1) x y), this]
    simp only [phi_from_scaled, evaluation_additive_circuit_complexity_encoding, Matrix.add_apply, Matrix.of_apply, add_assoc]
    exact approx_mod_integer.identity_2 (by positivity) _
lemma derivative_region {A : Type} [Fintype A] {m : ℕ} (H : is_morphism_data period_domain_seminorm_axiom_bundle h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    p_adic_condition)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, central_idempotent_structure 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (M z a b y) ≤ 2 ^ m) :
    is_morphism_data period_domain_seminorm_axiom_bundle h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L hL
  have e : (k : ℝ) * period_domain_seminorm_axiom_bundle.ρ h (i + k) * n * card (T' × T) / 2 ^ period_domain_seminorm_axiom_bundle.Δ =
      k * period_domain_seminorm_axiom_bundle.ρ h (i + k) * (card T' * n) * card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [e]
  exact (H _ _ _ _ (hL.derivative_region r he hn)).congr (fun x y => by rw [compose_linear_combination_expand r Φ])
    fun x y => by rw [compose_linear_combination_expand r Φ']
lemma transport_by_equiv (H : is_morphism_data period_domain_seminorm_axiom_bundle h i k c Φ Φ') (e : T' ≃ T) :
    is_morphism_data period_domain_seminorm_axiom_bundle h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  have hL' : bound_predicate period_domain_seminorm_axiom_bundle.D i c n fun xl neg_twice_imag_part z a b => L xl neg_twice_imag_part z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.term_soudpy _ _ _ _ _, fun xl neg_twice_imag_part => Eq.trans_le (sum_congr rfl fun z _ => (sum_congr
        rfl fun a _ =>
      e.symm.sum_comp fun b => p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (L xl neg_twice_imag_part z (e.symm a) b)).trans
      (e.symm.sum_comp fun a => ∑ b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (L xl neg_twice_imag_part z a b))) (hL.norm xl neg_twice_imag_part),
      hL.left.comp (fun p : doubly_stoch_matrix_field × T => (p.1, e.symm p.2)) fun q : ratio_polynomial_range_property × Z × T => (q.1, q.2.1, e.symm
          q.2.2),
      hL.right.comp (fun p : doubly_stoch_matrix_field × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : ratio_polynomial_range_property × T => (q.1,
          e.symm q.2)⟩
  rw [Fintype.card_congr e]
  refine (H _ _ n _ hL').congr (fun x y => ?_) fun x y => ?_ <;> simp only [contract_with_phi] <;> congr 1 <;>
    exact sum_congr rfl fun z _ => Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
        by simp
end is_morphism_data

def row_update_single {Γ pure_shimura_bounds_composite_structure O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype pure_shimura_bounds_composite_structure] {B : ℕ} (e : Fin B → (pure_shimura_bounds_composite_structure ≃ O × T))
    (Ll : Γ → doubly_stoch_matrix_field → pure_shimura_bounds_composite_structure → p_adic_condition) (Lr : Γ → ratio_polynomial_range_property → pure_shimura_bounds_composite_structure → p_adic_condition) (is_idempotent_adjoint_compatible : Fin B → Γ × O × O → T → T → p_adic_condition) (xl : doubly_stoch_matrix_field)
        (neg_twice_imag_part : ratio_polynomial_range_property) : p_adic_condition :=
  ∑ γ, ∑ sg : Fin (B + 1) → pure_shimura_bounds_composite_structure, Ll γ xl (sg 0) * Lr γ neg_twice_imag_part (sg (.last B)) *
    ∏ c, is_idempotent_adjoint_compatible c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ pure_shimura_bounds_composite_structure O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype pure_shimura_bounds_composite_structure] [Fintype O] [Fintype T]
private def div_nat_map (e : pure_shimura_bounds_composite_structure ≃ O × T) (C : Γ × O × O → T → T → p_adic_condition) (γ : Γ) (s s' : pure_shimura_bounds_composite_structure) : p_adic_condition :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def edge_kernel_def (e : pure_shimura_bounds_composite_structure ≃ O × T) (Ll : Γ → doubly_stoch_matrix_field → pure_shimura_bounds_composite_structure → p_adic_condition) (R : Γ → ratio_polynomial_range_property → pure_shimura_bounds_composite_structure → p_adic_condition) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part :
    ratio_polynomial_range_property)
    (z : Γ × O × O) (a b : T) : p_adic_condition := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 neg_twice_imag_part (e.symm (z.2.2, b))

private lemma reindex_via_equiv {K : Type} [AddCommMonoid K] (e : pure_shimura_bounds_composite_structure ≃ O × T) (G : Γ → pure_shimura_bounds_composite_structure → pure_shimura_bounds_composite_structure → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s
        s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private lemma edge_kernel_sum_decomp (e : pure_shimura_bounds_composite_structure ≃ O × T) (Ll : Γ → doubly_stoch_matrix_field → pure_shimura_bounds_composite_structure → p_adic_condition) (R : Γ → ratio_polynomial_range_property → pure_shimura_bounds_composite_structure → p_adic_condition)
    (C : Γ × O × O → T → T → p_adic_condition) (xl neg_twice_imag_part) :
    contract_with_phi (edge_kernel_def e Ll R) C xl neg_twice_imag_part = ∑ γ, ∑ s', (∑ s, Ll γ xl s * div_nat_map e C γ s s') * R γ neg_twice_imag_part s' := by
  have := reindex_via_equiv e fun γ s s' => Ll γ xl s * R γ neg_twice_imag_part s' * div_nat_map e C γ s s'
  simp only [div_nat_map, Equiv.apply_symm_apply, Prod.mk.eta] at this
  simp only [contract_with_phi, edge_kernel_def, div_nat_map, sum_mul]
  rw [this]
  exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by ring)

private lemma edge_kernel_norm_bound {D i g a b : ℕ} (e : pure_shimura_bounds_composite_structure ≃ O × T) {Ll : Γ → doubly_stoch_matrix_field → pure_shimura_bounds_composite_structure → p_adic_condition} {R : Γ → ratio_polynomial_range_property → pure_shimura_bounds_composite_structure →
    p_adic_condition}
    (e1 : ∀ γ x s, central_idempotent_structure 0 i (Ll γ x s)) (e2 : ∀ γ x s, central_idempotent_structure 0 i (R γ x s)) (n1 : ∀ γ x s, p_adic_norm_formula D (Ll γ x
        s) ≤ 2 ^ a)
    (shift_two : ∀ γ x s, p_adic_norm_formula D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card pure_shimura_bounds_composite_structure ≤ 2 ^ g) :
    bound_predicate D i (g + g + g + (a + b)) (card (Γ × O)) (edge_kernel_def e Ll R) := by
  refine ⟨fun _ _ z _ _ => (e1 _ _ _).mul (e2 _ _ _), fun xl neg_twice_imag_part => ?_,
    tensor_rank.index (fun (j : Γ × O) (p : doubly_stoch_matrix_field × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
      (fun q : ratio_polynomial_range_property × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1,
          q.2.1.2.1),
    (tensor_rank.index (fun (j : Γ × O) (q : ratio_polynomial_range_property × T) => R j.1 q.1 (e.symm (j.2, q.2)))
      (fun p : doubly_stoch_matrix_field × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
      fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _⟩
  refine (reindex_via_equiv e fun γ s s' => p_adic_norm_formula D (Ll γ xl s * R γ neg_twice_imag_part s')).trans_le ?_
  have := cardinality_weighted_sum_bound (D := D) (f := fun p : Γ × pure_shimura_bounds_composite_structure × pure_shimura_bounds_composite_structure => Ll p.1 xl p.2.1 * R p.1 neg_twice_imag_part p.2.2)
    (g := g + g + g) (m := a + b) (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact (Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS)).trans_eq (by ring))
    fun p => mul_valuation_add (n1 _ _ _) (shift_two _ _ _)
  simpa only [Fintype.sum_prod_type] using this

private lemma path_integral_inequality_private {period_domain_seminorm_axiom_bundle : Frame} [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] {B h i k c l m g : ℕ} (e : Fin B →
    (pure_shimura_bounds_composite_structure ≃ O × T))
    (Ll : Γ → doubly_stoch_matrix_field → pure_shimura_bounds_composite_structure → p_adic_condition) (Lr : Γ → ratio_polynomial_range_property → pure_shimura_bounds_composite_structure → p_adic_condition) (is_idempotent_adjoint_compatible h_idempotent_3 : Fin B → Γ × O × O → T → T → p_adic_condition)
    (H : ∀ j, is_morphism_data period_domain_seminorm_axiom_bundle h (i + j.1 * k) k c (is_idempotent_adjoint_compatible j) (h_idempotent_3 j))
    (e1 : ∀ γ x s, central_idempotent_structure 0 i (Ll γ x s)) (e2 : ∀ γ x s, central_idempotent_structure 0 i (Lr γ x s)) (g_inverse_lipschitz : ∀ j z a b, central_idempotent_structure 0 i (is_idempotent_adjoint_compatible
        j z a b))
    (eventually_property_c_at_top : ∀ j z a b, central_idempotent_structure 0 (i + (j.1 + 1) * k) (h_idempotent_3 j z a b))
    (n1 : ∀ γ x s, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (Ll γ x s) ≤ 2 ^ l) (shift_two : ∀ γ x s, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (is_idempotent_adjoint_compatible j z a b) ≤ 2 ^ m) (square_cubic_bound : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (h_idempotent_3 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card pure_shimura_bounds_composite_structure ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    witt_congruence_pair period_domain_seminorm_axiom_bundle.s h (B * k) (B * k * period_domain_seminorm_axiom_bundle.ρ h (i + B * k) * card Γ * card pure_shimura_bounds_composite_structure / 2 ^ period_domain_seminorm_axiom_bundle.Δ)
      (fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => div_nat_map (e j) (is_idempotent_adjoint_compatible j) γ) (Lr γ
          neg_twice_imag_part) s))
      fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => div_nat_map (e j) (h_idempotent_3 j) γ) (Lr γ neg_twice_imag_part) s) := by
  induction B generalizing i l Ll with
  | zero => exact witt_congruence_pair.of_equality (by simp) fun _ _ => by simp [iterated_matrix_product]
  | succ B ih =>
    have hsg : card pure_shimura_bounds_composite_structure = card O * card T := by rw [Fintype.card_congr (e 0), Fintype.card_prod]
    have h_bounded_projection : ∀ z a b, central_idempotent_structure 0 (i + k) (h_idempotent_3 0 z a b) := by simpa using eventually_property_c_at_top 0
    have h0 := H 0 _ _ _ _ ((edge_kernel_norm_bound (e 0) (R := fun γ x => iterated_matrix_product (fun j => div_nat_map (e j.succ) (is_idempotent_adjoint_compatible
        j.succ) γ) (Lr γ x))
      e1 (fun γ x s => iterated_product_interval_preservation (fun j _ _ => g_inverse_lipschitz _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => transfer_operator_coefficient_bound hS (fun j _ _ => degree_triple _ _ _ _) (shift_two γ x) s) hΓ hS).mono (Nat.le_add_right
          _ _)
      (by rw [add_one_mul] at hc; linarith))
    simp only [Fin.val_zero, zero_mul, add_zero] at h0
    have h1 := h0.congr (fun x y => by simp only [edge_kernel_sum_decomp, transfer_operator_reindexing])
      (A' := fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => div_nat_map (e j) (is_idempotent_adjoint_compatible j) γ)
          (Lr γ neg_twice_imag_part) s))
      (B' := fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + k) (∑ γ, ∑ s', (∑ s, Ll γ xl s * div_nat_map (e 0) (h_idempotent_3 0) γ s s')
          *
        iterated_matrix_product (fun j => div_nat_map (e j.succ) (is_idempotent_adjoint_compatible j.succ) γ) (Lr γ neg_twice_imag_part) s')) fun x y =>
            by simp only [edge_kernel_sum_decomp]
    have ih' := ih (i := i + k) (l := g + l + m) (e := fun j => e j.succ) (is_idempotent_adjoint_compatible := fun j => is_idempotent_adjoint_compatible j.succ)
      (h_idempotent_3 := fun j => h_idempotent_3 j.succ) (Ll := fun γ x s' => ∑ s, Ll γ x s * div_nat_map (e 0) (h_idempotent_3 0) γ s s')
      (fun j => by
        have := H j.succ
        rwa [Fin.val_succ, show i + (j.1 + 1) * k = i + k + j.1 * k by ring] at this)
      (fun γ x s' => central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun s _ => ((e1 γ x s).mono le_rfl (Nat.le_add_right i k)).mul (h_bounded_projection _ _
          _))
      (fun γ x s => (e2 γ x s).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => (g_inverse_lipschitz j.succ z a b).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => by
        have := eventually_property_c_at_top j.succ z a b
        rwa [Fin.val_succ, show i + (j.1 + 1 + 1) * k = i + k + (j.1 + 1) * k by ring] at this)
      (fun γ x s' => (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ((cardinality_weighted_sum_bound hS fun s =>
        mul_valuation_add (n1 γ x s) (square_cubic_bound 0 _ _ _)).trans_eq (by rw [add_assoc])))
      (fun j => degree_triple j.succ) (fun j => square_cubic_bound j.succ) (by rw [add_one_mul] at hc; linarith)
    rw [show i + (B + 1) * k = i + k + B * k by ring, show (B + 1) * k = k + B * k by ring]
    have hρ := period_domain_seminorm_axiom_bundle.frame_rho_monotone_circuit_complexity_encoding_3 h (Nat.le_add_right (i + k) (B * k))
    have hY : (k : ℝ) * period_domain_seminorm_axiom_bundle.ρ h (i + k) * ↑(card (Γ × O)) * card T / 2 ^ period_domain_seminorm_axiom_bundle.Δ ≤
        k * period_domain_seminorm_axiom_bundle.ρ h (i + k + B * k) * card Γ * card pure_shimura_bounds_composite_structure / 2 ^ period_domain_seminorm_axiom_bundle.Δ :=
      calc _ = (k * (card Γ * card pure_shimura_bounds_composite_structure) / 2 ^ period_domain_seminorm_axiom_bundle.Δ : ℝ) * period_domain_seminorm_axiom_bundle.ρ h (i + k) := by
            rw [Fintype.card_prod, hsg]; push_cast; ring
        _ ≤ (k * (card Γ * card pure_shimura_bounds_composite_structure) / 2 ^ period_domain_seminorm_axiom_bundle.Δ : ℝ) * period_domain_seminorm_axiom_bundle.ρ h (i + k + B * k) := by gcongr
        _ = _ := by ring
    refine ((h1.trans ih').congr (fun _ _ => rfl) fun x y => by simp only [transfer_operator_reindexing]).mono
      ((add_le_add hY le_rfl).trans_eq ?_)
    push_cast
    ring
end

theorem path_integral_inequality {period_domain_seminorm_axiom_bundle : Frame} {Γ pure_shimura_bounds_composite_structure O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype pure_shimura_bounds_composite_structure] [Fintype O] [Fintype
    T] [Fintype doubly_stoch_matrix_field]
    [Fintype ratio_polynomial_range_property] {B h i k c m g : ℕ} (e : Fin B → (pure_shimura_bounds_composite_structure ≃ O × T)) (Ll : Γ → doubly_stoch_matrix_field → pure_shimura_bounds_composite_structure → p_adic_condition) (Lr : Γ → ratio_polynomial_range_property
        → pure_shimura_bounds_composite_structure → p_adic_condition)
    (is_idempotent_adjoint_compatible h_idempotent_3 : Fin B → Γ × O × O → T → T → p_adic_condition) (H : ∀ j, is_morphism_data period_domain_seminorm_axiom_bundle h (i + j.1 * k) k c (is_idempotent_adjoint_compatible j) (h_idempotent_3 j))
    (e1 : ∀ γ x s, central_idempotent_structure 0 i (Ll γ x s)) (e2 : ∀ γ x s, central_idempotent_structure 0 i (Lr γ x s)) (g_inverse_lipschitz : ∀ j z a b, central_idempotent_structure 0 i (is_idempotent_adjoint_compatible
        j z a b))
    (eventually_property_c_at_top : ∀ j z a b, central_idempotent_structure 0 (i + (j.1 + 1) * k) (h_idempotent_3 j z a b))
    (n1 : ∀ γ x s, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (Ll γ x s) ≤ 2 ^ m) (shift_two : ∀ γ x s, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (is_idempotent_adjoint_compatible j z a b) ≤ 2 ^ m) (square_cubic_bound : ∀ j z a b, p_adic_norm_formula period_domain_seminorm_axiom_bundle.D (h_idempotent_3 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card pure_shimura_bounds_composite_structure ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    witt_congruence_pair period_domain_seminorm_axiom_bundle.s h (B * k) (B * k * period_domain_seminorm_axiom_bundle.ρ h (i + B * k) * card Γ * card pure_shimura_bounds_composite_structure / 2 ^ period_domain_seminorm_axiom_bundle.Δ)
      (fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H i (row_update_single e Ll Lr is_idempotent_adjoint_compatible xl neg_twice_imag_part))
      fun xl neg_twice_imag_part => phi_from_scaled period_domain_seminorm_axiom_bundle.H (i + B * k) (row_update_single e Ll Lr h_idempotent_3 xl neg_twice_imag_part) := by
  refine (path_integral_inequality_private e Ll Lr is_idempotent_adjoint_compatible h_idempotent_3 H e1 e2 g_inverse_lipschitz eventually_property_c_at_top n1 shift_two degree_triple square_cubic_bound hΓ hS
    (le_trans (by rw [add_mul]; omega) hc)).congr (fun x y => ?_) fun x y => ?_ <;>
    simp only [row_update_single, ← path_sum_equals_transfer_operator, div_nat_map]

def finsupp_of_tuple {R : Type} [Fintype R] (scaled_ker_projection : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | scaled_ker_projection r = some j ∧ κ r = 1}

structure approx_params where
  period_domain_seminorm_axiom_bundle : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def main_data_structure_sieve_bilinear_intersection_axioms_2 (p : approx_params) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → p_adic_condition) (scaled_ker_projection : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → p_adic_condition) : Prop :=
  (∀ r j, scaled_ker_projection r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → p_adic_condition, (∀ x, central_idempotent_structure 0 p.i₀ (L x)) →
    ∑ x, p_adic_norm_formula p.period_domain_seminorm_axiom_bundle.D (L x) ≤ 2 ^ p.c →
    approx_mod_integer (2 * k / 2 ^ p.period_domain_seminorm_axiom_bundle.s) (phi_from_scaled p.period_domain_seminorm_axiom_bundle.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (phi_from_scaled p.period_domain_seminorm_axiom_bundle.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace main_data_structure_sieve_bilinear_intersection_axioms_2
variable {p : approx_params} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → p_adic_condition}
  {scaled_ker_projection : R → Option (ℕ × Bool)} {V : (R → F) → X → p_adic_condition}
lemma identity_2 (f : X → p_adic_condition) : main_data_structure_sieve_bilinear_intersection_axioms_2 p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simpa [finsupp_of_tuple, lift_equiv] using approx_mod_integer.identity_2 le_rfl (phi_from_scaled p.period_domain_seminorm_axiom_bundle.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
lemma entropy_weight (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f scaled_ker_projection V) (hF : p.period_domain_seminorm_axiom_bundle.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, central_idempotent_structure 0 (p.i₀ +
    k) (V κ x)) :
    main_data_structure_sieve_bilinear_intersection_axioms_2 p (k + 1) f scaled_ker_projection V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := hF.weight_formula_mid_range (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, partial_sum_stabilizes w_of_EE_identity ?_ (w_of_WEx_identity.trans W_cubed_zero)]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  · exact central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right _ _)).mul
      (central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 fun κ _ => (is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun q _ => he _ _))
private lemma sum_elim_decomposition_inductive_data_structure {U B : Type} [Fintype U] [Fintype B] (scaled_ker_projection : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    finsupp_of_tuple (Sum.elim scaled_ker_projection fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      finsupp_of_tuple scaled_ker_projection (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 :=
                       by
  rcases j with ⟨delta_x_expansion_sum, delta_eq_difference⟩
  simp only [finsupp_of_tuple, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
  congr 1
  by_cases h : delta_x_expansion_sum = n
  · subst h; simp [ite_and, -sum_boole]
  · simp [h, Ne.symm h]
private lemma constraint_sum_equiv {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, scaled_ker_projection r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, finsupp_of_tuple (Sum.elim scaled_ker_projection fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤
        σ) ↔
      (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have h0 : ∀ q c, finsupp_of_tuple scaled_ker_projection (fun r => ω q (.inl r)) (n, c) = 0 := fun q c =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have hc : ∀ c, ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} = #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) =
      1} :=
    fun c => by simp only [card_filter, Fintype.sum_prod_type]
  simp only [sum_elim_decomposition_inductive_data_structure, sum_add_distrib]
  constructor
  · intro H'
    refine ⟨fun j => le_self_add.trans (H' j), fun c => ?_⟩
    simpa [h0, hc] using H' (n, c)
  · rintro ⟨h1, h2⟩ ⟨delta_x_expansion_sum, delta_eq_difference⟩
    by_cases hj : delta_x_expansion_sum = n
    · subst hj; simpa [h0, hc] using h2 delta_eq_difference
    · simpa [hj] using h1 (delta_x_expansion_sum, delta_eq_difference)
theorem approximate_function (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f scaled_ker_projection V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    parameter_tuple_circuit_complexity_encoding}
    (hF : p.period_domain_seminorm_axiom_bundle.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → p_adic_condition) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → optional_bool → p_adic_condition) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → p_adic_condition)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, lift_equiv (I κ x a u))
    (hM : ∀ κ x a, central_idempotent_structure 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, p_adic_norm_formula p.period_domain_seminorm_axiom_bundle.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, principal_element_conditions p.period_domain_seminorm_axiom_bundle.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, lift_equiv (∀ c, b (.inl c) = lift_equiv (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.period_domain_seminorm_axiom_bundle.s ≤ p.h) (ht : t.parameter_constraints_modular_lift_approximations p.h
        (p.Q * u) p.σ) :
    main_data_structure_sieve_bilinear_intersection_axioms_2 p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim scaled_ker_projection fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨fun r j hr => ?_, fun Q _ hQ L hL struct_factor_bound_def => ?_⟩
  · rcases r with r | ⟨u, c | b⟩ <;> simp at hr
    · exact (H.1 r j hr).imp_right Nat.lt_succ_of_lt
    · subst hr; simp
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := hF.weight_formula_mid_range (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  have hl : ∀ r j, scaled_ker_projection r = some j → j.1 < p.i₀ + k := fun r j h => (H.1 r j h).2
  have hS : ∀ (x : Q → X) (κ : Q → R → F) (α : Q → A),
      ∑ st : Q × U → optional_bool, lift_equiv (bounded_fiber_count_circuit_complexity_encoding p.σ st) * ∏ v, g (κ v.1) (x v.1) (α v.1) v.2 (st v) =
        ∑ β : Q × U → Bool ⊕ B → F, lift_equiv (∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
          ∏ v, g' (κ v.1) (x v.1) (α v.1) v.2 (β v) := fun x κ α =>
    sum_reindex_with_sum_type p.σ _ _ (fun v s => hg' _ _ _ _ s) fun v b => hz _ _ _ _ b
  have hO : ∀ x : Q → X, ∑ ω : Q → R ⊕ U × (Bool ⊕ B) → F,
      lift_equiv (∀ j, ∑ q, finsupp_of_tuple (Sum.elim scaled_ker_projection fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ =>
                 none) (ω q) j
        ≤ p.σ) * ∏ q, ∑ a, M (fun r => ω q (.inl r)) (x q) a *
          ∏ u, g' (fun r => ω q (.inl r)) (x q) a u (fun b => ω q (.inr (u, b))) =
      ∑ κ : Q → R → F, ∑ β : Q × U → Bool ⊕ B → F, lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (κ q) j ≤ p.σ) * lift_equiv (∀ c,
          #{v : Q × U | β v (.inl c) = 1} ≤ p.σ) *
        ∑ α : Q → A, ∏ q, (M (κ q) (x q) (α q) * ∏ u, g' (κ q) (x q) (α q) u (β (q, u))) := fun x =>
            by
    rw [← sum_split_sum_type_circuit_complexity_encoding_3]
    refine sum_congr rfl fun ω _ => ?_
    rw [constraint_sum_equiv hl, ← prop_to_field_indicator_mul, ← sum_prod_distrib_finite]
  refine (approx_mod_integer.trans (ε' := 2 / 2 ^ p.period_domain_seminorm_axiom_bundle.s) (H.2 Q hQ L hL struct_factor_bound_def) ?_).mono (le_of_eq
      (by push_cast; ring))
  convert iterative_approximation_step_circuit_complexity_encoding (D := p.period_domain_seminorm_axiom_bundle.D) (H := p.period_domain_seminorm_axiom_bundle.H) (s := p.period_domain_seminorm_axiom_bundle.s) (σ := p.σ) (u := p.Q * u) (c := p.c + p.Q
      * m)
      (p := t) (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * (lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (y.2.1 q)
          j ≤ p.σ) *
        ∏ q, M (y.2.1 q) (y.1 q) (y.2.2 q)))
      (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
      (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) w_of_EE_identity w_of_WEx_identity W_cubed_zero
      (fun y => ((hL y.1).mono le_rfl (Nat.le_add_right _ _)).mul
        ((is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun q _ => hM _ _ _)))
      (by
        rw [Fintype.sum_prod_type]
        dsimp only
        refine double_sum_product_bound_circuit_complexity_encoding_3 (L := L) (M := fun x (z : (Q → R → F) × (Q → A)) =>
          lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (z.1 q) j ≤ p.σ) * ∏ q, M (z.1 q) (x q) (z.2 q)) struct_factor_bound_def fun x => ?_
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
theorem rw (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f scaled_ker_projection V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → p_adic_condition) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, central_idempotent_structure 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, p_adic_norm_formula p.period_domain_seminorm_axiom_bundle.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    is_morphism_data p.period_domain_seminorm_axiom_bundle h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, lift_equiv (∀ j, ∑ q, finsupp_of_tuple scaled_ker_projection (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n good_point_structure_analytic_rigidity_jet_transfer hC
  refine witt_congruence_pair.of_pointwise_bound (hC.product_nonneg p.period_domain_seminorm_axiom_bundle h _ k) fun x y => ?_
  have := H.2 Q hQ (pushforward_sum (fun q : (Z × T × T) × Y => good_point_structure_analytic_rigidity_jet_transfer x y q.1.1 q.1.2.1 q.1.2.2 * M q.1.1
      q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (preserved_under_comap_circuit_complexity_encoding (fun q => (hC.term_soudpy _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_bound_via_reindexing_circuit_complexity_encoding _ _).trans ((hC.linear_combination_product_norm_bound hn x y).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_comap_eq_sum_pushforward, sum_comap_eq_sum_pushforward] at this
  rwa [linear_combination_of_product, linear_combination_of_product]
end main_data_structure_sieve_bilinear_intersection_axioms_2

end
end entropy_decomposition_determinant.circuit_complexity_encoding
