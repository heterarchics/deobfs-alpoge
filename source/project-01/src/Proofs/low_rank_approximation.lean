module

public import Proofs.fiber_count_approximation
import Proofs.iterated_matrix_product_bounds
import Proofs.bool_field_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (dual_basis_structure_galois_valuation_descent : Frame) (h i : ℕ) : ℝ := 2 * (2 * (dual_basis_structure_galois_valuation_descent.D * h) + 1) ^ i

section
variable {Z T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype T]
structure low_rank_decomposition_circuit_complexity_encoding_3 (D i c : ℕ) (n : ℝ) (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → weight_data) : Prop where
  poly_range_in_domain : ∀ xl neg_twice_imag_part z drop_prefix_x tr, support_in_range 0 i (L xl neg_twice_imag_part z drop_prefix_x tr)
  norm : ∀ xl neg_twice_imag_part, ∑ z, ∑ drop_prefix_x, ∑ tr, hermitian_norm D (L xl neg_twice_imag_part z drop_prefix_x tr) ≤ 2 ^ c
  left : tensor_rank n fun (p : doubly_stoch_matrix_field × T) (q : ratio_polynomial_range_property × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : tensor_rank n fun (p : doubly_stoch_matrix_field × Z × T) (q : ratio_polynomial_range_property × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def contract_with_phi (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → weight_data) (Φ : Z → T → T → weight_data) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) : weight_data :=
  ∑ z, ∑ drop_prefix_x, ∑ tr, L xl neg_twice_imag_part z drop_prefix_x tr * Φ z drop_prefix_x tr
end

def witt_congruence_pair {doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype ratio_polynomial_range_property] (s h k : ℕ) (r : ℝ) (A B : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ) : Prop :=
  ∃ data_structure_height_bounds_and_theta_series_approximation : Matrix doubly_stoch_matrix_field ratio_polynomial_range_property ℚ, (data_structure_height_bounds_and_theta_series_approximation.rank : ℝ) ≤ r ∧ (∀ x y, |data_structure_height_bounds_and_theta_series_approximation x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, approx_mod_integer (2 * k / 2 ^ s) (A x y) (B x y + data_structure_height_bounds_and_theta_series_approximation x y)

namespace witt_congruence_pair
variable {doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype ratio_polynomial_range_property] {s h k k' : ℕ} {r r' : ℝ} {A B C : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ}
lemma mono (H : witt_congruence_pair s h k r A B) (e : r ≤ r') : witt_congruence_pair s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma approx_low_rank_trivial (hr : 0 ≤ r) (H : ∀ x y, approx_mod_integer (2 * k / 2 ^ s) (A x y) (B x y)) : witt_congruence_pair s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma computable_rep_preserved_under_eq (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : witt_congruence_pair s h k r A B :=
  approx_low_rank_trivial hr fun x y => H x y ▸ approx_mod_integer.Le_refl (by positivity) _
lemma congr {A' B' : doubly_stoch_matrix_field → ratio_polynomial_range_property → ℚ} (H : witt_congruence_pair s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    witt_congruence_pair s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : witt_congruence_pair s h k r A B) (H' : witt_congruence_pair s h k' r' B C) : witt_congruence_pair s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast matrix_rank_subadditivity_circuit_complexity_encoding_2 M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).Le_add_right _)).mono (le_of_eq ?_)
    push_cast
    ring
end witt_congruence_pair

lemma Frame.frame_rho_nonneg (dual_basis_structure_galois_valuation_descent : Frame) (h i : ℕ) : 0 ≤ dual_basis_structure_galois_valuation_descent.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.frame_rho_monotone_circuit_complexity_encoding_2 (dual_basis_structure_galois_valuation_descent : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : dual_basis_structure_galois_valuation_descent.ρ h i ≤ dual_basis_structure_galois_valuation_descent.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → weight_data}
  {Φ : Z → T → T → weight_data}
lemma low_rank_decomposition_circuit_complexity_encoding_3.mono (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (e : i ≤ i') (e' : c ≤ c') : low_rank_decomposition_circuit_complexity_encoding_3 D i' c' n L :=
  ⟨fun xl neg_twice_imag_part z a b => (H.poly_range_in_domain xl neg_twice_imag_part z a b).mono le_rfl e,
    fun xl neg_twice_imag_part => (H.norm xl neg_twice_imag_part).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma low_rank_decomposition_circuit_complexity_encoding_3.nonneg_s (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) : 0 ≤ n := H.left.nonneg_s
private lemma low_rank_decomposition_circuit_complexity_encoding_3.low_rank_decomp_key_ineq (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (dual_basis_structure_galois_valuation_descent : Frame) (h j k : ℕ) :
    0 ≤ k * dual_basis_structure_galois_valuation_descent.ρ h j * n * card T / 2 ^ dual_basis_structure_galois_valuation_descent.Δ := by
  have := H.nonneg_s
  have := dual_basis_structure_galois_valuation_descent.frame_rho_nonneg h j
  positivity
lemma low_rank_decomposition_circuit_complexity_encoding_3.low_rank_decomp_contraction_bound (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (e : i ≤ i') (he : ∀ z a b, support_in_range 0 i' (Φ z a b)) (xl neg_twice_imag_part) :
    support_in_range 0 i' (contract_with_phi L Φ xl neg_twice_imag_part) :=
  support_in_range.G_sum fun z _ => support_in_range.G_sum fun a _ => support_in_range.G_sum fun b _ => ((H.poly_range_in_domain xl neg_twice_imag_part z a b).mono le_rfl e).mul (he z a b)
private lemma contract_rewrite (xl neg_twice_imag_part) : contract_with_phi L Φ xl neg_twice_imag_part = ∑ q : Z × T × T, L xl neg_twice_imag_part q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [contract_with_phi, Fintype.sum_prod_type]
private lemma low_rank_decomposition_circuit_complexity_encoding_3.norm' (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (xl neg_twice_imag_part) : ∑ q : Z × T × T, hermitian_norm D (L xl neg_twice_imag_part q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl neg_twice_imag_part
lemma low_rank_decomposition_circuit_complexity_encoding_3.compose_norm_bound (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hn : ∀ z a b, hermitian_norm D (Φ z a b) ≤ 2 ^ m) (xl neg_twice_imag_part) :
    hermitian_norm D (contract_with_phi L Φ xl neg_twice_imag_part) ≤ 2 ^ (c + m) := by
  rw [contract_rewrite]
  refine (weight_finset_sum_le_public _ _).trans ?_
  simpa using double_sum_product_bound_circuit_complexity_encoding_2 (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl neg_twice_imag_part) fun q => by
    simpa using hn _ _ _
private lemma compose_distributes_over_sum {Y : Type} [Fintype Y] (M G : Z → T → T → Y → weight_data) (xl neg_twice_imag_part) :
    contract_with_phi L (fun z a b => ∑ y, M z a b y * G z a b y) xl neg_twice_imag_part = ∑ q : (Z × T × T) × Y,
      L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [contract_with_phi, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma low_rank_decomposition_circuit_complexity_encoding_3.val_norm_mul {Y : Type} [Fintype Y] (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) {M : Z → T → T → Y → weight_data}
    (hn : ∀ z a b, ∑ y, hermitian_norm D (M z a b y) ≤ 2 ^ m) (xl neg_twice_imag_part) : ∑ q : (Z × T × T) × Y,
      hermitian_norm D (L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact double_sum_product_bound_circuit_complexity_encoding_2 (L := fun q : Z × T × T => L xl neg_twice_imag_part q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl neg_twice_imag_part) fun q => hn q.1 q.2.1 q.2.2
private lemma low_rank_decomposition_circuit_complexity_encoding_3.rank_bound_left {n' : ℝ} (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hl : tensor_rank n' fun a (q : Z × T) => Φ q.1 a q.2) :
    tensor_rank (n * n') (contract_with_phi L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).G_sum.congr fun xl neg_twice_imag_part => by
    simp only [contract_with_phi, Fintype.sum_prod_type]
    exact sum_comm
private lemma low_rank_decomposition_circuit_complexity_encoding_3.rank_bound_right {n' : ℝ} (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hr : tensor_rank n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    tensor_rank (n * n') (contract_with_phi L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).G_sum.congr fun xl neg_twice_imag_part => by simp only [contract_with_phi, Fintype.sum_prod_type]
private lemma low_rank_decomposition_circuit_complexity_encoding_3.matrix_rank_and_entry_bound_circuit_complexity_encoding_2 [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, support_in_range 0 i (Φ z a b)) (hn : ∀ z a b, hermitian_norm D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : tensor_rank n' (contract_with_phi L Φ)) :
    ((Matrix.of fun x y => eval_with_bound H i (contract_with_phi L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |eval_with_bound H i (contract_with_phi L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : hermitian_norm D (contract_with_phi L Φ x y) ≤ 2 ^ h := (hL.compose_norm_bound hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, eval_with_bound] using
      matrix_rank_bound_circuit_complexity_encoding_2 (d := D * h) (partial_sum_bound_circuit_complexity_encoding H i) _ hw (hL.low_rank_decomp_contraction_bound le_rfl he) fun x y e => valuation_bound_by_height hD (hn' x y)
  · exact_mod_cast (abs_trunc_le_bound (H := H) hi (hL.low_rank_decomp_contraction_bound le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z' → T' × T → T' × T → weight_data} {M : Z' → T' → T' → A → weight_data}
private def compose_compose_with_reindex (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z' → T' × T → T' × T → weight_data) (M : Z' → T' → T' → A → weight_data)
    (r : Z' → T' → T' → A → Z) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) (z : Z) (a b : T) : weight_data :=
  pushforward_sum (fun q : (Z' × T' × T') × A => L xl neg_twice_imag_part q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma compose_sum_reindex_eq (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → weight_data) (xl neg_twice_imag_part) :
    contract_with_phi L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl neg_twice_imag_part = contract_with_phi (compose_compose_with_reindex L M r) Φ xl neg_twice_imag_part := by
  rw [compose_distributes_over_sum, sum_split_product_index, contract_with_phi]
  refine Eq.symm ((sum_comm_three_folds _).trans ?_)
  simp only [compose_compose_with_reindex, pushforward_sum_mul_swap]

private lemma low_rank_decomposition_circuit_complexity_encoding_3.derivative_region (H : low_rank_decomposition_circuit_complexity_encoding_3 D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, support_in_range 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, hermitian_norm D (M z a b y) ≤ 2 ^ m) : low_rank_decomposition_circuit_complexity_encoding_3 D i (c + m) (card T' * n) (compose_compose_with_reindex L M r) where
  poly_range_in_domain xl neg_twice_imag_part z a b := pushforward_sum_preserves_interval (fun _ => (H.poly_range_in_domain _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl neg_twice_imag_part := by
    have := H.val_norm_mul (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl neg_twice_imag_part
    rw [sum_split_product_index] at this
    rw [sum_comm_three_folds]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => pushforward_sum_norm_le _ _).trans this
  left := (tensor_rank.pseudo_rank_sum fun a' : T' => tensor_rank.tensor_rank_curry (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).le_mul_right_mono fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * is_unit_of_is_unit_submodule (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [compose_compose_with_reindex, pushforward_sum, Fintype.sum_prod_type, mul_comm (is_unit_of_is_unit_submodule _), mul_assoc]
    exact sum_comm
  right := (tensor_rank.pseudo_rank_sum fun b' : T' => tensor_rank.tensor_rank_curry (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).le_mul_right_mono fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * is_unit_of_is_unit_submodule (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [compose_compose_with_reindex, pushforward_sum, Fintype.sum_prod_type, mul_comm (is_unit_of_is_unit_submodule _), mul_assoc]
    exact (sum_comm_three_folds _).symm
end

def rank_approximation_property (dual_basis_structure_galois_valuation_descent : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → weight_data) : Prop :=
  ∀ (doubly_stoch_matrix_field ratio_polynomial_range_property : Type) [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] (n : ℝ) (L : doubly_stoch_matrix_field → ratio_polynomial_range_property → Z → T → T → weight_data), low_rank_decomposition_circuit_complexity_encoding_3 dual_basis_structure_galois_valuation_descent.D i c n L →
    witt_congruence_pair dual_basis_structure_galois_valuation_descent.s h k (k * dual_basis_structure_galois_valuation_descent.ρ h (i + k) * n * card T / 2 ^ dual_basis_structure_galois_valuation_descent.Δ)
      (fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H i (contract_with_phi L Φ xl neg_twice_imag_part)) fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H (i + k) (contract_with_phi L Φ' xl neg_twice_imag_part)

namespace rank_approximation_property
variable {dual_basis_structure_galois_valuation_descent : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' weight_data_hypothesis : Z → T → T → weight_data}
lemma Le_refl (Φ : Z → T → T → weight_data) : rank_approximation_property dual_basis_structure_galois_valuation_descent h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .computable_rep_preserved_under_eq (hL.low_rank_decomp_key_ineq ..) fun _ _ => rfl
lemma mono (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ') (e : c' ≤ c) : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ ker_cod_restrict} (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, ker_cod_restrict z a b = Φ' z a b) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Ψ ker_cod_restrict := by
  rwa [show Ψ = Φ from funext₃ e, show ker_cod_restrict = Φ' from funext₃ e']
lemma trans (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ') (H' : rank_approximation_property dual_basis_structure_galois_valuation_descent h (i + k) k' c Φ' weight_data_hypothesis) : rank_approximation_property dual_basis_structure_galois_valuation_descent h i (k + k') c Φ weight_data_hypothesis := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.nonneg_s
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact dual_basis_structure_galois_valuation_descent.frame_rho_monotone_circuit_complexity_encoding_2 h (Nat.le_add_right ..)
lemma entropy_weight {h'} (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + k) h') (he : ∀ z a b, support_in_range 0 i (Φ z a b)) : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .computable_rep_preserved_under_eq (hL.low_rank_decomp_key_ineq ..) fun xl neg_twice_imag_part => (flat_endpoint_height_equal hF (hL.low_rank_decomp_contraction_bound le_rfl he xl neg_twice_imag_part)).symm
lemma approx_eq_base_case {m h'} (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + 1) h') (hE : ∀ z a b, equiv_modulo_i i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, support_in_range 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + dual_basis_structure_galois_valuation_descent.s ≤ h') :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .approx_low_rank_trivial (hL.low_rank_decomp_key_ineq ..) fun xl neg_twice_imag_part => ?_
  have e : eval_with_bound dual_basis_structure_galois_valuation_descent.H i (contract_with_phi L Φ xl neg_twice_imag_part) = eval_with_bound dual_basis_structure_galois_valuation_descent.H i (contract_with_phi L Φ' xl neg_twice_imag_part) := by
    have := (equiv_modulo_i.G_sum (s := univ) fun z _ => equiv_modulo_i.G_sum (s := univ) fun a _ => equiv_modulo_i.G_sum (s := univ) fun b _ =>
      (equiv_modulo_i.Le_refl (L xl neg_twice_imag_part z a b)).mul (hE z a b)).eval_with_bound (H := dual_basis_structure_galois_valuation_descent.H) 1
    simpa only [one_mul, contract_with_phi] using this.symm
  rw [e]
  refine (trunc (s := dual_basis_structure_galois_valuation_descent.s) (hL.low_rank_decomp_contraction_bound i.le_succ he xl neg_twice_imag_part) (hL.compose_norm_bound hn xl neg_twice_imag_part) ?_).mono ?_
  · exact hc.trans (hF.quadratic_form_main_multivariable_approximation le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma dehomogenization {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + 1) h')
    (L : Z → T → T → Y → weight_data) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → optional_bool → weight_data)
    (hL : ∀ z a b y, support_in_range 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, hermitian_norm dual_basis_structure_galois_valuation_descent.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, derivation_on_polynomial_ring dual_basis_structure_galois_valuation_descent.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + dual_basis_structure_galois_valuation_descent.s ≤ h') (hp : p.tendsto_cubic_bound h' u σ) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, is_unit_of_is_unit_submodule (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .approx_low_rank_trivial (hL'.low_rank_decomp_key_ineq ..) fun xl neg_twice_imag_part => ?_
  obtain ⟨h1, h2, h3⟩ := hF.quadratic_form_main_multivariable_approximation le_rfl i.lt_succ_self
  rw [compose_distributes_over_sum, compose_distributes_over_sum, Nat.cast_one, mul_one]
  exact approximation_main_general _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.poly_range_in_domain _ _ _ _ _).mul (hL _ _ _ _)) (hL'.val_norm_mul hn xl neg_twice_imag_part) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {power_fourteen derivation_on_ideal_derivation_extension_algebraic : Z → T → T → weight_data} (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + power_fourteen z a b + derivation_on_ideal_derivation_extension_algebraic z a b)
    (he : ∀ z a b, support_in_range 0 i (Φ' z a b) ∧ support_in_range 0 i (power_fourteen z a b) ∧ support_in_range 0 i (derivation_on_ideal_derivation_extension_algebraic z a b))
    (hn : ∀ z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (power_fourteen z a b) ≤ 2 ^ m ∧ hermitian_norm dual_basis_structure_galois_valuation_descent.D (derivation_on_ideal_derivation_extension_algebraic z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : tensor_rank (card T / 2 ^ dual_basis_structure_galois_valuation_descent.Δ) fun a (q : Z × T) => power_fourteen q.1 a q.2)
    (hr : tensor_rank (card T / 2 ^ dual_basis_structure_galois_valuation_descent.Δ) fun (q : Z × T) b => derivation_on_ideal_derivation_extension_algebraic q.1 q.2 b) : rank_approximation_property dual_basis_structure_galois_valuation_descent h i 1 c Φ Φ' := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.matrix_rank_and_entry_bound_circuit_complexity_encoding_2 (H := dual_basis_structure_galois_valuation_descent.H) dual_basis_structure_galois_valuation_descent.D_positive hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.rank_bound_left hl)
  obtain ⟨r2, a2⟩ := hL.matrix_rank_and_entry_bound_circuit_complexity_encoding_2 (H := dual_basis_structure_galois_valuation_descent.H) dual_basis_structure_galois_valuation_descent.D_positive hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.rank_bound_right hr)
  refine ⟨(.of fun x y => eval_with_bound dual_basis_structure_galois_valuation_descent.H i (contract_with_phi L power_fourteen x y)) + .of fun x y => eval_with_bound dual_basis_structure_galois_valuation_descent.H i (contract_with_phi L derivation_on_ideal_derivation_extension_algebraic x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (matrix_rank_subadditivity_circuit_complexity_encoding_2 _ _)).trans ?_
    have := hL.nonneg_s
    calc _ ≤ dual_basis_structure_galois_valuation_descent.ρ h i * n * card T / 2 ^ dual_basis_structure_galois_valuation_descent.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact dual_basis_structure_galois_valuation_descent.frame_rho_monotone_circuit_complexity_encoding_2 h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : contract_with_phi L Φ x y = contract_with_phi L Φ' x y + (contract_with_phi L power_fourteen x y + contract_with_phi L derivation_on_ideal_derivation_extension_algebraic x y) := by
      simp only [contract_with_phi, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [flat_endpoint_height_equal hF (hL.low_rank_decomp_contraction_bound le_rfl (fun z a b => (he z a b).1) x y), split, eval_with_bound, weighted_sum_additive_circuit_complexity_encoding, weighted_sum_additive_circuit_complexity_encoding]
    exact approx_mod_integer.Le_refl (by positivity) _
lemma derivative_region {A : Type} [Fintype A] {m : ℕ} (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → weight_data)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, support_in_range 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, hermitian_norm dual_basis_structure_galois_valuation_descent.D (M z a b y) ≤ 2 ^ m) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  refine ((H _ _ _ _ (hL.derivative_region r he hn)).congr (fun xl neg_twice_imag_part => ?_) fun xl neg_twice_imag_part => ?_).mono (le_of_eq ?_)
  · rw [compose_sum_reindex_eq]
  · rw [compose_sum_reindex_eq]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma approx_eq_equiv (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c Φ Φ') (e : T' ≃ T) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro doubly_stoch_matrix_field ratio_polynomial_range_property _ _ n L hL
  have hp (Ψ : Z → T → T → weight_data) xl neg_twice_imag_part : contract_with_phi L (fun z a b => Ψ z (e a) (e b)) xl neg_twice_imag_part =
      contract_with_phi (fun xl neg_twice_imag_part z a b => L xl neg_twice_imag_part z (e.symm a) (e.symm b)) Ψ xl neg_twice_imag_part := by
    simp only [contract_with_phi, ← e.sum_comp, e.symm_apply_apply]
  have hL' : low_rank_decomposition_circuit_complexity_encoding_3 dual_basis_structure_galois_valuation_descent.D i c n fun xl neg_twice_imag_part z a b => L xl neg_twice_imag_part z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.poly_range_in_domain _ _ _ _ _, fun xl neg_twice_imag_part => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl neg_twice_imag_part,
    hL.left.comp (fun p : doubly_stoch_matrix_field × T => (p.1, e.symm p.2)) fun q : ratio_polynomial_range_property × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : doubly_stoch_matrix_field × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : ratio_polynomial_range_property × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl neg_twice_imag_part => by rw [hp]) fun xl neg_twice_imag_part => by rw [hp]
end rank_approximation_property

def span_single {Γ symmetric_positive_definite_imaginary O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype symmetric_positive_definite_imaginary] {B : ℕ} (e : Fin B → (symmetric_positive_definite_imaginary ≃ O × T))
    (Ll : Γ → doubly_stoch_matrix_field → symmetric_positive_definite_imaginary → weight_data) (Lr : Γ → ratio_polynomial_range_property → symmetric_positive_definite_imaginary → weight_data) (number_field_discriminant_height_bounds : Fin B → Γ × O × O → T → T → weight_data) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) : weight_data :=
  ∑ γ, ∑ sg : Fin (B + 1) → symmetric_positive_definite_imaginary, Ll γ xl (sg 0) * Lr γ neg_twice_imag_part (sg (.last B)) *
    ∏ c, number_field_discriminant_height_bounds c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ symmetric_positive_definite_imaginary O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype symmetric_positive_definite_imaginary] [Fintype O] [Fintype T]
private def stab_sup_pi (e : symmetric_positive_definite_imaginary ≃ O × T) (C : Γ × O × O → T → T → weight_data) (γ : Γ) (s s' : symmetric_positive_definite_imaginary) : weight_data :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def boundary_pair_product (e : symmetric_positive_definite_imaginary ≃ O × T) (Ll : Γ → doubly_stoch_matrix_field → symmetric_positive_definite_imaginary → weight_data) (R : Γ → ratio_polynomial_range_property → symmetric_positive_definite_imaginary → weight_data) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property)
    (z : Γ × O × O) (a b : T) : weight_data := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 neg_twice_imag_part (e.symm (z.2.2, b))

private lemma equiv_double_sum_reindex {K : Type} [AddCommMonoid K] (e : symmetric_positive_definite_imaginary ≃ O × T) (G : Γ → symmetric_positive_definite_imaginary → symmetric_positive_definite_imaginary → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma boundary_pair_sum_identity (e : symmetric_positive_definite_imaginary ≃ O × T) (Ll : Γ → doubly_stoch_matrix_field → symmetric_positive_definite_imaginary → weight_data) (R : Γ → ratio_polynomial_range_property → symmetric_positive_definite_imaginary → weight_data)
    (C : Γ × O × O → T → T → weight_data) (xl neg_twice_imag_part) :
    contract_with_phi (boundary_pair_product e Ll R) C xl neg_twice_imag_part = ∑ γ, ∑ s', (∑ s, Ll γ xl s * stab_sup_pi e C γ s s') * R γ neg_twice_imag_part s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← equiv_double_sum_reindex e]
  simp only [contract_with_phi, boundary_pair_product, stab_sup_pi, e.apply_symm_apply, mul_right_comm]

private lemma boundary_pair_smoothness_bound {D i g a b : ℕ} (e : symmetric_positive_definite_imaginary ≃ O × T) {Ll : Γ → doubly_stoch_matrix_field → symmetric_positive_definite_imaginary → weight_data} {R : Γ → ratio_polynomial_range_property → symmetric_positive_definite_imaginary → weight_data}
    (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (R γ x s)) (n1 : ∀ γ x s, hermitian_norm D (Ll γ x s) ≤ 2 ^ a)
    (real_combined_power_bound : ∀ γ x s, hermitian_norm D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card symmetric_positive_definite_imaginary ≤ 2 ^ g) :
    low_rank_decomposition_circuit_complexity_encoding_3 D i (g + g + g + (a + b)) (card (Γ × O)) (boundary_pair_product e Ll R) where
  poly_range_in_domain _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl neg_twice_imag_part := by
    refine (equiv_double_sum_reindex e fun γ s s' => hermitian_norm D (Ll γ xl s * R γ neg_twice_imag_part s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine card_weighted_sum_bound ?_ fun q => height_mul_le_pow (n1 _ _ _) (real_combined_power_bound _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := tensor_rank.index (fun (j : Γ × O) (p : doubly_stoch_matrix_field × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : ratio_polynomial_range_property × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (tensor_rank.index (fun (j : Γ × O) (q : ratio_polynomial_range_property × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : doubly_stoch_matrix_field × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma approx_eq_chain_composition {dual_basis_structure_galois_valuation_descent : Frame} [Fintype doubly_stoch_matrix_field] [Fintype ratio_polynomial_range_property] {B h i k c l m g : ℕ} (e : Fin B → (symmetric_positive_definite_imaginary ≃ O × T))
    (Ll : Γ → doubly_stoch_matrix_field → symmetric_positive_definite_imaginary → weight_data) (Lr : Γ → ratio_polynomial_range_property → symmetric_positive_definite_imaginary → weight_data) (number_field_discriminant_height_bounds h_idempotent_3 : Fin B → Γ × O × O → T → T → weight_data)
    (H : ∀ j, rank_approximation_property dual_basis_structure_galois_valuation_descent h (i + j.1 * k) k c (number_field_discriminant_height_bounds j) (h_idempotent_3 j))
    (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (Lr γ x s)) (phi_preserves_sum_condition : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds j z a b))
    (bounded_rational_projection_from_linear_map : ∀ j z a b, support_in_range 0 (i + (j.1 + 1) * k) (h_idempotent_3 j z a b))
    (n1 : ∀ γ x s, hermitian_norm dual_basis_structure_galois_valuation_descent.D (Ll γ x s) ≤ 2 ^ l) (real_combined_power_bound : ∀ γ x s, hermitian_norm dual_basis_structure_galois_valuation_descent.D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (square_cubic_bound : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (h_idempotent_3 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card symmetric_positive_definite_imaginary ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    witt_congruence_pair dual_basis_structure_galois_valuation_descent.s h (B * k) (B * k * dual_basis_structure_galois_valuation_descent.ρ h (i + B * k) * card Γ * card symmetric_positive_definite_imaginary / 2 ^ dual_basis_structure_galois_valuation_descent.Δ)
      (fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H i (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => stab_sup_pi (e j) (number_field_discriminant_height_bounds j) γ) (Lr γ neg_twice_imag_part) s))
      fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => stab_sup_pi (e j) (h_idempotent_3 j) γ) (Lr γ neg_twice_imag_part) s) := by
  induction B generalizing i l Ll with
  | zero => exact .computable_rep_preserved_under_eq (by simp) fun xl neg_twice_imag_part => by simp [iterated_matrix_product]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((boundary_pair_smoothness_bound (e 0)
      (R := fun γ neg_twice_imag_part => iterated_matrix_product (fun j : Fin B => stab_sup_pi (e j.succ) (number_field_discriminant_height_bounds j.succ) γ) (Lr γ neg_twice_imag_part)) e1
      (fun γ x s => iterated_product_interval_preservation (fun _ _ _ => phi_preserves_sum_condition _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => iterated_product_bit_bound hS (fun _ _ _ => degree_triple _ _ _ _) (real_combined_power_bound γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have epsilon_index := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * stab_sup_pi (e 0) (h_idempotent_3 0) γ s s') (fun j => number_field_discriminant_height_bounds j.succ) (fun j => h_idempotent_3 j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => support_in_range.G_sum fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((bounded_rational_projection_from_linear_map 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (phi_preserves_sum_condition _ z a b).mono le_rfl hk)
      (fun j z a b => (bounded_rational_projection_from_linear_map j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (weight_finset_sum_le_public _ _).trans
        (card_weighted_sum_bound hS fun s => height_mul_le_pow (n1 _ _ _) (square_cubic_bound 0 _ _ _)))
      (fun j => degree_triple j.succ) (fun j => square_cubic_bound j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [boundary_pair_sum_identity, Fin.val_zero, zero_mul, add_zero] at first
    simp only [iterated_matrix_product_distrib]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans epsilon_index).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := dual_basis_structure_galois_valuation_descent.frame_rho_monotone_circuit_complexity_encoding_2 h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * dual_basis_structure_galois_valuation_descent.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ dual_basis_structure_galois_valuation_descent.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem approx_eq_chain_main {dual_basis_structure_galois_valuation_descent : Frame} {Γ symmetric_positive_definite_imaginary O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype symmetric_positive_definite_imaginary] [Fintype O] [Fintype T] [Fintype doubly_stoch_matrix_field]
    [Fintype ratio_polynomial_range_property] {B h i k c m g : ℕ} (e : Fin B → (symmetric_positive_definite_imaginary ≃ O × T)) (Ll : Γ → doubly_stoch_matrix_field → symmetric_positive_definite_imaginary → weight_data) (Lr : Γ → ratio_polynomial_range_property → symmetric_positive_definite_imaginary → weight_data)
    (number_field_discriminant_height_bounds h_idempotent_3 : Fin B → Γ × O × O → T → T → weight_data) (H : ∀ j, rank_approximation_property dual_basis_structure_galois_valuation_descent h (i + j.1 * k) k c (number_field_discriminant_height_bounds j) (h_idempotent_3 j))
    (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (Lr γ x s)) (phi_preserves_sum_condition : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds j z a b))
    (bounded_rational_projection_from_linear_map : ∀ j z a b, support_in_range 0 (i + (j.1 + 1) * k) (h_idempotent_3 j z a b))
    (n1 : ∀ γ x s, hermitian_norm dual_basis_structure_galois_valuation_descent.D (Ll γ x s) ≤ 2 ^ m) (real_combined_power_bound : ∀ γ x s, hermitian_norm dual_basis_structure_galois_valuation_descent.D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (square_cubic_bound : ∀ j z a b, hermitian_norm dual_basis_structure_galois_valuation_descent.D (h_idempotent_3 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card symmetric_positive_definite_imaginary ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    witt_congruence_pair dual_basis_structure_galois_valuation_descent.s h (B * k) (B * k * dual_basis_structure_galois_valuation_descent.ρ h (i + B * k) * card Γ * card symmetric_positive_definite_imaginary / 2 ^ dual_basis_structure_galois_valuation_descent.Δ)
      (fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H i (span_single e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part))
      fun xl neg_twice_imag_part => eval_with_bound dual_basis_structure_galois_valuation_descent.H (i + B * k) (span_single e Ll Lr h_idempotent_3 xl neg_twice_imag_part) := by
  have hl (C : Fin B → Γ × O × O → T → T → weight_data) xl neg_twice_imag_part : span_single e Ll Lr C xl neg_twice_imag_part =
      ∑ γ, ∑ s, Ll γ xl s * iterated_matrix_product (fun j => stab_sup_pi (e j) (C j) γ) (Lr γ neg_twice_imag_part) s :=
    sum_congr rfl fun γ _ => path_sum_equals_iterated_product (Ll γ xl) (fun j => stab_sup_pi (e j) (C j) γ) (Lr γ neg_twice_imag_part)
  simp only [hl]
  exact approx_eq_chain_composition e Ll Lr number_field_discriminant_height_bounds h_idempotent_3 H e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map n1 real_combined_power_bound degree_triple square_cubic_bound hΓ hS (by rw [add_mul] at hc; omega)

def homogeneous_independent_count_bound {R : Type} [Fintype R] (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | approximation_step_frobenius_approximation_convergence r = some j ∧ κ r = 1}

structure approx_params where
  dual_basis_structure_galois_valuation_descent : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def main_data_structure_sieve_bilinear_intersection_axioms_2 (p : approx_params) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → weight_data) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool))
    (V : (R → F) → X → weight_data) : Prop :=
  (∀ r j, approximation_step_frobenius_approximation_convergence r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → weight_data, (∀ x, support_in_range 0 p.i₀ (L x)) →
    ∑ x, hermitian_norm p.dual_basis_structure_galois_valuation_descent.D (L x) ≤ 2 ^ p.c →
    approx_mod_integer (2 * k / 2 ^ p.dual_basis_structure_galois_valuation_descent.s) (eval_with_bound p.dual_basis_structure_galois_valuation_descent.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (eval_with_bound p.dual_basis_structure_galois_valuation_descent.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, is_unit_of_is_unit_submodule (∀ j, ∑ q, homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace main_data_structure_sieve_bilinear_intersection_axioms_2
variable {p : approx_params} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → weight_data}
  {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {V : (R → F) → X → weight_data}
lemma Le_refl (f : X → weight_data) : main_data_structure_sieve_bilinear_intersection_axioms_2 p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, is_unit_of_is_unit_submodule (∀ j, ∑ q, homogeneous_independent_count_bound nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, indicator_of_true (by simp [homogeneous_independent_count_bound]),
      one_mul]
  simp only [e]
  exact approx_mod_integer.Le_refl (by simp) _
lemma entropy_weight (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f approximation_step_frobenius_approximation_convergence V) (hF : p.dual_basis_structure_galois_valuation_descent.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, support_in_range 0 (p.i₀ + k) (V κ x)) :
    main_data_structure_sieve_bilinear_intersection_axioms_2 p (k + 1) f approximation_step_frobenius_approximation_convergence V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.quadratic_form_main_multivariable_approximation (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, trunc_stable_when_H_increases h1 (support_in_range.G_sum fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (support_in_range.G_sum fun κ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.prod_2 fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma sum_elim_split_inductive_data_structure {U B : Type} [Fintype U] [Fintype B] (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    homogeneous_independent_count_bound (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [homogeneous_independent_count_bound, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma sum_bound_iff_split {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, homogeneous_independent_count_bound (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have sum_map_inl_x q c : homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [sum_elim_split_inductive_data_structure, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [sum_map_inl_x] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, sum_map_inl_x] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem hensel_derivative_val_one_factorization (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f approximation_step_frobenius_approximation_convergence V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : parameter_tuple_circuit_complexity_encoding}
    (hF : p.dual_basis_structure_galois_valuation_descent.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → weight_data) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → optional_bool → weight_data) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → weight_data)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, is_unit_of_is_unit_submodule (I κ x a u))
    (hM : ∀ κ x a, support_in_range 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, hermitian_norm p.dual_basis_structure_galois_valuation_descent.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, derivation_on_polynomial_ring p.dual_basis_structure_galois_valuation_descent.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, is_unit_of_is_unit_submodule (∀ c, b (.inl c) = is_unit_of_is_unit_submodule (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.dual_basis_structure_galois_valuation_descent.s ≤ p.h) (ht : t.tendsto_cubic_bound p.h (p.Q * u) p.σ) :
    main_data_structure_sieve_bilinear_intersection_axioms_2 p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim approximation_step_frobenius_approximation_convergence fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.quadratic_form_main_multivariable_approximation (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : weight_data :=
    is_unit_of_is_unit_submodule (∀ j, ∑ q, homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, hermitian_norm p.dual_basis_structure_galois_valuation_descent.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (function_pair_product_bound hQ fun q => hn (x q))
    exact sup_det_mul_bound.trans ((mul_le_of_le_one_left (sup_det_nonneg _ _) (weight_valuation_le_one _)).trans (weight_finset_prod_le_circuit_complexity_encoding _ _))
  have inductive_step_main_bounded_encoding_sum_decomposition_2 := approximation_main_general (H := p.dual_basis_structure_galois_valuation_descent.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.prod_2 fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact double_sum_product_bound_circuit_complexity_encoding_2 (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (approx_mod_integer.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.dual_basis_structure_galois_valuation_descent.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert inductive_step_main_bounded_encoding_sum_decomposition_2 using 2
  · simp only [hV, N, ← sum_prod_distrib_finite, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := sum_option_states_decomposition p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, sum_bound_iff_split fun r j e => (H.1 r j e).2]
    refine (sum_split_inl_inr fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      is_unit_of_is_unit_submodule ((∀ j, ∑ q, homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum_prod_distrib_finite, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← prop_to_field_indicator_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : main_data_structure_sieve_bilinear_intersection_axioms_2 p k f approximation_step_frobenius_approximation_convergence V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → weight_data) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, support_in_range 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, hermitian_norm p.dual_basis_structure_galois_valuation_descent.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    rank_approximation_property p.dual_basis_structure_galois_valuation_descent h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, is_unit_of_is_unit_submodule (∀ j, ∑ q, homogeneous_independent_count_bound approximation_step_frobenius_approximation_convergence (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .approx_low_rank_trivial (hL.low_rank_decomp_key_ineq ..) fun xl neg_twice_imag_part => ?_
  have := H.2 Q hQ (pushforward_sum (fun q : (Z × T × T) × Y => L xl neg_twice_imag_part q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (pushforward_sum_preserves_interval (fun _ => (hL.poly_range_in_domain _ _ _ _ _).mul (he _ _ _ _)) _)
    ((pushforward_sum_norm_le _ _).trans ((hL.val_norm_mul hn xl neg_twice_imag_part).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [pushforward_sum_mul_swap, pushforward_sum_mul_swap] at this
  rwa [compose_distributes_over_sum, compose_distributes_over_sum]
end main_data_structure_sieve_bilinear_intersection_axioms_2

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
