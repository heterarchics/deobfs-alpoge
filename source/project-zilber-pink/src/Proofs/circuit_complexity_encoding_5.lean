module

public import Proofs.permutation_multilinear_decomp
public import Proofs.counting_bound_estimates
public import Proofs.bounded_rank_factorization_2
import Proofs.indexed_function_extension

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev index_type_circuit_complexity_encoding_2 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def count_matching_bool_pairs {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def lie_algebra_padic_definitions (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x x' w s q C : ℕ) : Prop :=
  ∀ (J hensel_lift_structure : Type) [Fintype J] [Fintype hensel_lift_structure] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card hensel_lift_structure ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ good_point_structure_analytic_rigidity_jet_transfer : ((J × (Bool ⊕ hensel_lift_structure) ⊕ J × structure_factorization_bound x' w) ⊕ (J × index_type_circuit_complexity_encoding_2 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → p_adic_condition,
  expressible_by_small_circuit (C * N * (s + w)) good_point_structure_analytic_rigidity_jet_transfer ∧ (∀ z, central_idempotent_structure i (i + 1) (good_point_structure_analytic_rigidity_jet_transfer z) ∧ p_adic_norm_formula D (good_point_structure_analytic_rigidity_jet_transfer z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ hensel_lift_structure) → F, mf_truncation (fun j k => c (j, k)) →
    subexponential_growth_ultrafilter_limit_independence D i p (2 * N) (N * (x * w))
      (fun z : J × structure_factorization_bound x' w → F => lift_equiv (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim c z) y) * e7_structure y) (fun _ y => count_matching_bool_pairs y) ∧
    (∀ z y, good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_matching_bool_pairs y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × index_type_circuit_complexity_encoding_2 x → F, involutive_structure (fun r : J × structure_factorization_bound x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, lift_equiv (∀ j, y (j, .inl (.inl true)) = α j) *
        (good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim c z) y) * e7_structure y)

private def equiv_bool_sum_reassoc (R : Type) : transcendence_height_bounds.bounded_by_s_class (Bool ⊕ R) ≃ (Bool × Bool) ⊕ transcendence_height_bounds.bounded_by_s_class R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma nonempty_construction_under_cardinality_bounds {hensel_lift_structure : Type} [Fintype hensel_lift_structure] {x k τ C w : ℕ} (h1 : card hensel_lift_structure ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (transcendence_height_bounds.complex_structure_circuit_complexity_encoding hensel_lift_structure (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (equiv_bool_sum_reassoc _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma cardinality_bound_pair {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (w_of_EE_identity : C + 99 * τ ≤ w) :
    card (index_type_circuit_complexity_encoding_2 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (transcendence_height_bounds.auxiliary_structure_hypotheses_transcendence_flatness_framework (τ + 1 + 1) L) + 1) +
      1000 * (s + card (transcendence_height_bounds.bounded_by_s_class (Bool ⊕ Fin (2 * x + 1)) ×
        transcendence_height_bounds.height_bound_sum_elim (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (transcendence_height_bounds.algebraic_extension_properties (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (transcendence_height_bounds.algebraic_extension_properties (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have h_val_eq_max : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have eval_sum_result : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have germ_valuation_axioms := Nat.mul_le_mul eval_sum_result (show τ + C + 2 + w ≤ 3 * w by omega)
  have general_block_matrix := Nat.mul_le_mul eval_sum_result (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have etale_lifting := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have solution_bundle_eq : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma exp_pi_r_log2_over_g {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x' w s : ℕ), x' ≤ x →
    complex_witness_predicate D i p x x' w s → lie_algebra_padic_definitions D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ transcendence_height_bounds.complexity_bound_masking_complexity_framework (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, coeff_map_3, homogeneous_ideal_mem, ideal_to_etale⟩ J hensel_lift_structure _ _ N k τ left_kernel_of_one_minus_eps hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ transcendence_height_bounds.complexity_bound_masking_complexity_framework (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have spectrum_map_comp_3 : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have w_of_EE_identity : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := nonempty_construction_under_cardinality_bounds (x := x) hK hk spectrum_map_comp_3 w_of_EE_identity
  obtain ⟨g, hg⟩ := existence_of_intersecting_permutation (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := left_kernel_of_one_minus_eps.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (structure_factorization_bound x' w) : ℝ) = x' * w := by simp [structure_factorization_bound]
  have hL : card (structure_factorization_bound x' w) ≤ x * w := by simpa [structure_factorization_bound] using Nat.mul_le_mul_right w hx
  have hH : transcendence_height_bounds.masking_structure D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (coeff_map_3 b a θ y h).1,
    fun b a θ y h => (coeff_map_3 b a θ y h).2, homogeneous_ideal_mem, fun a => (ideal_to_etale a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := cardinality_bound_pair (s := s) hL hk a1 hC w_of_EE_identity
  refine ⟨E.good_point_structure_analytic_rigidity_jet_transfer g' _ A, (transcendence_height_bounds.weight_bound_main_construction E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul left_kernel_of_one_minus_eps hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (transcendence_height_bounds.degree_and_weight_bound E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul left_kernel_of_one_minus_eps pfaffian_as_determinant_of_submatrix).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := transcendence_height_bounds.exists_mu_for_c hc
  refine ⟨(transcendence_height_bounds.main_theorem_masking_complexity_framework_3 E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul left_kernel_of_one_minus_eps hL),
    transcendence_height_bounds.weight_of_true_slice_bound E g' _ hk' hn hH hμ, transcendence_height_bounds.exists_constant_rho_under_nonzero_condition E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (transcendence_height_bounds.weighted_sum_bound_with_cardinality E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := exp_pi_r_log2_over_g (w := w) hq hx
    (hμ.weight_bound_true_fiber E.e₄ E.e₅ (transcendence_height_bounds.fin_n_vector g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.few_optimal_unfold (g := g') hg').trans left_kernel_of_one_minus_eps)
  rw [eL]; linarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding
