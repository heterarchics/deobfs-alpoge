module

public import Proofs.permutation_collision
public import Proofs.diophantine_approx_bound
public import Proofs.bounded_rank_factorization_2
import Proofs.embedding_function_extension

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev index_type_circuit_complexity_encoding_2 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def count_matching_pairs_circuit_complexity_encoding {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def lie_algebra_padic_definitions (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x x' w s q C : ℕ) : Prop := ∀ (J coproduct_type : Type) [Fintype J] [Fintype coproduct_type] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card coproduct_type ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ full_reduction_construction : ((J × (Bool ⊕ coproduct_type) ⊕ J × index_pair_type_circuit_complexity_encoding x' w) ⊕ (J × index_type_circuit_complexity_encoding_2 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → nnreal_weighted_index,
  expressible_by_small_circuit (C * N * (s + w)) full_reduction_construction ∧ (∀ z, support_in_range i (i + 1) (full_reduction_construction z) ∧ norm_from_origin D (full_reduction_construction z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ coproduct_type) → F, mf_truncation (fun j k => c (j, k)) →
    subexponential_growth_ultrafilter_limit_independence D i p (2 * N) (N * (x * w)) (fun z : J × index_pair_type_circuit_complexity_encoding x' w → F => is_unit_of_is_unit_submodule (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => full_reduction_construction (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y) (fun _ y => count_matching_pairs_circuit_complexity_encoding y) ∧
    (∀ z y, full_reduction_construction (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_matching_pairs_circuit_complexity_encoding y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, full_reduction_construction (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × index_type_circuit_complexity_encoding_2 x → F, is_data_bundle (fun r : J × index_pair_type_circuit_complexity_encoding x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, is_unit_of_is_unit_submodule (∀ j, y (j, .inl (.inl true)) = α j) * (full_reduction_construction (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y)

private def equiv_bool_sum_reassoc (R : Type) : transcendence_height_bounds.subexponential_growth (Bool ⊕ R) ≃ (Bool × Bool) ⊕ transcendence_height_bounds.subexponential_growth R where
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

private lemma existence_of_structured_object_circuit_complexity_encoding {coproduct_type : Type} [Fintype coproduct_type] {x k τ C w : ℕ} (h1 : card coproduct_type ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (transcendence_height_bounds.complex_structure_circuit_complexity_encoding coproduct_type (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (equiv_bool_sum_reassoc _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma cardinality_upper_bounds_by_C_times_s_plus_w {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (period_matrix_col0 : C + 99 * τ ≤ w) :
    card (index_type_circuit_complexity_encoding_2 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (transcendence_height_bounds.option_bool_fin_pair_type (τ + 1 + 1) L) + 1) +
      1000 * (s + card (transcendence_height_bounds.subexponential_growth (Bool ⊕ Fin (2 * x + 1)) × transcendence_height_bounds.nested_bool_fin_sum_type (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (transcendence_height_bounds.algebraic_extension_properties (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (transcendence_height_bounds.algebraic_extension_properties (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have exponential_size_bound : card (transcendence_height_bounds.algebraic_extension_properties (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have product_le_exponential : card (index_type_circuit_complexity_encoding_2 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have card_le_two_pow_threshold : card (transcendence_height_bounds.subexponential_growth (Bool ⊕ Fin (2 * x + 1)) × transcendence_height_bounds.nested_bool_fin_sum_type (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have complex_expression_le_bound : k + 1 + card (transcendence_height_bounds.option_bool_fin_pair_type (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have bound_le_two_pow_threshold : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have poly_struct_invariance := Nat.mul_le_mul_left (50 * a) complex_expression_le_bound
  have p_adic_quotient_comp := Nat.mul_le_mul_right ((x + 1) * w) a1
  have h_bound_le_threshold := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have implies_nine_le : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, implies_nine_le]
  constructor <;> linarith

private lemma genus_slope_function {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x' w s : ℕ), x' ≤ x →
    complex_witness_predicate D i p x x' w s → lie_algebra_padic_definitions D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ transcendence_height_bounds.complexity_bound_masking_complexity_framework M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, coeff_map_ideal_image, homogeneous_ideal_membership, etale_subring_valuation⟩ J coproduct_type _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have period_matrix_col0 : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (index_pair_type_circuit_complexity_encoding x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := existence_of_structured_object_circuit_complexity_encoding (x := x) h3 h4 (by omega) period_matrix_col0
  obtain ⟨g₀, hg₀⟩ := hM ▸ existence_of_collision_permutations (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : transcendence_height_bounds.masking_structure D i p ((x + 1) * w) A := ⟨fun b a θ y h => (coeff_map_ideal_image b a θ y h).1, fun b a θ y h => (coeff_map_ideal_image b a θ y h).2,
    homogeneous_ideal_membership, fun a => (etale_subring_valuation a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := cardinality_upper_bounds_by_C_times_s_plus_w (s := s) hL h4 a1 hC period_matrix_col0
  refine ⟨E.full_reduction_construction g M A, degree_monotone_circuit_complexity_encoding (transcendence_height_bounds.card_bound_for_encoded_function E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (transcendence_height_bounds.encoded_function_degree_bound E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c frame_derivative_formula => ?_⟩
  obtain ⟨μ, hμ⟩ := transcendence_height_bounds.exists_involution_pairing_masking_complexity_framework frame_derivative_formula
  refine ⟨(transcendence_height_bounds.main_combinatorial_existence_masking_complexity_framework E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), transcendence_height_bounds.weight_bound_by_count_masking_complexity_framework_3 E g M hk hn host hμ,
    transcendence_height_bounds.existence_of_constant_rho E g M hk hn host hμ, fun α => (transcendence_height_bounds.lower_bound_on_sum_expression E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := genus_slope_function hq hx (hμ.weight_bound_with_pairing (g := g) (D := M) E.e₄ E.e₅ (transcendence_height_bounds.fin_n_vector g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.lower_bound_on_true_count hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
