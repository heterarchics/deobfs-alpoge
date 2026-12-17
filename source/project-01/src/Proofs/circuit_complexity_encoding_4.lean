module

public import Proofs.box_combinatorics
import Proofs.name_consistent_eval
import Proofs.nested_coproduct_cases
import Proofs.surjective_role_dispatch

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

open bounded_approximation_arrays

def decomposition_property_circuit_complexity_encoding_2 (P : approx_params) (k σ₁ nR : ℕ) (perturbation_weight sz : Bool → ℕ) {X sequence_growth_condition : Type} [Fintype X] [Fintype sequence_growth_condition] (E : (sequence_growth_condition → F) → weight_data)
    (f : (X → F) → weight_data) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → weight_data), main_data_structure_sieve_bilinear_intersection_axioms_2 P k f approximation_step_frobenius_approximation_convergence V ∧
    card R ≤ nR ∧ ∀ sigma_tendsto_at_top, ∃ transitive_closure_n_steps : ((R ⊕ X) ⊕ Fin (perturbation_weight sigma_tendsto_at_top) × sequence_growth_condition → F) → weight_data, expressible_by_small_circuit_val (sz sigma_tendsto_at_top) transitive_closure_n_steps ∧ (∀ x, is_sign_type_value (transitive_closure_n_steps x)) ∧
      ∀ κ, sigma_tendsto_at_top = true ∨ good_basis_data σ₁ approximation_step_frobenius_approximation_convergence κ → ∀ x,
        V κ x = ∑ w, transitive_closure_n_steps (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem decomposition_existence_circuit_complexity_encoding_2 {P : approx_params} {k σ₁ nR z_j_not_in_T G q₀ u l Λ : ℕ} {idx_2 : Bool → ℕ} {X delta_integrality_condition primrec_family_exists quasi_norm_structure : Type} [Fintype X] [Fintype delta_integrality_condition]
    [Fintype primrec_family_exists] [Fintype quasi_norm_structure] (e : X ≃ delta_integrality_condition × bool_vec l) {E : (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l → F) → weight_data} {f : (X → F) → weight_data}
    (h : bounded_orbit_point P k σ₁ nR z_j_not_in_T G q₀ u idx_2 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (idx_2 b * (u + card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    decomposition_property_circuit_complexity_encoding_2 P k σ₁ nR idx_2 (fun b => 2 * idx_2 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (idx_2 b * card (primrec_family_exists ⊕ quasi_norm_structure × bool_vec l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, mu_bound_def, _, _, approximation_step_frobenius_approximation_convergence, V, h_sigma_8, hR, h_threshold_le_t, H⟩ := h
  have hX : card X = card (delta_integrality_condition × bool_vec l) := Fintype.card_congr e
  let ε : (X → F) ≃ (delta_integrality_condition → galois_setting l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, approximation_step_frobenius_approximation_convergence, fun κ x => V κ (ε x), ?_, hR, fun sigma_tendsto_at_top => ?_⟩
  · simpa [ε] using h_sigma_8.lift_equiv_unique ε
  have h1 := h1 sigma_tendsto_at_top
  rw [mul_add (idx_2 sigma_tendsto_at_top)] at h1
  have h_indicator_sum : card delta_integrality_condition ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨supported_by_K_only, h0⟩ := option_injective_embedding_into_functions (A := delta_integrality_condition) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨card_fin_func_bound, k_nonneg_2⟩ := option_injective_embedding_into_functions (A := mu_bound_def) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨val_le_sup, tg, hF, -, intro_hypothesis⟩ := H sigma_tendsto_at_top (Fin (idx_2 sigma_tendsto_at_top)) (Fin Λ) (Fin Λ) supported_by_K_only card_fin_func_bound (idx_2 sigma_tendsto_at_top * u) (q₀ + 3 * Λ) Λ h0 k_nonneg_2
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := name_consistent_decoding.tree_cardinality_bound (delta_integrality_condition := delta_integrality_condition) (source_index_type := Fin (idx_2 sigma_tendsto_at_top)) (primrec_family_exists := primrec_family_exists) (quasi_norm_structure := quasi_norm_structure) (l := l)
  have h_flat_inequality := name_consistent_decoding.multivariate_eval e h0 k_nonneg_2 hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at h_flat_inequality
  refine ⟨_, @degree_monotone_circuit_complexity_encoding .nil_list _ _ _ _ h_flat_inequality ?_, fun _ => is_sign_type_value.is_unit_of_is_unit_submodule _, fun κ hκ x => name_consistent_decoding.expand_via_constraints (intro_hypothesis κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem main_complexity_bound_circuit_complexity_encoding_2 [Val] {P : approx_params} {k σ₁ nR T witness_structure_algebraic_independence_closure x : ℕ} {perturbation_weight sz : Bool → ℕ} {X sequence_growth_condition Q : Type} [Fintype X] [Fintype sequence_growth_condition]
    [Fintype Q] {E : (sequence_growth_condition → F) → weight_data} {f : (X → F) → weight_data} (h : decomposition_property_circuit_complexity_encoding_2 P k σ₁ nR perturbation_weight sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (witness_structure_algebraic_independence_closure * 2 ^ T))
    (h3 : (card Q + witness_structure_algebraic_independence_closure + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    exterior_clifford_module_structure P.dual_basis_structure_galois_valuation_descent P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + perturbation_weight false * card sequence_growth_condition + nR + (k + 1) * T) +
                                       witness_structure_algebraic_independence_closure * (sz true + perturbation_weight true * card sequence_growth_condition + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
                                       card Q * (nR + perturbation_weight false * card sequence_growth_condition + 3 * T) + witness_structure_algebraic_independence_closure * (nR + card X + perturbation_weight true * card sequence_growth_condition + 3 * T)⟩
      (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q) f) (both (product_no_Q_index (J := Q ⊕ Fin witness_structure_algebraic_independence_closure) (coproduct_type := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (product_of_evaluations_circuit_complexity_encoding (J := Q × Fin (perturbation_weight false) ⊕ Fin witness_structure_algebraic_independence_closure × Fin (perturbation_weight true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  main_complexity_theorem_circuit_complexity_encoding_2 hV hR H h0 hT h1 h2 h3 h4 h5

def sign_type_with_integer (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (fin_function_fin_equiv_combinatorics v : ℤ) - 2 ^ d)

theorem lookup_at_index [V : Val] {dual_basis_structure_galois_valuation_descent : Frame} {T i c h D₁ m d k W : ℕ} {J sequence_growth_condition : Type} [Fintype J] [Fintype sequence_growth_condition] {E : (sequence_growth_condition → F) → weight_data}
    (hE : ∀ x, hermitian_norm D₁ (E x) ≤ 2 ^ m ∧ support_in_range 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ dual_basis_structure_galois_valuation_descent.D)
    (hV : ∀ j ≤ i, V.compatibility_condition_extension_data_boundedness j (sign_type_with_integer d)) (h3 : card sequence_growth_condition + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + dual_basis_structure_galois_valuation_descent.s ≤ h) :
    exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (product_of_evaluations_circuit_complexity_encoding (T := T) (J := J) E)
      (product_without_bool_split (Q := Fin W) (J := Fin (2 ^ (2 * k))) (coproduct_type := Fin (k - 2)) (Kv := Fin 2)) :=
  sign_type_construction.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
