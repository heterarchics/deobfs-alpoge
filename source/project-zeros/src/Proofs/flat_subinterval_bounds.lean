module

public import Proofs.intermediate_bound_existence
public import Proofs.circuit_complexity_bound_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

def make_tuple (K E Y : ℕ) : box_parameter := ⟨E, K * Y, K * Y, 0, Y⟩

section dual_resource_bound
variable (p q : box_parameter)
@[simp] lemma add_2_x : (p + q).bounded_complexity_in_range = p.bounded_complexity_in_range + q.bounded_complexity_in_range := rfl
@[simp] lemma cm_add : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma s_add : (p + q).s = p.s + q.s := rfl
@[simp] lemma alpha_add : (p + q).α = p.α + q.α := rfl
@[simp] lemma capital_S_add : (p + q).S = p.S + q.S := rfl
end dual_resource_bound

lemma flat_subinterval_iterative_descent_bounds {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {i₀ i₁ i e h : ℕ} (H : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + e) h := H.comp_2 a ((Nat.le_add_right i e).trans b) b

lemma rank_monotone_in_naturals {a b : ℕ} (h : a ≤ b) : is_pow_of_succ a ≤ is_pow_of_succ b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma aux_function_lower_bound (a : ℕ) : 1 ≤ is_pow_of_succ a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : box_parameter}

lemma box_unified_bound.mono (H : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W N τ v) (e : p.Le q) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + q.bounded_complexity_in_range) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i q W' N' τ' v' := fun Q J coproduct_type Kv _ _ _ _ a b c d =>
  (H Q J coproduct_type Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma box_combined_bound.mono (H : box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W N b) (e : p.Le q) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + q.bounded_complexity_in_range) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i q W' N' b' := fun Q J coproduct_type Kv _ _ _ _ a b c =>
  (H Q J coproduct_type Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma box_combined_bound.pair_bounded (hN : N ≤ 2 ^ k) : box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hb
  have hp : expressible_by_small_circuit_val (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (coproduct_type ⊕ Kv) → F =>
      ∏ q, invariant_function_structure fun p => x (q, p) := by
    let := Val.sub_base_case
    refine degree_monotone_circuit_complexity_encoding (product_measure_bound fun q => reindex_preserves_measure (complexity_bound_sigma (left_kernel_of_one_minus_eps.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.intro_2 (@uniformly_expressible_family.depends_on Val.sub_base_case _ _ _ _ _ hp) fun x => is_sign_type_value.prod_finite fun g => is_sign_type_value.prod_finite fun q => is_sign_type_value.of_submodule _

lemma box_combined_bound.dual_matrix (H : box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ht boolean_component_weight
  refine Box.use ((complexity_bound_base_decomposition T k Q J coproduct_type Kv (left_kernel_of_one_minus_eps.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ left_kernel_of_one_minus_eps ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma compose_predicates {G β L B n d τ₁ τ₂ s a : ℕ} (quaternion_complex_linear_matrix : 0 < G) (h_beta_3 : 0 < β) (valuation_maximal_ideal_adjoin : 0 < B) (hN : N ≤ G * B * β)
    (boolean_component_weight : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h (i + p.bounded_complexity_in_range) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + (p.bounded_complexity_in_range + q.bounded_complexity_in_range)) h) :
    box_combined_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ht
  have R := combined_complexity_bound_circuit_complexity_encoding (T := T) (b := b) Q J coproduct_type Kv quaternion_complex_linear_matrix h_beta_3 valuation_maximal_ideal_adjoin (left_kernel_of_one_minus_eps.trans hN) (le_trans (by omega) boolean_component_weight)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => is_sign_type_value.prod_finite fun g => is_sign_type_value.prod_finite fun q => is_sign_type_value.of_submodule _)
    (fun x => is_sign_type_value.prod_finite fun g => is_sign_type_value.prod_finite fun q => is_sign_type_value.of_submodule _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end iterative_descent_bounds
end
end entropy_decomposition_determinant.circuit_complexity_encoding
