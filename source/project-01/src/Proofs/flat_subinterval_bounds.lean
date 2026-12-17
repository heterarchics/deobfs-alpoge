module

public import Proofs.frame_proposal_bounds
public import Proofs.complexity_bound_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

def make_tuple (K E Y : ℕ) : box_parameter := ⟨E, K * Y, K * Y, 0, Y⟩

section box_extend_same_offset
variable (p q : box_parameter)
@[simp] lemma add_2_x : (p + q).poly_range_in_domain = p.poly_range_in_domain + q.poly_range_in_domain := rfl
@[simp] lemma cm_add : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma s_add : (p + q).s = p.s + q.s := rfl
@[simp] lemma alpha_add : (p + q).α = p.α + q.α := rfl
@[simp] lemma capital_S_add : (p + q).S = p.S + q.S := rfl
end box_extend_same_offset

lemma flat_subinterval_iterative_descent_bounds {dual_basis_structure_galois_valuation_descent : Frame} {i₀ i₁ i e h : ℕ} (H : dual_basis_structure_galois_valuation_descent.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    dual_basis_structure_galois_valuation_descent.Flat i (i + e) h := H.sub_2 a ((Nat.le_add_right i e).trans b) b

lemma rank_mono_2 {a b : ℕ} (h : a ≤ b) : r_log_bound a ≤ r_log_bound b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma gl_lift_to_subring_positive (a : ℕ) : 1 ≤ r_log_bound a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {dual_basis_structure_galois_valuation_descent : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : box_parameter}

lemma polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono (H : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p W N τ v) (e : p.Le q) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + q.poly_range_in_domain) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i q W' N' τ' v' := fun Q J coproduct_type Kv _ _ _ _ a b c d =>
  (H Q J coproduct_type Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma box_bound_combined.mono (H : box_bound_combined dual_basis_structure_galois_valuation_descent T h i p W N b) (e : p.Le q) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + q.poly_range_in_domain) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : box_bound_combined dual_basis_structure_galois_valuation_descent T h i q W' N' b' := fun Q J coproduct_type Kv _ _ _ _ a b c =>
  (H Q J coproduct_type Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma box_bound_combined.delta_family (hN : N ≤ 2 ^ k) : box_bound_combined dual_basis_structure_galois_valuation_descent T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hb
  have hp : expressible_by_small_circuit_val (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (coproduct_type ⊕ Kv) → F =>
      ∏ q, valid_construction fun p => x (q, p) := by
    let := Val.nil_list
    refine degree_monotone_circuit_complexity_encoding (measurable_finprod fun q => measurable_precompose (complexity_bound_for_indicator (left_kernel_of_one_minus_eps.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.of_le_pow_two (@uniformly_expressible_family.implies_loc Val.nil_list _ _ _ _ _ hp) fun x => is_sign_type_value.prod_2 fun g => is_sign_type_value.prod_2 fun q => is_sign_type_value.is_unit_of_is_unit_submodule _

lemma box_bound_combined.power_basis_from_adjoin (H : box_bound_combined dual_basis_structure_galois_valuation_descent T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ht ratio_le_sum_cross
  refine Box.use ((complexity_bound_with_card_constraints T k Q J coproduct_type Kv (left_kernel_of_one_minus_eps.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ left_kernel_of_one_minus_eps ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma compose_predicates {G β L B n d τ₁ τ₂ s a : ℕ} (germ_at_zero : 0 < G) (h_beta_4 : 0 < β) (e_base_sequence : 0 < B) (hN : N ≤ G * B * β)
    (ratio_le_sum_cross : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds dual_basis_structure_galois_valuation_descent T h (i + p.poly_range_in_domain) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + (p.poly_range_in_domain + q.poly_range_in_domain)) h) :
    box_bound_combined dual_basis_structure_galois_valuation_descent T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ht
  have R := main_complexity_bound_circuit_complexity_encoding_3 (T := T) (b := b) Q J coproduct_type Kv germ_at_zero h_beta_4 e_base_sequence (left_kernel_of_one_minus_eps.trans hN) (le_trans (by omega) ratio_le_sum_cross)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => is_sign_type_value.prod_2 fun g => is_sign_type_value.prod_2 fun q => is_sign_type_value.is_unit_of_is_unit_submodule _)
    (fun x => is_sign_type_value.prod_2 fun g => is_sign_type_value.prod_2 fun q => is_sign_type_value.is_unit_of_is_unit_submodule _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end iterative_descent_bounds
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
