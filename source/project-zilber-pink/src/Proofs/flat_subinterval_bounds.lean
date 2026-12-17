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
@[simp] lemma add_2_x : (p + q).term_soudpy = p.term_soudpy + q.term_soudpy := rfl
@[simp] lemma cm_add : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma s_add : (p + q).s = p.s + q.s := rfl
@[simp] lemma alpha_add : (p + q).α = p.α + q.α := rfl
@[simp] lemma capital_S_add : (p + q).S = p.S + q.S := rfl
end dual_resource_bound

lemma flat_subinterval_iterative_descent_bounds {period_domain_seminorm_axiom_bundle : Frame} {i₀ i₁ i e h : ℕ} (H : period_domain_seminorm_axiom_bundle.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    period_domain_seminorm_axiom_bundle.Flat i (i + e) h := H.sub_2 a ((Nat.le_add_right i e).trans b) b

lemma rank_monotone_in_naturals {a b : ℕ} (h : a ≤ b) : theta_log_map a ≤ theta_log_map b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma aux_function_lower_bound (a : ℕ) : 1 ≤ theta_log_map a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {period_domain_seminorm_axiom_bundle : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : box_parameter}

lemma polynomial_growth_bound_matrix_dominated_growth.mono (H : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p W N τ v) (e : p.Le q) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + q.term_soudpy) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i q W' N' τ' v' := fun Q J hensel_lift_structure Kv _ _ _ _ a b c d =>
  (H Q J hensel_lift_structure Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma box_combined_bound.mono (H : box_combined_bound period_domain_seminorm_axiom_bundle T h i p W N b) (e : p.Le q) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + q.term_soudpy) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : box_combined_bound period_domain_seminorm_axiom_bundle T h i q W' N' b' := fun Q J hensel_lift_structure Kv _ _ _ _ a b c =>
  (H Q J hensel_lift_structure Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma box_combined_bound.pair_bounded (hN : N ≤ 2 ^ k) : box_combined_bound period_domain_seminorm_axiom_bundle T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J hensel_lift_structure Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hb
  have hp : expressible_by_small_circuit_val (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (hensel_lift_structure ⊕ Kv) → F =>
      ∏ q, invariant_function_structure fun p => x (q, p) := by
    let := Val.multiplicative_map_preserves_nilpotent
    refine degree_monotone_circuit_complexity_encoding (product_measure_bound fun q => reindex_preserves_measure (complexity_bound_sigma (left_kernel_of_one_minus_eps.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.of_exists_and_bound (@uniformly_expressible_family.unit_avoidance_subset Val.multiplicative_map_preserves_nilpotent _ _ _ _ _ hp) fun x => is_sign_type_value.height_prod_le fun g => is_sign_type_value.height_prod_le fun q => is_sign_type_value.lift_equiv _

lemma box_combined_bound.polynomial_nat_bounded_by_power (H : box_combined_bound period_domain_seminorm_axiom_bundle T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J hensel_lift_structure Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ht boolean_component_weight
  refine Box.use ((complexity_bound_base_decomposition T k Q J hensel_lift_structure Kv (left_kernel_of_one_minus_eps.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ left_kernel_of_one_minus_eps ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma compose_predicates {G β L B n d τ₁ τ₂ s a : ℕ} (germ_at_zero : 0 < G) (h_beta_3 : 0 < β) (e_base_sequence : 0 < B) (hN : N ≤ G * B * β)
    (boolean_component_weight : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : polynomial_growth_bound_matrix_dominated_growth period_domain_seminorm_axiom_bundle T h (i + p.term_soudpy) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + (p.term_soudpy + q.term_soudpy)) h) :
    box_combined_bound period_domain_seminorm_axiom_bundle T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J hensel_lift_structure Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ht
  have R := combined_complexity_bound_circuit_complexity_encoding (T := T) (b := b) Q J hensel_lift_structure Kv germ_at_zero h_beta_3 e_base_sequence (left_kernel_of_one_minus_eps.trans hN) (le_trans (by omega) boolean_component_weight)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => is_sign_type_value.height_prod_le fun g => is_sign_type_value.height_prod_le fun q => is_sign_type_value.lift_equiv _)
    (fun x => is_sign_type_value.height_prod_le fun g => is_sign_type_value.height_prod_le fun q => is_sign_type_value.lift_equiv _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end iterative_descent_bounds
end
end entropy_decomposition_determinant.circuit_complexity_encoding
