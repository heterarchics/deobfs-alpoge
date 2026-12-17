module
public import Proofs.low_rank_approximation
import Proofs.pushforward_sum_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

lemma sum_bound_by_pow {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → valuation_and_derivative_properties} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm_from_origin D (f i) ≤ 2 ^ b) : norm_from_origin D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (norm_finset_sum_le_circuit_complexity_encoding _ _).trans (cardinality_weighted_sum_bound ha hb)

lemma product_bound_by_pow {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → valuation_and_derivative_properties} (hb : ∀ i, norm_from_origin D (f i) ≤ 2 ^ b) :
    norm_from_origin D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc norm_from_origin D (∏ i, f i) ≤ ∏ i, norm_from_origin D (f i) := norm_finset_prod_le_circuit_complexity_encoding _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => norm_nonneg_normed_cone_structure_3 _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma mul_valuation_add {D a b : ℕ} {u v : valuation_and_derivative_properties} (hu : norm_from_origin D u ≤ 2 ^ a) (boolean_component_weight : norm_from_origin D v ≤ 2 ^ b) :
    norm_from_origin D (u * v) ≤ 2 ^ (a + b) := by
  exact circuit_complexity_encoding.mul_valuation_add hu boolean_component_weight

lemma mul_valuation_left_bound {D a : ℕ} {u v : valuation_and_derivative_properties} (hu : norm_from_origin D u ≤ 2 ^ a) (boolean_component_weight : is_sign_type_value v) : norm_from_origin D (u * v) ≤ 2 ^ a := by
  exact norm_mul_le_circuit_complexity_encoding.trans (by simpa using mul_le_mul hu boolean_component_weight.ball_bounds (norm_nonneg_normed_cone_structure_3 _ _) (by positivity))

lemma valuation_monotone_pow {D a b : ℕ} {u : valuation_and_derivative_properties} (hu : norm_from_origin D u ≤ 2 ^ a) (h : a ≤ b) : norm_from_origin D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma special_element_valuation_bound {D a : ℕ} {u : valuation_and_derivative_properties} (hu : is_sign_type_value u) : norm_from_origin D u ≤ 2 ^ a := by
  exact hu.ball_bounds.trans (one_le_pow₀ (by norm_num))

def def_sup_weighted_function (h : ℕ) : valuation_and_derivative_properties := single_element_monomial (Finsupp.single 0 (h : ℤ))

lemma base_case_multi_step_construction (h : ℕ) : support_in_range 0 1 (def_sup_weighted_function h) := by
  refine basis_element_in_band fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma valuation_of_multi_step_construction {D : ℕ} (hD : 0 < D) (h : ℕ) : norm_from_origin D (def_sup_weighted_function h) ≤ 2 ^ (h / D + 1) := by
  have hl : edge_length (Finsupp.single 0 (h : ℤ)) = h := by simp [edge_length, Finsupp.sum_single_index]
  rw [def_sup_weighted_function, norm_of_exponent_eq_pow, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ type_e O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype type_e] {B : ℕ} (e : Fin B → (type_e ≃ O × T))
  {Ll : Γ → doubly_stoch_matrix_field → type_e → valuation_and_derivative_properties} {Lr : Γ → ratio_polynomial_range_property → type_e → valuation_and_derivative_properties} {number_field_discriminant_height_bounds : Fin B → Γ × O × O → T → T → valuation_and_derivative_properties}

lemma mul_distrib_over_tree (w : valuation_and_derivative_properties) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) :
    w * span_single e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part = span_single e (fun γ x s => w * Ll γ x s) Lr number_field_discriminant_height_bounds xl neg_twice_imag_part := by
  simp only [span_single, mul_sum, mul_assoc]

lemma composite {i : ℕ} (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (Lr γ x s))
    (eval_rename_sum_inr_eq_aeval_map : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds j z a b)) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) : support_in_range 0 i (span_single e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part) := by
  exact support_in_range.marginalize fun γ _ => support_in_range.marginalize fun sg _ => (support_in_range.mul (e1 _ _ _) (e2 _ _ _)).mul (support_in_range.prod_finite fun c _ => eval_rename_sum_inr_eq_aeval_map _ _ _ _)

lemma composite_valuation_bound_multi_step_construction {D m g : ℕ} (n1 : ∀ γ x s, norm_from_origin D (Ll γ x s) ≤ 2 ^ m) (composite_ceil : ∀ γ x s, norm_from_origin D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, norm_from_origin D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card type_e ≤ 2 ^ g) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) :
    norm_from_origin D (span_single e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → type_e), norm_from_origin D (Ll γ xl (sg 0) * Lr γ neg_twice_imag_part (sg (.last B)) *
      ∏ c, number_field_discriminant_height_bounds c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (mul_valuation_add (mul_valuation_add (n1 _ _ _) (composite_ceil _ _ _)) (product_bound_by_pow fun c => degree_triple c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → type_e) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → type_e) = card type_e ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := type_e)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (sum_bound_by_pow hΓ fun γ => sum_bound_by_pow hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma precompose_multi_step_construction {Φ Φ' : Z → T → T → valuation_and_derivative_properties} (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (r : Z' → Z) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.derivative_region (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => is_sign_type_value.stab_one.bounded_complexity_in_range) fun _ _ _ => by simp
  exact (H'.transport_by_equiv (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma diagonal_embedding_multi_step_construction {f f' : Z → valuation_and_derivative_properties} (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z (a b : T) => f z * of_submodule (a = b)) fun z a b => f' z * of_submodule (a = b) := by
  have H' := H.derivative_region (m := 0) (T' := T) (A := Unit) (fun _ a b _ => of_submodule (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range) fun _ _ _ => by simpa using unit_norm_leq_one _
  exact (H'.transport_by_equiv (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma matrix_rank_subadditive_multi_step_construction_3 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma entropy_monotone_in_subspace (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h i ≤ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.ρ h j := by
  exact dual_pair_condition_orthogonal_partial_sums_bilinear_forms.frame_rho_monotone_circuit_complexity_encoding_3 h hij

lemma matrix_rank_approximation_composition_multi_step_construction_3 {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, approx_mod_integer (2 * k₀ / 2 ^ s) (of_submodule (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : corner_distance_structure s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, approx_mod_integer (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : corner_distance_structure s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, approx_mod_integer (2 * r / 2 ^ s) (of_submodule (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast matrix_rank_subadditive_multi_step_construction_3 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).approx_add_shift (D₁ x y))).trans
      ((hc₂ x y).approx_add_shift (D₁ x y))
    have c' := c.approx_add_shift (-A₄ x y)
    rw [show of_submodule (x = y) / 2 + A₄ x y + -A₄ x y = of_submodule (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma matrix_rank_lower_bound_contradiction {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, approx_mod_integer (2 * r / 2 ^ s) (of_submodule (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (defect_term : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, approx_mod_integer (1 / (16 * card X)) (of_submodule (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := cardinality_rank_lower_bound A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have ceiling_quotient_formula : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA ceiling_quotient_formula
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast defect_term
  push_cast at hg
  have degree_formula_local_embedding_approximation := ceiling_quotient_formula.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at degree_formula_local_embedding_approximation
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := degree_formula_local_embedding_approximation
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
