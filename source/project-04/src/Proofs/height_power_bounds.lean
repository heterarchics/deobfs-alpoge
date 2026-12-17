module

public import Proofs.low_rank_approximation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

lemma height_sum_le_pow {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → main_structure_valuation_derivation_bounds_2} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm_from_origin D (f i) ≤ 2 ^ b) : norm_from_origin D (∑ i, f i) ≤ 2 ^ (a + b) := by
  refine (weight_finset_sum_le_public _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans ?_)
  have : (card ι : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  rw [card_univ, nsmul_eq_mul, pow_add]
  gcongr

lemma height_prod_le_pow {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → main_structure_valuation_derivation_bounds_2} (hb : ∀ i, norm_from_origin D (f i) ≤ 2 ^ b) :
    norm_from_origin D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  refine (weight_finset_prod_le_circuit_complexity_encoding _ _).trans ((prod_le_prod₀ (fun i _ => norm_nonneg_normed_cone_structure_2 _ _) fun i _ => hb i).trans_eq ?_)
  rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma height_mul_le_pow {D a b : ℕ} {u v : main_structure_valuation_derivation_bounds_2} (hu : norm_from_origin D u ≤ 2 ^ a) (fatou_component : norm_from_origin D v ≤ 2 ^ b) :
    norm_from_origin D (u * v) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact weight_mul_le_circuit_complexity_encoding.trans (mul_le_mul hu fatou_component (norm_nonneg_normed_cone_structure_2 _ _) (by positivity))

lemma height_mul_by_unit_le_pow {D a : ℕ} {u v : main_structure_valuation_derivation_bounds_2} (hu : norm_from_origin D u ≤ 2 ^ a) (fatou_component : is_sign_type_value v) : norm_from_origin D (u * v) ≤ 2 ^ a :=
  height_mul_le_pow (b := 0) hu (by simpa using fatou_component.bounded_z_le_R)

lemma height_monotone_bound_multi_step_construction {D a b : ℕ} {u : main_structure_valuation_derivation_bounds_2} (hu : norm_from_origin D u ≤ 2 ^ a) (h : a ≤ b) : norm_from_origin D u ≤ 2 ^ b :=
  hu.trans (pow_le_pow_right₀ one_le_two h)

lemma height_unit_le_pow {D a : ℕ} {u : main_structure_valuation_derivation_bounds_2} (hu : is_sign_type_value u) : norm_from_origin D u ≤ 2 ^ a :=
  hu.bounded_z_le_R.trans (one_le_pow₀ one_le_two)

def sup_exponential_weight (h : ℕ) : main_structure_valuation_derivation_bounds_2 := single_element_monomial (Finsupp.single 0 (h : ℤ))

lemma nat_to_poly_degree (h : ℕ) : support_in_range 0 1 (sup_exponential_weight h) := basis_element_in_band fun j hj => by
  have := Finsupp.support_single_subset hj
  simp only [mem_singleton] at this
  omega

lemma height_nat_to_poly {D : ℕ} (hD : 0 < D) (h : ℕ) : norm_from_origin D (sup_exponential_weight h) ≤ 2 ^ (h / D + 1) := by
  have e : edge_length (Finsupp.single 0 (h : ℤ)) = h := by
    rw [edge_length, Finsupp.sum_single_index rfl, Int.natAbs_natCast]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [sup_exponential_weight, weight_of_basis_element_eq_pow, e, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hD').2 ?_)
  exact_mod_cast (mul_comm D _ ▸ Nat.lt_mul_div_succ h hD).le

section line
variable {Γ type_e O T doubly_stoch_matrix_field ratio_polynomial_range_property : Type} [Fintype Γ] [Fintype type_e] {B : ℕ} (e : Fin B → (type_e ≃ O × T))
  {Ll : Γ → doubly_stoch_matrix_field → type_e → main_structure_valuation_derivation_bounds_2} {Lr : Γ → ratio_polynomial_range_property → type_e → main_structure_valuation_derivation_bounds_2} {number_field_discriminant_height_bounds : Fin B → Γ × O × O → T → T → main_structure_valuation_derivation_bounds_2}

lemma mul_distrib_over_tree (w : main_structure_valuation_derivation_bounds_2) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) :
    w * line_chart e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part = line_chart e (fun γ x s => w * Ll γ x s) Lr number_field_discriminant_height_bounds xl neg_twice_imag_part := by
  simp only [line_chart, mul_sum, mul_assoc]

lemma degree_tree_from_leaves {i : ℕ} (e1 : ∀ γ x s, support_in_range 0 i (Ll γ x s)) (e2 : ∀ γ x s, support_in_range 0 i (Lr γ x s))
    (eval_rename_sum_inr_eq_aeval_map : ∀ j z a b, support_in_range 0 i (number_field_discriminant_height_bounds j z a b)) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) : support_in_range 0 i (line_chart e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part) :=
  support_in_range.growth_bound_finset_sum fun _ _ => support_in_range.growth_bound_finset_sum fun _ _ => ((e1 _ _ _).mul (e2 _ _ _)).mul (support_in_range.finset_prod_x fun _ _ => eval_rename_sum_inr_eq_aeval_map _ _ _ _)

lemma height_tree_bound {D m g : ℕ} (n1 : ∀ γ x s, norm_from_origin D (Ll γ x s) ≤ 2 ^ m) (shift_two : ∀ γ x s, norm_from_origin D (Lr γ x s) ≤ 2 ^ m)
    (degree_triple : ∀ j z a b, norm_from_origin D (number_field_discriminant_height_bounds j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card type_e ≤ 2 ^ g) (xl : doubly_stoch_matrix_field) (neg_twice_imag_part : ratio_polynomial_range_property) :
    norm_from_origin D (line_chart e Ll Lr number_field_discriminant_height_bounds xl neg_twice_imag_part) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have hs : card (Fin (B + 1) → type_e) ≤ 2 ^ (g * (B + 1)) := by
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left hS (B + 1)
  refine height_monotone_bound_multi_step_construction (height_sum_le_pow hΓ fun γ => height_sum_le_pow hs fun sg =>
    height_mul_le_pow (height_mul_le_pow (n1 ..) (shift_two ..)) (height_prod_le_pow fun c => degree_triple ..)) (le_of_eq ?_)
  rw [Fintype.card_fin]
  ring
end line

section rw
variable {dual_pair_separation : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma approx_pullback {Φ Φ' : Z → T → T → main_structure_valuation_derivation_bounds_2} (H : rank_approximation_property dual_pair_separation h i k c Φ Φ') (r : Z' → Z) :
    rank_approximation_property dual_pair_separation h i k c (fun z => Φ (r z)) fun z => Φ' (r z) :=
  ((rank_approximation_property.derivative_region (m := 0) (A := Unit) (T' := Unit) H (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => is_sign_type_value.one_2.poly_range_in_domain) fun _ _ _ => by simp).approx_eq_equiv (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma approx_with_indicator {f f' : Z → main_structure_valuation_derivation_bounds_2} (H : rank_approximation_property dual_pair_separation h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    rank_approximation_property dual_pair_separation h i k c (fun z (a b : T) => f z * ite_one_zero (a = b)) fun z a b => f' z * ite_one_zero (a = b) :=
  ((rank_approximation_property.derivative_region (m := 0) (A := Unit) (T' := T) H (fun _ a b _ => ite_one_zero (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_sign_type_value.ite_one_zero _).poly_range_in_domain) fun _ _ _ => by simpa using weight_valuation_le_one _).approx_eq_equiv
    (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma matrix_rank_subadditive_multi_step_construction_2 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma density_monotone_scaled_increment_density (dual_pair_separation : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : dual_pair_separation.ρ h i ≤ dual_pair_separation.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

lemma matrix_rank_approximation_composition_multi_step_construction_2 {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, approx_mod_integer (2 * k₀ / 2 ^ s) (ite_one_zero (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : witt_congruence_pair s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, approx_mod_integer (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : witt_congruence_pair s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, approx_mod_integer (2 * r / 2 ^ s) (ite_one_zero (x = y) / 2) (A x y) := by
  obtain ⟨D₁, r₁, a₁, c₁⟩ := h₁
  obtain ⟨D₂, r₂, a₂, c₂⟩ := h₃
  have hr' : (k₀ : ℚ) + k₁ + 1 + k₂ ≤ r := by exact_mod_cast hr
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast matrix_rank_subadditive_multi_step_construction_2 D₁ D₂
    linarith
  · have h2 : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h3 : (k₁ : ℚ) + k₂ ≤ 2 ^ r := by linarith [(Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)]
    calc |D₁ x y + D₂ x y| ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) :=
          (abs_add_le _ _).trans (add_le_add (a₁ x y) (a₂ x y))
      _ = (k₁ + k₂) * 2 ^ (h + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by ring
  · have c := ((((h₀ x y).trans (c₁ x y)).trans ((h₂ x y).Le_add_right _)).trans
      ((c₂ x y).Le_add_right _)).Le_add_right (-A₄ x y)
    have e : (2 * k₀ / 2 ^ s + 2 * k₁ / 2 ^ s + 1 / 2 ^ s + 2 * k₂ / 2 ^ s : ℚ) ≤ 2 * r / 2 ^ s := by
      rw [← add_div, ← add_div, ← add_div]
      gcongr
      linarith
    convert c.mono e using 1
    · ring
    · rw [Matrix.add_apply]; ring

lemma rank_approximation_contradiction {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, approx_mod_integer (2 * r / 2 ^ s) (ite_one_zero (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (modified_energy_functional : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have acc' : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
  have h1 := rank_bound_rational_matrix A ha fun x y => (hc x y).mono (by
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have : (0 : ℚ) ≤ r * 2 ^ n := by positivity
    linarith)
  rw [hX, Nat.log_pow one_lt_two] at h1
  rw [hX, le_div_iff₀ (by positivity)] at hA
  have h2 : A.rank * 2 ^ Δ ≤ R * 2 ^ n := by exact_mod_cast hA
  have h3 : 2 ^ n * 2 ^ Δ ≤ 2 ^ n * (R * (h + r + n + 9)) :=
    calc 2 ^ n * 2 ^ Δ ≤ A.rank * (h + 1 + r + n + 8) * 2 ^ Δ := Nat.mul_le_mul_right _ h1
      _ = A.rank * 2 ^ Δ * (h + r + n + 9) := by ring
      _ ≤ R * 2 ^ n * (h + r + n + 9) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
  exact modified_energy_functional.not_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multi_step_construction
