import Proofs.polynomial_bounded_measurable
import Proofs.sup_valuation_bounds
import Proofs.gauss_sum_transcendence_2

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (apply_group_element_at_index evaluate_over_D structure_morphism_data)
variable {g r : ℕ}

def base_change_data {κ : Type} [Fintype κ] (k : vector_field_and_frame_conditions) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, rule_entry ν t → ν x ≤ t ^ a * trace_JAJA ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : vector_field_and_frame_conditions} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma base_change_data.mul (h : base_change_data k Z a b x) (h' : base_change_data k Z a' b' y) : base_change_data k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma base_change_data.factorization_exponent_stability_result {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : base_change_data k Z a b y) : base_change_data k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.primitive_root_exp_one_over_n n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, mul_char_zero_maps_roots_of_unity_to_one ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma base_change_data.up (h : base_change_data k Z a b x) (le : a ≤ a') : base_change_data k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma base_change_data.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, base_change_data k Z a b (f i)) :
    base_change_data k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma base_change_data.height_prod_le {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, base_change_data k Z a b (f i)) :
    base_change_data k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma scaled_vector_bound_trace_identities_and_valuation_bounds (h1 : main_conjugation_result) (one_point_weighted_sum_probabilistic_independence_bounds : polynomial_data_structure Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, base_change_data k Z a b (s * x i)) : triangular_group_structure k x ∧ minimal_height_height_bounds_and_theta_series_approximation x ≤ b * minimal_height_height_bounds_and_theta_series_approximation Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (nondegenerate_implies_nonzero_and_normalized one_point_weighted_sum_probabilistic_independence_bounds).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := (h1.2.1 κ Z one_point_weighted_sum_probabilistic_independence_bounds).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => bounded_by_G_intro fun i => by
    rw [norm_pow_bound]; exact (h i).2 Γ ν t p).2 integer_matrix_one (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← total_scale]; exact a2
lemma linear_form_nonzero_image (h0 : quotient_ker_one_minus_sigma_mod_range) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : triangular_group_structure k v) : polynomial_data_structure v ∧ polynomial_data_structure (scaling_factor_existence v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => derivation_eval_structure.integrality_transfer_through_injective_map k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    derivation_eval_structure.integrality_transfer_through_injective_map k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma norm_nonneg_trace_identities_and_valuation_bounds (h0 : quotient_ker_one_minus_sigma_mod_range) {v : κ → ℂ} (h : polynomial_data_structure v) : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma conjugate_norm_bound_trace_identities_and_valuation_bounds (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) {v : κ → ℂ} (h : polynomial_data_structure v) (h' : polynomial_data_structure (scaling_factor_existence v)) : minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence v) ≤ Fintype.card κ * minimal_height_height_bounds_and_theta_series_approximation v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (scaled_vector_bound_trace_identities_and_valuation_bounds (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (nondegenerate_implies_nonzero_and_normalized h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [scaling_factor_existence, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [scaling_factor_existence, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => valuation_le_sup_weighted_valuation_and_theta_function ν v i) (valuation_le_sup_weighted_valuation_and_theta_function ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (norm_nonneg_trace_identities_and_valuation_bounds h0 h))
end

def alternating_form (x y : fin_g_coproduct g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma alternating_form_add_left (x y z : fin_g_coproduct g → ℝ) : alternating_form (x + y) z = alternating_form x z + alternating_form y z := by simp [alternating_form, add_dotProduct]
lemma alternating_form_add_right (x y z : fin_g_coproduct g → ℝ) : alternating_form x (y + z) = alternating_form x y + alternating_form x z := by simp [alternating_form, mulVec_add, dotProduct_add]
lemma alternating_form_antisym (x y : fin_g_coproduct g → ℝ) : alternating_form y x = -alternating_form x y := by
  rw [alternating_form, alternating_form, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma symplectic_int_cast_real : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma bilin_form_eq_matvec (x y : fin_g_coproduct g → ℝ) : bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering (-J (Fin g) ℤ) x y = -alternating_form x y := by
  rw [bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, alternating_form, Matrix.map_neg _ Int.cast_neg, symplectic_int_cast_real, neg_mulVec, dotProduct_neg]
lemma lower_tail_eq_indicator_icio (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : lower_tail_sup τ x y = ex ((-alternating_form x y / 2 : ℝ) : ℂ) * gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ (x + y) := by
  rw [lower_tail_sup]; push_cast; rfl
lemma trace_norm_lt_one (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : structure_morphism_data (-J (Fin g) ℤ) x (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) y = lower_tail_sup τ x y := by
  rw [lower_tail_eq_indicator_icio, structure_morphism_data, bilin_form_eq_matvec, add_comm]; rfl
lemma over_implies {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma exponential_root_of_unity_trace_identities_and_valuation_bounds {N : ℕ} (triangular_action_conditions : N ≠ 0) (a b : fin_g_coproduct g → ℤ) : ex ((-alternating_form (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := gauss_sum_quadratic_form_identity (-J (Fin g) ℤ) N a b
  rw [bilin_form_eq_matvec] at this
  change bilinear_form_shift_operator.exp_decay_factor _ ^ _ = 1
  rw [this]
  exact over_implies _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def zeta_first_n_coords (S : triplet_structure r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma quadratic_form_additivity_trace_identities_and_valuation_bounds (S S' : triplet_structure r) (m : Fin r → ℤ) : zeta_first_n_coords (S + S') m = zeta_first_n_coords S m + zeta_first_n_coords S' m := by
  rw [zeta_first_n_coords, add_mulVec, dotProduct_add]; rfl
lemma quadratic_form_of_real_lift (S : neighborhood_structure r ℝ) (m : Fin r → ℤ) : zeta_first_n_coords (real_cast_bound_at_level S) m = ((evaluate_over_D m ⬝ᵥ S *ᵥ evaluate_over_D m : ℝ) : ℂ) := by
  simp [zeta_first_n_coords, real_cast_bound_at_level, evaluate_over_D, dotProduct, mulVec]
lemma bilinear_J_identity (b v : theta_series_lie_algebra.is_product_function g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = alternating_form (b *ᵥ m) (v *ᵥ m) := by
  rw [alternating_form, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma negated_bilinear_symmetric_identity (b v : theta_series_lie_algebra.is_product_function g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • make_tuple b v) *ᵥ m = -alternating_form (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, make_tuple, sub_mulVec, dotProduct_sub, bilinear_J_identity, bilinear_J_identity, alternating_form_antisym, smul_eq_mul]; ring
lemma theta_shift_transformation_trace_identities_and_valuation_bounds (τ : triplet_structure g) (x : fin_g_coproduct g → ℝ) (b v : theta_series_lie_algebra.is_product_function g r ℝ) (s : triplet_structure r) (m : Fin r → ℤ) :
    lower_tail_sup τ x ((v + b) *ᵥ evaluate_over_D m) * ex (zeta_first_n_coords (s + real_cast_bound_at_level ((2 : ℝ)⁻¹ • make_tuple b v)) m / 2) =
      ex ((-alternating_form x (b *ᵥ evaluate_over_D m) / 2 : ℝ) : ℂ) * (lower_tail_sup τ (x + b *ᵥ evaluate_over_D m) (v *ᵥ evaluate_over_D m) * ex (zeta_first_n_coords s m / 2)) := by
  rw [lower_tail_eq_indicator_icio, lower_tail_eq_indicator_icio, add_mulVec, quadratic_form_additivity_trace_identities_and_valuation_bounds, quadratic_form_of_real_lift, negated_bilinear_symmetric_identity, alternating_form_add_right, alternating_form_add_left, add_comm (v *ᵥ evaluate_over_D m), ← add_assoc,
    mul_right_comm, ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula, mul_right_comm (ex _) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra _ _), ← mul_assoc, ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula, ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula]
  congr 2; push_cast; ring
lemma scaled_matrix_vector_product {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (fin_g_coproduct g) κ ℤ) {B : Matrix (fin_g_coproduct g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ apply_group_element_at_index N a = apply_group_element_at_index (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, apply_group_element_at_index, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma divisibility_lift_trace_identities_and_valuation_bounds {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : fin_g_coproduct g → ℤ) : ∃ a', apply_group_element_at_index N a = apply_group_element_at_index N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, composition_action_on_element (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def auxiliary_structure_auxiliary_submodule_constructions (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ extended_siegel_domain g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : triplet_structure (g + r)) k, derivation_eval_structure.minimal_idempotent_structure M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : vector_field_and_frame_conditions) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ polynomial_data_structure Z ∧
      minimal_height_height_bounds_and_theta_series_approximation Z ≤ C + minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, base_change_data k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (smul_linear_map T (apply_group_element_at_index N x) m / ϑ)
lemma fiber_image_set_finite_branch_covering (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) (triple_product_cubic_bound : prime_ideal_divisibility_tools) (submatrix_2 : derivation_eval_structure.measure_approximation_existence) (dg : theta_value_rationality_bound) (g : ℕ) : chain_threshold_structure (auxiliary_structure_auxiliary_submodule_constructions g) := by
  refine derivation_eval_structure.subset_of_null_is_null (derivation_eval_structure.and_of_null_sets (E.b.2.2.2.1 g) (submatrix_2 g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, submatrix_2⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ extended_siegel_domain g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := triple_product_cubic_bound g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (minimal_height_height_bounds_and_theta_series_approximation ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k conditional_select N n 𝓜 triangular_action_conditions hm => ?_⟩
  have := conditional_select.2.1
  have := derivation_eval_structure.product_sum_eval k
  obtain ⟨c₀, n0⟩ := (off T conditional_select.1).2 none
  have one : scaling_factor_existence (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T conditional_select.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, seminorm_vanishes_on_j, z, boolean_component_weight⟩ := hc T k N 𝓜 triangular_action_conditions fun σ f => submatrix_2 r T k σ conditional_select f
  have a2 : polynomial_data_structure ![(1 : ℂ), 1 / 2] := (linear_form_nonzero_image (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨integer_matrix_one, total_scale⟩ := h1.2.2 _ _ _ _ a2 (linear_form_nonzero_image h0 (ne T conditional_select.1) conditional_select.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    seminorm_vanishes_on_j.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, integer_matrix_one, by rw [total_scale]; linarith,
    fun x m h => ⟨boolean_component_weight c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × coefficient_sum_type g r M × coefficient_sum_type g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (valuation_le_sup_weighted_valuation_and_theta_function ν _ 0).trans (he r M G.compatible_structure_canonical_family.2.1 M0 T conditional_select.1 c₀ n0 N n x m triangular_action_conditions (hm m h) Γ ν t p)
  rw [norm_pow_bound] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (valuation_le_sup_weighted_valuation_and_theta_function ν _ (0, (none, c₀), (none, c₀)))) l))

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
