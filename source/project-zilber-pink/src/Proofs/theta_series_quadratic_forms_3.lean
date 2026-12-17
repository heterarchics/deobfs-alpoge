import Proofs.symplectic_form_int_cast

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds

variable {g r M : ℕ}

structure growth_data_sorting_network_permutation_bounds : Prop where
  choice_q_H_pi_bound : symplectic_action_axiom
  a2 : differential_order
  e7_weight_finset : integral_closure_valuation_2
  m1 : seminorm_axioms
  double_poly_map : symplectic_embedding_axioms
  ad_J_is_idempotent_cubed : orbit_decomposition_axioms
  galois_division_valuation : complex_conjugation_axioms
  hf : pushout_property
  bound_iterated : germ_valuation_axioms
  law : character_eigenvalue_prop

theorem frac_ring_poly_reflexive {κ : Type} (x : κ → ℂ) : valid_params_probabilistic_independence_bounds x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem frac_ring_poly_relation_is_symmetric {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem relation_trans_bounded_dependence_structure {κ : Type} {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem exp_power_rule (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def monomial_to_poly (o : optional_ordered_pair r) : Fin r → ℝ := int_to_real_matrix_map (indicator_index o)
def weighted_matrix_sum (S : triplet_structure r) (o : optional_ordered_pair r) : ℂ := construct_H_from_e (monomial_to_poly o) ⬝ᵥ S *ᵥ construct_H_from_e (monomial_to_poly o)
def digit_weighted_with_piecewise_gamma (j : Fin r) : optional_ordered_pair r := some ⟨(j, j), le_rfl⟩

theorem coefficient_formula_theta_series_quadratic_forms {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (o : optional_ordered_pair r) (c : separating_model_data g M) :
    co M T (o, c) = box_sum_over_finite_set M (delta_i T) (abs_ev T *ᵥ monomial_to_poly o) c * ex (weighted_matrix_sum (at_5 T) o / 2) := by
  rw [co_gaussian_formula hT, orientation_indicator_cast_commutes]; rfl

theorem embed_std_basis_eq_pi_single (j : Fin r) : monomial_to_poly (digit_weighted_with_piecewise_gamma j) = Pi.single j 1 := by
  funext k; simp [monomial_to_poly, int_to_real_matrix_map, indicator_index, digit_weighted_with_piecewise_gamma, Pi.single_apply]

theorem retraction_of_embed_std_basis (j : Fin r) : construct_H_from_e (monomial_to_poly (digit_weighted_with_piecewise_gamma j)) = Pi.single j 1 := by
  funext k; simp [construct_H_from_e, embed_std_basis_eq_pi_single, Pi.single_apply, apply_ite]

theorem quadratic_form_additive_theta_series_quadratic_forms (S S' : triplet_structure r) (o : optional_ordered_pair r) : weighted_matrix_sum (S + S') o = weighted_matrix_sum S o + weighted_matrix_sum S' o := by
  rw [weighted_matrix_sum, add_mulVec, dotProduct_add]; rfl

theorem quadratic_form_of_linear_map (A : neighborhood_structure r ℝ) (o : optional_ordered_pair r) : weighted_matrix_sum (real_cast_bound_at_level A) o = ((monomial_to_poly o ⬝ᵥ A *ᵥ monomial_to_poly o : ℝ) : ℂ) := by
  rw [dot_product_coe_complex_theta_series_quadratic_forms, matrix_vec_mul_coe_complex]; rfl

theorem prime_divisibility_matrix {D : triplet_structure r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = weighted_matrix_sum D (digit_weighted_with_piecewise_gamma i) ∨ ∃ o, 2 * D i j = weighted_matrix_sum D o - weighted_matrix_sum D (digit_weighted_with_piecewise_gamma i) - weighted_matrix_sum D (digit_weighted_with_piecewise_gamma j) := by
  have h0 : ∀ i, weighted_matrix_sum D (digit_weighted_with_piecewise_gamma i) = D i i := fun i => by simp [weighted_matrix_sum, retraction_of_embed_std_basis]
  have h1 : ∀ i j (h : i < j), weighted_matrix_sum D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : construct_H_from_e (monomial_to_poly (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, a, h.ne]
      · by_cases b : k = j
        · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, b, h.ne']
        · simp [construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, indicator_index, a, b]
    simp [weighted_matrix_sum, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem cross_block_lower_left (γ : matrix_over g ℚ) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) (i : fin_g_coproduct g) (j : Fin r) :
    six_zero_instance γ b c (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j))) = b i j := by simp [six_zero_instance, fromBlocks_2]

theorem block_lower_right_entry (γ : matrix_over g ℚ) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) (i j : Fin r) :
    six_zero_instance γ b c (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [six_zero_instance, fromBlocks_2]

namespace growth_data_sorting_network_permutation_bounds
variable (X : growth_data_sorting_network_permutation_bounds) {γ δ : multiplicative_submultiplicative (g + r)} {γ₀ : multiplicative_submultiplicative g} {b : is_product_function g r ℤ} {c : neighborhood_structure r ℚ} {T : triplet_structure (g + r)}
include X

theorem identity_satisfies_galois_action_height_bounds : fixes_low_vectors (1 : multiplicative_submultiplicative (g + r)) := let ⟨P, h⟩ := (X.double_poly_map g r).2.1; (h _).1 P.one_mem
theorem units_mul (h1 : fixes_low_vectors γ) (h2 : fixes_low_vectors δ) : fixes_low_vectors (γ * δ) :=
  let ⟨P, h⟩ := (X.double_poly_map g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem units_inv (h1 : fixes_low_vectors γ) : fixes_low_vectors γ⁻¹ := let ⟨P, h⟩ := (X.double_poly_map g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem group_action_preserves_subset (h : fixes_low_vectors γ) (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r := by
  rw [(X.choice_q_H_pi_bound _).1]; exact ((X.galois_division_valuation g r T hT).2.2.2 _ ((X.double_poly_map g r).2.2.1 γ h).1).1

theorem action_composition_group_action_height_bounds_2 (h : fixes_low_vectors γ) (h' : fixes_low_vectors δ) (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance (γ * δ).1 T = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 T) := by
  have e : omega_is_good (γ * δ).1 = omega_is_good γ.1 * omega_is_good δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.choice_q_H_pi_bound _).1, (X.choice_q_H_pi_bound _).1, (X.choice_q_H_pi_bound _).1, e]
  exact ((X.galois_division_valuation g r T hT).2.2.2 _ ((X.double_poly_map g r).2.2.1 δ h').1).2.2 _ ((X.double_poly_map g r).2.2.1 γ h).1

theorem gl_rep_one (T : triplet_structure (g + r)) : multiplicative_action_instance (1 : multiplicative_submultiplicative (g + r)).1 T = T := by
  have e : omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.choice_q_H_pi_bound _).1, e]; exact ((X.choice_q_H_pi_bound _).2.2.1 T).1

theorem action_preserves_galois_action_height_bounds_3 (γ₀ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance γ₀.1 τ ∈ symm_implies g := by
  rw [(X.choice_q_H_pi_bound _).1]; exact (((X.choice_q_H_pi_bound g).2.2.2 _ ((X.choice_q_H_pi_bound g).2.1 γ₀).1).2 τ hτ).1

theorem c_is_symmetric_from_decomposition (h : fixes_low_vectors γ) (e : omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.double_poly_map g r).1 ℚ).1 _).1 ((X.double_poly_map g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (cross_block_lower_left (omega_is_good γ₀.1) _ c i j).symm.trans (by rw [e', cross_block_lower_left])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((block_lower_right_entry (omega_is_good γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', block_lower_right_entry]))
  exact hc

theorem action_via_norm (h : fixes_low_vectors γ) (e : omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (b.map Int.cast) c) (hT : T ∈ extended_siegel_domain g r) :
    multiplicative_action_instance γ.1 T = scaled_y0 (multiplicative_action_instance γ₀.1 (delta_i T)) (toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x (b.map Int.cast))
      (at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T))) := by
  obtain ⟨a1, a2, -⟩ := (X.ad_J_is_idempotent_cubed g r).1 T hT
  have := ((X.ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ a2).2.2.2.2 _ ((X.choice_q_H_pi_bound g).2.1 γ₀).1 (b.map Int.cast) c (X.c_is_symmetric_from_decomposition h e)
  rwa [a1, ← e, ← (X.choice_q_H_pi_bound _).1, ← (X.choice_q_H_pi_bound _).1] at this

theorem transformed_coordinate_relations (h : fixes_low_vectors γ) (e : omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (b.map Int.cast) c) (hT : T ∈ extended_siegel_domain g r) :
    delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T) ∧ abs_ev (multiplicative_action_instance γ.1 T) = toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x (b.map Int.cast) ∧
      at_5 (multiplicative_action_instance γ.1 T) = at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T)) := by
  obtain ⟨-, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := (X.ad_J_is_idempotent_cubed g r).2.1 _ (X.action_preserves_galois_action_height_bounds_3 γ₀ (τ := delta_i T) hT.2)
    (toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x (b.map Int.cast))
    (at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T)))
    (((X.ad_J_is_idempotent_cubed g r).1 T hT).2.1.add (IsSymm.map (((X.c_is_symmetric_from_decomposition h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.action_via_norm h e hT]
  exact ⟨k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩

theorem local_analytic_representation (h : fixes_low_vectors γ) (e : omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) (b.map Int.cast) c) (hT : T ∈ extended_siegel_domain g r) (o : optional_ordered_pair r)
    (k : separating_model_data g M) : co M (multiplicative_action_instance γ.1 T) (o, k) =
      ex (prop_to_sign (b *ᵥ indicator_index o) / 2 + (label_set (b *ᵥ indicator_index o) (fintype_index k) : ℂ) / M + weighted_matrix_sum (real_cast_bound_at_level (map_to_real_x c)) o / 2) *
        box_sum_over_finite_set M (multiplicative_action_instance γ₀.1 (delta_i T)) (toR (omega_is_good γ₀.1) *ᵥ abs_ev T *ᵥ monomial_to_poly o) k * ex (weighted_matrix_sum (at_5 T) o / 2) := by
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := X.transformed_coordinate_relations h e hT
  have e1 : map_to_real_x (b.map Int.cast) *ᵥ monomial_to_poly o = int_to_real_matrix_map (b *ᵥ indicator_index o) := (mat_vec_mul_cast_commutes _ _).symm
  rw [coefficient_formula_theta_series_quadratic_forms (X.group_action_preserves_subset h hT), p1, p2, two_pow_le_ack_three, add_mulVec, e1, ← mulVec_mulVec, shift_integer_lattice, quadratic_form_additive_theta_series_quadratic_forms, quadratic_form_of_linear_map, quadratic_form_of_linear_map, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, quadratic_form_with_J_identity, e1, ← mulVec_mulVec, ← alternating_bilinear_form_siegel_parabolic_covering, mul_right_comm, ← exp_addition_formula,
    mul_right_comm, ← exp_addition_formula, smul_eq_mul]
  congr 2
  push_cast; ring

theorem existence_permutation_phase_factor (hM : 0 < M) (h2 : 2 ∣ M) (h : fixes_low_vectors γ) : ∃ (π : separating_model_data g M ≃ separating_model_data g M) (n : coefficient_sum_type g r M → ℤ),
    ∀ T ∈ extended_siegel_domain g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (multiplicative_action_instance γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.double_poly_map g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := projection_of_projection X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * prop_to_sign (b *ᵥ indicator_index k.1) + 4 * label_set (b *ᵥ indicator_index k.1) (fintype_index (π k.2)) +
    M * (indicator_index k.1 ⬝ᵥ c *ᵥ indicator_index k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (delta_i T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : weighted_matrix_sum (real_cast_bound_at_level (map_to_real_x ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((indicator_index o ⬝ᵥ c *ᵥ indicator_index o : ℤ) : ℂ) := by
    simp only [weighted_matrix_sum, construct_H_from_e, monomial_to_poly, int_to_real_matrix_map, real_cast_bound_at_level, map_to_real_x, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have matrix_right_inverse : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, exp_addition_formula]; ring
  rw [X.local_analytic_representation h e hT, H, coefficient_formula_theta_series_quadratic_forms hT, e1]
  refine matrix_right_inverse _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem theta_equivariance (hM : 0 < M) (h2 : 2 ∣ M) (h : fixes_low_vectors γ) {T' : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r)
    (hp : valid_params_probabilistic_independence_bounds (co M T) (co M T')) : valid_params_probabilistic_independence_bounds (co M (multiplicative_action_instance γ.1 T)) (co M (multiplicative_action_instance γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.existence_permutation_phase_factor hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, eval_poly_mv_at⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), eval_poly_mv_at, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem membership_characterization_galois_action_height_bounds (γ : multiplicative_submultiplicative (g + r)) :
    γ ∈ star_preserves_lie_bracket g r M ↔ fixes_low_vectors γ ∧ ∀ T ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (co M T) (co M (multiplicative_action_instance γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.identity_satisfies_galois_action_height_bounds, fun T _ => by rw [X.gl_rep_one]; exact frac_ring_poly_reflexive _⟩
  | mul γ δ _ _ h h' => exact ⟨X.units_mul h.1 h'.1, fun T hT => by
      rw [X.action_composition_group_action_height_bounds_2 h.1 h'.1 hT]; exact relation_trans_bounded_dependence_structure (h'.2 T hT) (h.2 _ (X.group_action_preserves_subset h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.units_inv h.1, fun T hT => frac_ring_poly_relation_is_symmetric ?_⟩
    have := h.2 _ (X.group_action_preserves_subset (X.units_inv h.1) hT)
    rwa [← X.action_composition_group_action_height_bounds_2 h.1 (X.units_inv h.1) hT, mul_inv_cancel, X.gl_rep_one] at this

theorem finite_conjugation_cover (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (multiplicative_submultiplicative (g + r)), ∀ γ, fixes_low_vectors γ →
    (∀ δ ∈ star_preserves_lie_bracket g r M, γ * δ * γ⁻¹ ∈ star_preserves_lie_bracket g r M) ∧ ∃ γ' ∈ G, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ star_preserves_lie_bracket g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : multiplicative_submultiplicative (g + r) // fixes_low_vectors γ} := ⟨⟨1, X.identity_satisfies_galois_action_height_bounds⟩⟩
  choose π n H using fun γ : {γ : multiplicative_submultiplicative (g + r) // fixes_low_vectors γ} => X.existence_permutation_phase_factor (M := M) hM h2 γ.2
  let d : {γ : multiplicative_submultiplicative (g + r) // fixes_low_vectors γ} → (separating_model_data g M ≃ separating_model_data g M) × (coefficient_sum_type g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.membership_characterization_galois_action_height_bounds δ).1 hδ
    have hi := X.units_inv h
    refine (X.membership_characterization_galois_action_height_bounds _).2 ⟨X.units_mul (X.units_mul h h1) hi, fun T hT => ?_⟩
    have hT' := X.group_action_preserves_subset hi hT
    have := X.theta_equivariance hM h2 h hT' (X.group_action_preserves_subset h1 hT') (h3 _ hT')
    rwa [← X.action_composition_group_action_height_bounds_2 h hi hT, mul_inv_cancel, X.gl_rep_one, ← X.action_composition_group_action_height_bounds_2 h h1 hT',
      ← X.action_composition_group_action_height_bounds_2 (X.units_mul h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.units_inv γ'.2
    refine ⟨γ'.2, (X.membership_characterization_galois_action_height_bounds _).2 ⟨X.units_mul hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, twisted_eval_hom⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.theta_equivariance hM h2 hi (X.group_action_preserves_subset γ'.2 hT) (X.group_action_preserves_subset h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← exp_int_one q, ← exp_addition_formula]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, twisted_eval_hom (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.action_composition_group_action_height_bounds_2 hi γ'.2 hT, inv_mul_cancel, X.gl_rep_one, ← X.action_composition_group_action_height_bounds_2 hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ →
    ∃ (π : optional_ordered_pair r → separating_model_data g M ≃ separating_model_data g M) (ζ : coefficient_sum_type g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ extended_siegel_domain g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (multiplicative_action_instance γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.compatible_structure_canonical_family.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [exp_power_rule, ← exp_int_one (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (separating_model_data g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.existence_permutation_phase_factor hM (dvd_trans ⟨2, rfl⟩ hG.compatible_structure_canonical_family.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, twisted_eval_hom⟩ := H T hT
  refine ⟨s, ?_, twisted_eval_hom⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.double_poly_map g r).2.2.1 γ h
  obtain ⟨π', ζ', integer_matrix_one, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (delta_i T) hT.2
  let ρ : Equiv.Perm (separating_model_data g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * rational_theta_series M (delta_i T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * rational_theta_series M (delta_i T) i ^ (8 * M ^ 2) := fun i => by
    have := twisted_eval_hom (none, i)
    rw [co_none_eq (X.group_action_preserves_subset h hT).1, co_none_eq hT.1, (X.transformed_coordinate_relations h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, integer_matrix_one, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * rational_theta_series M (delta_i T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * rational_theta_series M (delta_i T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.compatible_structure_canonical_family).2.2.2.1 (delta_i T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (separating_model_data g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.ad_J_is_idempotent_cubed g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end growth_data_sorting_network_permutation_bounds

end theta_series_lie_algebra.B
