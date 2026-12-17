import Proofs.transcendence_conditions

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_height_degree_bound
open MvPolynomial Set
open derivation_approximation_framework (tale_point_data full_data_transcendence_bounded_freeness quadratic_fourier_condition ht)
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)
open Fintype (card)

theorem norm_tuple (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (main_result_29 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (homogeneous_independent_count_bound : transcendence_main_conjectures.property_with_bound) (existence_result : transcendence_main_conjectures.transcendence_basis_coefficient_relations) : transcendence_main_conjectures.parametric_valuation_alternative := by
  obtain ⟨c, cc, hc⟩ := homogeneous_independent_count_bound
  refine ⟨fun s => c s * (2 * s + 1), ((pair_eliminate c fun s => 2 * s + 1).2 cc (Computable.succ.comp ((pair_eliminate (fun _ => 2) id).2 (.const 2) .id).2.1)).2.1, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D G_composition _ _ M bounded_integral_matrix x l u x1 _ _ _ algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics m m0 term_mul O b J π pd integer_valued_index_function un
  replace hc := hc s k K fg σ z D G_composition
  beta_reduce
  generalize c s = a at hc ⊢
  have block_map : ∀ {m m' w w' g g'}, full_data_transcendence_bounded_freeness D m w g → full_data_transcendence_bounded_freeness D m' w' g' → full_data_transcendence_bounded_freeness D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((height_function_diameter_properties_from_analyticity k K fg σ z D G_composition O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, full_data_transcendence_bounded_freeness D m w g → ∀ n, full_data_transcendence_bounded_freeness D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using block_map ih p
  have st : ∀ e m c g, full_data_transcendence_bounded_freeness D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (wronskian_2x2 D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
      ∃ g', full_data_transcendence_bounded_freeness D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
        O.valuation (x b ^ (c + 4 * card σ * e) * (wronskian_2x2 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
    induction e with
    | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
    | succ e ih =>
      intro m c g p q
      obtain ⟨g', p', q'⟩ := existence_result k K fg σ z D G_composition _ x O b J π m c e g x1 pd integer_valued_index_function un p q
      rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
      exact ih _ _ g' p' q'
  obtain ⟨g, g_at_base, poly_grade⟩ := fin_function_fin_equiv_combinatorics m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le term_mul.le
  obtain ⟨g', h_g_exists_3, h_fin_equiv⟩ := fin_function_fin_equiv_combinatorics m' (by omega)
  refine (lt_or_ge (O.valuation g) _).imp (fun lt j t' ht' => ?_) (st _ m s g poly_grade)
  clear st
  obtain ⟨index_three, weighted_assignment_eval, v, i, adjugate_times_eval, -⟩ := pd
  have height_data_distance := (valuation_extension_property_instance k K fg σ O v i adjugate_times_eval).1
  obtain ⟨kronecker_delta_index, iff, low⟩ := main_result_29 k K fg σ z D G_composition O _ height_data_distance.2 integer_valued_index_function
  rcases Nat.eq_zero_or_pos j with rfl | ring_int_embedding
  · rw [pow_zero]
    exact derivation_approximation_framework.pred_intersection_iff.1 ht' O height_data_distance
  obtain ⟨measurable_option_wrap, D', h_tangent_struct, -⟩ := integer_valued_index_function
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
    rw [← div_le_one₀ (pos index_three), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (weighted_assignment_eval l)
  have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
    ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
  have tm : (g * g' * u ^ (2 * s)) ^ j ∈ quadratic_fourier_condition D ((m + m') * ((2 * s + 1) * j)) := derivation_approximation_framework.pred_intersection_iff.2 fun U d => by
    have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have := gp (block_map (block_map poly_grade h_fin_equiv) (gp algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 (2 * s))) j U d
    beta_reduce at this
    rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
  rw [mul_assoc] at ht' ⊢
  obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => h_tangent_struct.tb.1.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le bounded_integral_matrix))
    _ x _ u b J algebraic_dependence_scaling_algebraic_dependence_bounds h_tangent_struct.tb.1 _ (by positivity) t' ht' _ tm
  replace hp := hp O height_data_distance.2
  rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (measurable_option_wrap i)), one_pow, ← mul_div_assoc,
    map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero g_at_base h_g_exists_3) (pow_ne_zero _ algebraic_dependence_scaling_algebraic_dependence_bounds.2.1)))), map_mul] at hp
  have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le dp).trans (low π un p p0))
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (a * (2 * s + 1)) un.1) (pow_ne_zero s index_three)) (pow_ne_zero m kronecker_delta_index)
  have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
  rw [map_div₀, div_le_iff₀ (pos n)] at a2
  have a3 := (iff _ _ _).1 (h_fin_equiv O height_data_distance)
  have a_le_t_minus_invR_times_J_with_Q := (iff _ _ _).1 (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 O height_data_distance)
  refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
  simp only [map_mul, map_pow, hb] at a2 a3 a_le_t_minus_invR_times_J_with_Q ⊢
  refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' a_le_t_minus_invR_times_J_with_Q _)) j).trans_eq ?_
  generalize wronskian_2x2 D _ = w
  simp only [← map_inv₀, ← map_pow, ← map_mul]
  refine congrArg O.valuation ?_
  rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
    π * π ^ (a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ index_three)]
  ring
end transcendence_main_conjectures.valuation_height_degree_bound
