import Proofs.sup_valuation_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open Matrix Complex theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure four_theta_identity_degree_g unit_factor_two)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem trivial_property_of_type_with_witness (a1 : bilinear_form_shift_operator.tree_edge) (iterate_ack_four_le_ack_six : bilinear_form_shift_operator.height_bound_thue_siegel) : hypothesis_bundle_lie_algebra_height_and_submodule := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, structure_morphism_data E y θ ≠ 0 := fun y e => hb (by simpa [structure_morphism_data, ne_zero_graded_complex_eigenspace] using congrFun e (b - y))
  refine (iterate_ack_four_le_ack_six ι E J _ _ ((a1 ι E J).2.1 P θ T.jet_implies) ((a1 ι E J).2.1 (-P) θ T.jet_implies) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [structure_morphism_data, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [structure_morphism_data, structure_morphism_data, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem w_function_negation_symmetry (T : section_retraction_structure E J θ) (y p : ι → ℝ) : structure_morphism_data E (-y) θ (-p) = structure_morphism_data E y θ p := by
  rw [structure_morphism_data, structure_morphism_data, ← neg_add, T.even, alternating_bilinear_form_siegel_parabolic_covering, mulVec_neg, neg_dotProduct_neg, alternating_bilinear_form_siegel_parabolic_covering]

def psi_alpha (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := structure_morphism_data E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem base_case_trivial_2 (T : section_retraction_structure E J θ) (Q : four_theta_identity_degree_g g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (psi_alpha E θ S a * psi_alpha E θ S b * psi_alpha E θ S c * psi_alpha E θ S d) = ∑ h, s h * bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (unit_factor_two h) y.1) *
        (psi_alpha E θ S (a + y + (unit_factor_two h, 0)) * psi_alpha E θ S (b + y + (unit_factor_two h, 0)) * psi_alpha E θ S (c + y + (unit_factor_two h, 0)) *
          psi_alpha E θ S (d + y + (unit_factor_two h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, structure_morphism_data E (unit_factor_two h) θ (-p) = z * structure_morphism_data E (unit_factor_two h) θ p := fun h => by
    obtain ⟨z, integer_matrix_one, e⟩ := trace_identity_mod_N T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show apply_group_element_at_index 2 (fun i => -((h i : ℕ) : ℤ)) = -unit_factor_two h from funext fun i => by simp [apply_group_element_at_index, unit_factor_two, neg_div],
      show apply_group_element_at_index 2 _ = unit_factor_two h from funext fun i => by simp [apply_group_element_at_index, unit_factor_two]; ring] at e
    exact ⟨z, integer_matrix_one, fun p => by rw [← w_function_negation_symmetry T, neg_neg, e]; rfl⟩
  choose z integer_matrix_one total_scale using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, integer_matrix_one]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, admissible_from_relation⟩ ⟨fb, pb, graded_alg_hom_iterated⟩ ⟨A_factorial_bound, pc, map_ofReal_formula⟩ d ⟨successor_x, one_point_to_pair_snd, my⟩ e
  obtain rfl : d = (-(fa + fb + A_factorial_bound + successor_x + successor_x), -(pa + pb + pc + one_point_to_pair_snd + one_point_to_pair_snd), -(admissible_from_relation + graded_alg_hom_iterated + map_ofReal_formula + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + A_factorial_bound + successor_x + successor_x) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + one_point_to_pair_snd + one_point_to_pair_snd) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + A_factorial_bound)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + A_factorial_bound) + -(pd + fd)) = pa + one_point_to_pair_snd + (fa + successor_x) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + A_factorial_bound) - -(pd + fd)) = -(pb + one_point_to_pair_snd + (fb + successor_x)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + A_factorial_bound) - -(pd + fd)) = -(pc + one_point_to_pair_snd + (A_factorial_bound + successor_x)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + A_factorial_bound) + -(pd + fd)) = -(pd + one_point_to_pair_snd + (fd + successor_x)) by
      rw [h1, h2]; module] at this
  simp only [total_scale] at this
  simp only [psi_alpha, Prod.mk_add_mk, add_zero, ← h1, ← h2, structure_morphism_data, bilinear_form_shift_operator.exp_decay_factor, add_assoc (_ + one_point_to_pair_snd),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem sum_beta_bound {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : rule_entry ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem witt_trunc_lift : reduced_theta_data := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := base_case_trivial_2 T Q S
  have triangular_action_conditions : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (apply_group_element_at_index (4 * H * n) a.1, v *ᵥ evaluate_over_D a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (scaling_additive_bilinear_form_shift_operator _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (evaluate_over_D a.2) (evaluate_over_D b.2))) (funext fun j => Int.cast_add _ _))
  have delta_x_expansion_sum : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (apply_group_element_at_index (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (apply_group_element_at_index · (n • m)) (mul_comm _ n)).trans (composition_action_on_element n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [evaluate_over_D])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have delta_eq_difference : ∀ h : ι → Fin 2, apply_group_element_at_index (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = unit_factor_two h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [apply_group_element_at_index, unit_factor_two, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h_main_implication : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, U_linearity E θ (4 * H * n) v S a = psi_alpha E θ S (em a) := fun _ => rfl
  have double_submodule_via_product : ∀ a m, ∃ c, ν (U_linearity E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (U_linearity E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have good_point_struct : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, integer_matrix_one, e⟩ := trace_identity_mod_N T triangular_action_conditions (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ good_point_struct.ne')).2
      (Int.emod_lt_of_pos _ good_point_struct)⟩, ?_⟩
    simp only [U_linearity, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, mul_char_zero_maps_roots_of_unity_to_one ν (by positivity) integer_matrix_one, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ good_point_struct.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have triple_product_of_t_minus_one_is_zero : ∀ c : ι → Fin (4 * H), U_linearity E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      definable_x E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, h_main_implication, delta_x_expansion_sum]; simp [psi_alpha, definable_x]
  have u4 : ∀ a, ∃ m, U_linearity E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, delta_x_expansion_sum, delta_eq_difference]
      simpa [psi_alpha, structure_morphism_data, ne_zero_graded_complex_eigenspace, add_assoc] using hh⟩
  have le : ∀ a m, ν (U_linearity E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      definable_x E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := double_submodule_via_product a m
    rw [map_div₀, e, ← map_div₀]
    exact valuation_le_sup_weighted_valuation_and_theta_function ν (fun c : ι → Fin (4 * H) => U_linearity E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      definable_x E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (valuation_le_sup_weighted_valuation_and_theta_function ν ![1, 1 / 2] 0)) _), le_trans (by simp [scaling_factor_existence, h0]) (valuation_le_sup_weighted_valuation_and_theta_function ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, psi_alpha, Prod.fst_neg, Prod.snd_neg, w_function_negation_symmetry T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (exists_norm_for_posdef ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← h_main_implication c]; exact e.symm⟩,
    bounded_by_G_intro fun c => triple_product_of_t_minus_one_is_zero c ▸ valuation_le_sup_weighted_valuation_and_theta_function ν (scaling_factor_existence _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (psi_alpha E θ S (em a + em y + (unit_factor_two h, 0)) *
      psi_alpha E θ S (em b + em y + (unit_factor_two h, 0)) * psi_alpha E θ S (em c + em y + (unit_factor_two h, 0)) *
        psi_alpha E θ S (em d + em y + (unit_factor_two h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, delta_x_expansion_sum, delta_eq_difference, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((sum_beta_bound p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (valuation_le_sup_weighted_valuation_and_theta_function ν ![1, 1 / 2] 1) g)
    have r1 := bilinear_form_shift_operator.D.unit_circle_char_power_rule E one_pos triangular_action_conditions (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index 1 _) _ / 2 = alternating_bilinear_form_siegel_parabolic_covering E (unit_factor_two h) (em y).1 by
      simp [alternating_bilinear_form_siegel_parabolic_covering, apply_group_element_at_index, unit_factor_two, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, mul_char_zero_maps_roots_of_unity_to_one ν four_ne_zero (s1 h), mul_char_zero_maps_roots_of_unity_to_one ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := double_submodule_via_product 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, triple_product_of_t_minus_one_is_zero] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (valuation_le_sup_weighted_valuation_and_theta_function ν _ (c₀, c)) le_rfl)⟩
    rw [scaling_factor_existence, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end theta_series_lie_algebra.lie_algebra_height_and_submodule.I
