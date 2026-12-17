module
public import Proofs.eisenstein_modular_forms
public import Proofs.whittaker_sum_bound
public import Proofs.eta_quotient_bounds
public import Proofs.summable_matrix_counting
public import Proofs.sl2z_modular_action_preservation
public import Proofs.sl2_mod_p_lifting
import all Proofs.modular_j_function_bounds
import all Proofs.modular_form_discriminant_2

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p} {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → teichmuller_ring p}
  {m : subgroup_type p → Fin r → Fin r → teichmuller_ring p} {R : subgroup_type p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {W : Sub p} {i y : ℕ} {τ w : ℍ}

theorem orbit_count_bound_sl2 (X : mat2_zmod_p p) {K : ℝ} (h : #{A | A ∈ W ∧ A.det = X.det} ≤ K) :
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 ∈ W} : ℝ) ≤
      Fintype.card SL(2, ZMod p) ^ 2 * (2 * K / p ^ 3 + if X = 0 then 1 else 0) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have K0 := (Nat.cast_nonneg _).trans h
  split_ifs with e
  · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_of_eq_of_le (by rw [Fintype.card_prod, Nat.cast_mul, sq]) (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  refine le_trans ?_ ((sum_le_card_nsmul {A | A ∈ W ∧ A.det = X.det} (fun A => (#{z : SL(2, ZMod p) × SL(2, ZMod p) |
    z.1.1 * X * (z.2⁻¹).1 = A} : ℝ)) _ fun A _ => (le_div_iff₀ (by positivity)).2 (ef e A).2).trans
    ((nsmul_eq_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun z a => ?_) card_biUnion_le
  exact mem_biUnion.2 ⟨z.1.1 * X * (z.2⁻¹).1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by
    rw [det_mul, det_mul, z.1.2, (z.2⁻¹).2, one_mul, mul_one]⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem psi_invariance_under_right_mult (g u : SL(2, ZMod p)) : u.1 * twisted_character_action_eisenstein_series_modular_forms ψ (g * u, 1) = twisted_character_action_eisenstein_series_modular_forms ψ (g, 1) := by
  rw [twisted_character_action_eisenstein_series_modular_forms, twisted_character_action_eisenstein_series_modular_forms, subgroup_type.mixed_assoc_left_right, subgroup_type.mul_assoc_left, ← Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

variable (H : good_coefficient_system (i, y) N₀ m₀ c F) (parameter_y_at_least_one : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.submodule_predicate_via_naturals (i, y))
include H parameter_y_at_least_one hy hψ

omit H in
theorem sqrt_y_between_one_and_p : 1 ≤ √y ∧ √y ≤ p := ⟨le_sqrt_of_sq_le (by exact_mod_cast parameter_y_at_least_one), sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
  exact_mod_cast hy.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by rcases hψ.2 with a | a <;> have := a.1 <;> omega))⟩⟩

theorem coefficient_bound_for_lattice_point {k : ℕ} (hk : 1 ≤ k) {x : ℕ × ℕ × ℕ} (hx : x ∈ factorization_triples k) :
    ((24 * trace_sum_x c (twisted_character_action_eisenstein_series_modular_forms ψ) !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℝ) ≤ 48 * N₀ * Fintype.card SL(2, ZMod p) ^ 2 *
      (4 / p ^ (4 - i) * exp (-(k : ℝ) / √y) + 4 * y / p ^ 4 * exp (-(k : ℝ) / (p * (p / √y))) + 2 * y / p ^ 3 *
        (if p ∣ k then exp (-(k : ℝ) / (p * (p / √y))) else 0) +
        2 * if p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 then exp (-(k : ℝ) / p ^ 2) else 0) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  obtain ⟨s1, s2⟩ := sqrt_y_between_one_and_p parameter_y_at_least_one hy hψ
  have z : subgroup_map p (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = 0 ↔ p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, ZMod.natCast_eq_zero_iff]; tauto
  have d : (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate.det = k := by simp [← (mem_filter.1 hx).2.1, mul_comm]
  simp only [trace_sum_x, ← z]
  generalize (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = X at d
  have r := fun z => bounds_eisenstein_series_modular_forms H ((twisted_character_preserves_orbit_property hψ).1 z) (X := X) (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ => (r z).1))]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (r z).2) (by norm_num)).trans ?_
  simp only [twisted_character_action_eisenstein_series_modular_forms, whittaker_function_sl2_equivariance, ← mul_sum, sum_ite_singleton_eq_value (U := ψ), d, Int.cast_natCast]
  have c1 := orbit_count_bound_sl2 (subgroup_map p X) ((le_div_iff₀ (by positivity)).2 (det_fiber_cardinality_bound _ (.inr (inverse_unit_in_M hψ).1)))
  have c2 := orbit_count_bound_sl2 (W := matroid_structure_entropy_decomposition_determinant_2 ψ) (subgroup_map p X) (K := p ^ (4 - i) * (2 / p + if p ∣ k then 1 else 0)) (by
    rw [← show finrank (ZMod p) (matroid_structure_entropy_decomposition_determinant_2 ψ) = 4 - i by rw [orthogonal_complement_dim ψ, hψ.1]]
    split_ifs with e
    · exact (det_fiber_upper_bound _ _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    · exact ((le_div_iff₀ (by positivity)).2 (det_fiber_cardinality_bound _ (.inl (by
        rwa [modular_forms_core.H.reduction_mod_N_preserves_det, d, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])))).trans_eq (by ring))
  rw [hψ.1] at c1
  have drop_first_var_aeval : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e1 : exp (-(2 * π / √y * k)) ≤ exp (-(k : ℝ) / √y) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have e2 : exp (-(2 * π * √y / p ^ 2 * k)) ≤ exp (-(k : ℝ) / (p * (p / √y))) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have eval_rename_sum_inr_eq_aeval_map : exp (-(k : ℝ) / √y) ≤ exp (-(k : ℝ) / p ^ 2) := exp_le_exp.2 (by field_simp; nlinarith)
  have bounded_rational_projection_from_linear_map : y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y))) ≤ exp (-(k : ℝ) / p ^ 2) := (mul_le_of_le_one_left (exp_pos _).le
    (div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity))).trans (exp_le_exp.2 (by field_simp; linarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul e1 c1 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul e2 c2 (by positivity) (by positivity)) (by positivity))) (by positivity))
    (by norm_num)).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add_right (show (if subgroup_map p X = 0 then 1 else 0) *
      (exp (-(k : ℝ) / √y) + y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y)))) ≤ _ by split_ifs <;> linarith) _) (by positivity)))
  generalize exp (-(k : ℝ) / √y) = u
  generalize exp (-(k : ℝ) / (p * (p / √y))) = v
  rcases (hψ.2.imp And.left And.left : i = 3 ∨ i = 2) with rfl | rfl <;> split_ifs <;> field_simp <;> ring

theorem log_product_bound_eisenstein_series_modular_forms (hp : 37 ≤ p) (h : structure_pseudo_modular_data c m₀ N₀ (i, y) A r b β n m R) (hτ : main_arithmetic_geometry_results τ) (hw : main_arithmetic_geometry_results w) :
    log⁺ ‖∏ z, R (twisted_character_action_eisenstein_series_modular_forms ψ z) τ w‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (10 ^ 10 * N₀ * log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨s1, s2⟩ := sqrt_y_between_one_and_p parameter_y_at_least_one hy hψ
  have O := twisted_character_preserves_orbit_property hψ
  choose L₀ l₀ h_u0_le_u using fun z => bounded_norm_existence 0 c N₀ (twisted_character_action_eisenstein_series_modular_forms ψ z)
  choose L₁ l₁ hu₁ using fun z => existence_bounded_p_adic_root H hy (O.1 z)
  have q : ∀ {L : SL(2, ZMod p) × SL(2, ZMod p) → ℂ} {e : ℕ}, (∀ z, ‖L z‖ ≤ p ^ e) →
      log⁺ ‖∏ z, L z‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (e * log p) := fun a => by
    rw [norm_prod]
    exact (posLog_prod _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (a z)).trans_eq
      (by simp [posLog_pow, log_of_nat_eq_posLog, sq]))
  rw [h.prod_eq j_invariant_six_properties_conjunction.1 H O h_u0_le_u hu₁ fun _ => H.sl2z_transform_weight_factor, norm_mul, norm_mul, norm_prod (Icc 1 m₀)]
  refine (posLog_mul.trans (add_le_add (posLog_mul.trans (add_le_add (q l₀) (q l₁))) ((posLog_prod _ _).trans (sum_le_sum fun k hk =>
    (congrArg _ (norm_prod _ _)).trans_le ((posLog_prod _ _).trans (sum_le_sum fun x hx => ((congrArg _ (norm_pow _ _)).trans
    (posLog_pow _ _)).trans_le (mul_le_mul_of_nonneg_right (coefficient_bound_for_lattice_point H parameter_y_at_least_one hy hψ (mem_Icc.1 hk).1 hx) (eta_log_norm_nonneg x)))))))).trans ?_
  have exponential_size_bound : 1 ≤ p / √y := (one_le_div (by positivity)).2 s2
  have product_le_exponential : p / √y ≤ p := div_le_self (by positivity) s1
  have log_cubed_bound : ∀ b : ℝ, 1 ≤ b → b ≤ p * p → 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) ≤ b ^ 2 * (6 * 10 ^ 6 * log p) := fun b u v => by
    have := log_le_log (by positivity) (show 2 * b ≤ p ^ 3 by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg b)]
  have residual_vector : (0 : ℝ) < y := Nat.cast_pos.2 parameter_y_at_least_one
  have t1 := mul_le_mul_of_nonneg_left ((exponential_weighted_eta_sum_bound hτ hw s1 m₀).trans ((log_cubed_bound _ s1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right
    ((sq_sqrt residual_vector.le).trans_le (show (y : ℝ) ≤ p ^ (4 - i) by exact_mod_cast hy)) (by positivity)))) (show 0 ≤ 4 / (p : ℝ) ^ (4 - i) by positivity)
  have t2 := mul_le_mul_of_nonneg_left ((exponential_weighted_eta_sum_bound hτ hw (b := p * (p / √y)) (by nlinarith) m₀).trans (log_cubed_bound _ (by nlinarith) (by gcongr)))
    (show 0 ≤ 4 * y / (p : ℝ) ^ 4 by positivity)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left ((sum_of_rationals_divisible_by_D hτ hw hL exponential_size_bound m₀).trans (mul_le_mul_of_nonneg_left (log_cubed_bound _ exponential_size_bound (by nlinarith))
    (by positivity))) (show 0 ≤ 2 * y / (p : ℝ) ^ 3 by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (t1.trans_eq (c := 24 * 10 ^ 6 * log p) (by field_simp; ring))
    (t2.trans_eq (c := 24 * 10 ^ 6 * log p) (by rw [mul_pow, div_pow, sq_sqrt residual_vector.le]; field_simp; ring)))
    (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans_eq (c := 72 * 10 ^ 6 * log p ^ 2) (by rw [div_pow, sq_sqrt residual_vector.le]; field_simp; ring)))
    (mul_le_mul_of_nonneg_left (finset_sum_const (p := p) hτ hw m₀) two_pos.le))
    (show 0 ≤ 48 * N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 by positivity)
  refine (add_le_add_right (le_of_eq_of_le ?_ t) _).trans ?_
  · simp only [mul_sum (Icc 1 m₀), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp only [mul_zero, add_zero, sum_filter, mul_sum, ← sum_add_distrib] <;>
      exact sum_congr rfl fun x _ => by unfold bool_case_object; split_ifs <;> ring
  · have g : (0 : ℝ) ≤ N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL three_ne_zero) g, mul_le_mul_of_nonneg_left hL g,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)) g]

omit H parameter_y_at_least_one hy in
theorem cauchy_bounded_distance (h : structure_pseudo_modular_data c m₀ N₀ (i, y) A r b β n m R) (τ : ℍ) :
    (IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * N₀)) ∧
      IsBoundedAtImInfty fun z => R ψ z τ * ModularForm.discriminant z ^ (10 ^ 8 * N₀) := by
  have k := fun j => qparam_expansion_property.bounded_at_infty_discriminant_power (a := 10 ^ 8 * N₀) (h.expansion j) (h.pole.trans_eq (by ring))
  simp only [h.r_as_double_sum hψ, sum_mul]
  exact ⟨IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j') _).congr_left fun z => (mul_assoc _ _ _).symm,
    IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j) ((n : ℂ)⁻¹ * m ψ j j' * b j' τ)).congr_left fun z => by ring⟩

theorem size (hp : 37 ≤ p) (h : structure_pseudo_modular_data c m₀ N₀ (i, y) A r b β n m R) (τ₁ τ₂ : ℍ) :
    log ‖R ψ τ₁ τ₂‖ ≤ 10 ^ 30 * N₀ * (log⁺ ‖modular_j_invariant_ratio τ₁‖ + log⁺ ‖modular_j_invariant_ratio τ₂‖ + log p ^ 3) := by
  have O := (twisted_character_preserves_orbit_property hψ).1
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  obtain ⟨w, hw, h1⟩ := rel_inf_le hp (fun g => R (twisted_character_action_eisenstein_series_modular_forms ψ (g, 1)) τ₁) _ (fun g => ⟨(R_psi_mdifferentiable h (O _) τ₁).2.mul (hΔ.pow _),
    (cauchy_bounded_distance (O _) h τ₁).1⟩) fun g γ z => by
      have := (h.r_equivariance_under_sl2z _ 1 γ τ₁ z (O (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ, 1))).1
      rwa [show γ.1.map ((↑) : ℤ → ZMod p) * twisted_character_action_eisenstein_series_modular_forms ψ _ = _ from psi_invariance_under_right_mult g (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)] at this
  obtain ⟨v, boolean_component_weight, h2⟩ := rel_inf_le hp (fun k z => ∏ g, R (twisted_character_action_eisenstein_series_modular_forms ψ (g, k)) z w) (10 ^ 8 * N₀ * Fintype.card SL(2, ZMod p))
    (fun k => ⟨(mdiff_finset_prod fun g _ => (R_psi_mdifferentiable h (O _) w).1).mul (hΔ.pow _),
      (IsBigO.finsetProd (s := univ) fun g _ => (cauchy_bounded_distance (O (g, k)) h w).2).congr (fun z => by
        rw [prod_mul_distrib, prod_const, ← pow_mul, card_univ]) (by simp)⟩)
    fun k γ z => prod_congr rfl fun g _ => (h.r_equivariance_under_sl2z _ γ 1 z w (O _)).2.trans (congrArg (R · z w) (subgroup_type.mul_assoc_right _ _ _))
  have h3 := log_product_bound_eisenstein_series_modular_forms H parameter_y_at_least_one hy hψ hp h boolean_component_weight hw
  rw [Fintype.prod_prod_type_right] at h3
  replace h1 := h1 τ₂
  replace h2 := h2 τ₁
  rw [show twisted_character_action_eisenstein_series_modular_forms ψ (1, 1) = ψ by simp [twisted_character_action_eisenstein_series_modular_forms]] at h1
  have quaternion_complex_linear_matrix : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  push_cast at h1 h2
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  refine (le_max_right 0 _).trans (le_of_mul_le_mul_left (show G * G * log⁺ _ ≤ _ from ?_) (mul_pos quaternion_complex_linear_matrix quaternion_complex_linear_matrix))
  have g : (0 : ℝ) ≤ G * G * N₀ := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 quaternion_complex_linear_matrix.le, mul_nonneg g (posLog_nonneg (x := ‖modular_j_invariant_ratio τ₁‖)),
    mul_nonneg g (posLog_nonneg (x := ‖modular_j_invariant_ratio τ₂‖)), mul_nonneg g (pow_nonneg (log_natCast_nonneg p) 3)]

omit H parameter_y_at_least_one hy hψ in
theorem implies_main_property_eisenstein_series_modular_forms (hI : modular_forms_core.reduction_step_mod_p) : poincare_system_exists := fun p _ i y hp parameter_y_at_least_one hy => by
  obtain ⟨N, m₀, c, F, h0, h1, h2⟩ := hI p i y hp parameter_y_at_least_one hy
  have H := good_system_from_submodules h0 h1 h2
  have ht : (i, y) ≠ 0 := fun e => absurd (Prod.mk.inj e).2 (by omega)
  have E := invariance_property_under_sl2_action p _ _ _ c F hp ht H
  obtain ⟨r, b, β, n, m, R, h⟩ := main_existence_result_eisenstein_series_modular_forms p _ _ _ c F _ hp ht H (fun ψ a => Fin.forall_fin_two.2 ⟨whittaker_sum_bound (E ψ a).2 H parameter_y_at_least_one hy a,
    (E ψ a).1.trans_le (whittaker_sum_bound (E _ a.adjugate_2).2 H parameter_y_at_least_one hy a.adjugate_2)⟩) le_rfl
  exact ⟨N, _, r, b, β, n, m, R, h.toCore, fun U τ₁ τ₂ a => main_counting_estimate_eisenstein_series_modular_forms H a parameter_y_at_least_one hy τ₁ τ₂ _
    (h.sum_bounded_by_analytic_order_variant fourier_analytic_identities_hold H a τ₁ τ₂) (h.R_valence_bound_via_matrix_finset H hy (fun _ => H.sl2z_transform_weight_factor) a τ₁ τ₂),
    fun U τ₁ τ₂ a => size H parameter_y_at_least_one hy a hp h τ₁ τ₂⟩

end modular_forms_core.E
