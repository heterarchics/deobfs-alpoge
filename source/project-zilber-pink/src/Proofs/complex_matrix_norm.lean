import Mathlib
import Proofs.bilinear_bounded_estimate
import Proofs.fiber_extension_degree

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K bounded_height_finiteness.K.smoothness_algebra bounded_height_finiteness.K.bounded_function_algebra bounded_height_finiteness.K.test_function_smoothness Set Module Function
open zero_count_main (bracket_structure W pull theta_function_properties_trace_identities_and_valuation_bounds)

noncomputable def scaled_y0 (t : Bool) : ℂ →L[ℝ] ℝ := cond t Complex.imCLM Complex.reCLM

theorem monotone_in_c_independent_family_triangular_decomposition_3 (t : Bool) (z : ℂ) : ‖scaled_y0 t z‖ ≤ ‖z‖ := by
  cases t; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

variable {n : ℕ} {r : Type}

noncomputable def θ : (Fin n → Matrix r r ℂ) ≃ₗ[ℝ] (Fin n × r × r × Bool → ℝ) where
  toFun A q := scaled_y0 q.2.2.2 (A q.1 q.2.1 q.2.2.1)
  map_add' A B := funext fun q => map_add (scaled_y0 q.2.2.2) _ _
  map_smul' c A := funext fun q => map_smul (scaled_y0 q.2.2.2) c _
  invFun v i := Matrix.of fun a a' => ⟨v (i, a, a', false), v (i, a, a', true)⟩
  left_inv _ := rfl
  right_inv v := funext fun ⟨_, _, _, t⟩ => by cases t <;> rfl

variable [Fintype r]

theorem theta_norm_bound_smooth_fiber_analysis {A : Fin n → Matrix r r ℂ} {t : ℝ} (h0 : 0 ≤ t) (h : ∀ i a a', ‖A i a a'‖ ≤ t) : ‖θ A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg h0).2 fun _ => (monotone_in_c_independent_family_triangular_decomposition_3 _ _).trans (h _ _ _)

theorem bilinear_multiplication_with_norm_bound {y : ℝ} (hy : 4 * Fintype.card r ≤ y) :
    ∃ m : (Fin n × r × r × Bool → ℝ) →L[ℝ] (Fin n × r × r × Bool → ℝ) →L[ℝ] Fin n × r × r × Bool → ℝ,
      (∀ A B, m (θ A) (θ B) = θ (A * B)) ∧ ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖ := by
  have s : ∀ (u : Fin n × r × r × Bool → ℝ) i a a', ‖θ.symm u i a a'‖ ≤ 2 * ‖u‖ := fun u i a a' =>
    (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (norm_le_pi_norm u _) (norm_le_pi_norm u _)).trans (two_mul _).ge)
  have b : ∀ u v : Fin n × r × r × Bool → ℝ, ‖θ (θ.symm u * θ.symm v)‖ ≤ y * ‖u‖ * ‖v‖ := fun u v =>
    le_trans (theta_norm_bound_smooth_fiber_analysis (t := 4 * Fintype.card r * ‖u‖ * ‖v‖) (by positivity) fun i a a' => by
      rw [Pi.mul_apply, Matrix.mul_apply]
      refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (s u i a k) (s v i k a')).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring) (by gcongr)
  exact ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => θ (θ.symm u * θ.symm v))
    (fun _ _ _ => by rw [map_add, add_mul, map_add]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc, map_smul])
    (fun _ _ _ => by rw [map_add, mul_add, map_add]) fun _ _ _ => by rw [map_smul, mul_smul_comm, map_smul]) y b,
    fun _ _ => rfl, b⟩

theorem main_result_37 : bounded_coefficient_growth := by
  intro I _ _ L L' c b r μ _ _ _ G G' Ω ψ hb hc h hL hr hμ sc_from_growth h_omega_exists cone_membership_divisibility bG h_triangle_cond extract_witness_from_existential_bounded_field_degree_framework hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := pow_four_le_two_pow (hb.trans h1)
  have tower_one_lower_bound : bounded_height_finiteness.growth_param_conditions (2 ^ S) := Nat.pow_le_pow_right (n := 2) two_pos (hb.trans h1)
  have e1 : bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness (c + 4) S = bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness (c + 2 + 1) (2 ^ S) := (bounded_height_finiteness.polynomial_ring_hom_composition (c + 3) 1 S).symm
  generalize 2 ^ S = y at a tower_one_lower_bound e1
  have s : S * (S * (S * 2)) + S * S + 4 * S ≤ y := by
    nlinarith [show S ^ 4 = S * (S * (S * S)) by ring, Nat.mul_le_mul_right (S * (S * S)) (hb.trans h1),
      Nat.mul_le_mul_right (S * S) (hb.trans h1), Nat.mul_le_mul_right S (hb.trans h1)]
  have h_b_le_y : (b : ℝ) ≤ y := Nat.cast_le.2 (by omega)
  have conjugation_linear_map_matrix_conjugation_and_sylvester_2 := fun f hf => (hL f hf).1
  obtain ⟨m, m1, double_poly_map⟩ := bilinear_multiplication_with_norm_bound (n := n) (r := r) (y := y) (by exact_mod_cast (by omega))
  obtain ⟨F, f1, -, l_fixes_vector_c⟩ := extension_construction_with_vanishing hE conjugation_linear_map_matrix_conjugation_and_sylvester_2 (fun p => sc_from_growth p.1 p.2) e (fun x => θ fun i => G (x ∘ fun j => e (i, j)))
    (fun i p => ⟨Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (i, p.1, p.2, false)).prod
      (.proj (i, p.1, p.2, true))), fun _ => rfl⟩) hH hP
  have cG : ∀ i a a', ContDiff ℝ 1 fun x : κ → ℝ => G (x ∘ fun j => e (i, j)) a a' := fun i a a' =>
    (sc_from_growth a a' 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  have cc : ContDiff ℝ 1 fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j)) :=
    contDiff_pi.2 fun q => (scaled_y0 q.2.2.2).contDiff.comp (cG _ _ _)
  have col_dot_symm : ∀ x ζ : κ → ℝ, fderiv ℝ (fun x : κ → ℝ => θ fun i => G (x ∘ fun j => e (i, j))) x ζ = θ fun i => Matrix.of
      fun a a' => fderiv ℝ (fun y => G y a a') (x ∘ fun j => e (i, j)) (ζ ∘ fun j => e (i, j)) := fun x ζ => funext fun q => by
    rw [fderiv_parametric_family (cc.differentiable one_ne_zero x), HasFDerivAt.fderiv
      (f := fun x : κ → ℝ => θ (fun i => G (x ∘ fun j => e (i, j))) q) ((scaled_y0 q.2.2.2).hasFDerivAt.comp x
        ((cG q.1 q.2.1 q.2.2.1).differentiable one_ne_zero x).hasFDerivAt)]
    exact congrArg (scaled_y0 q.2.2.2) (pullback_fderiv (sc_from_growth _ _ 1) _ x ζ)
  have u1 : ∀ u, ∃ A, u = θ (n := n) (r := r) A := fun u => ⟨_, (θ.apply_symm_apply u).symm⟩
  refine (vanishing_of_matrix_power (y := y) (b := fun M => zero_count_main.iterated_power_tower_bounded_height_finiteness c (max M S)) (fun _ _ u => iterated_bound_succ le_rfl (max_le_max_right S u))
    ((main_inductive_statement_main.1 _ _ b _).1 y (by omega) (implies_smooth_degree_ge_two (preserved_under_map_smooth_fiber_analysis e hL) (by omega))) (complexity_bound_mapped_list h conjugation_linear_map_matrix_conjugation_and_sylvester_2 e h1 h3) (by omega) (by simp)
    (by omega) ?_ ?_ m (θ 1) (fun u v w => ?_) (fun u => ?_) (fun u => ?_) (theta_norm_bound_smooth_fiber_analysis zero_le_one fun i a a' => ?_) double_poly_map _
    (fun x => θ fun i => G' (x ∘ fun j => e (i, j)))
    (fun x ζ => θ fun i => ∑ j, ζ (e (i, j)) • Ω j (x ∘ fun j => e (i, j)))
    (fun (o : Option (Fin n × μ)) x => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) cc.contDiffOn
    (fun ζ => smooth_family_from_pointwise fun q => ?_) ?_ (fun x _ => ⟨?_, ?_, theta_norm_bound_smooth_fiber_analysis y.cast_nonneg fun i a a' => ((bG _).2 a a').1.trans h_b_le_y,
      theta_norm_bound_smooth_fiber_analysis y.cast_nonneg fun i a a' => ((bG _).2 a a').2.trans h_b_le_y, ?_, fun ζ => ?_, fun ζ => ?_⟩) F
    (vector_smoothness_degree_monotone f1 (by omega)) ⟨P, le_rfl, l_fixes_vector_c⟩).trans ?_
  · have := Nat.mul_le_mul h3 (Nat.mul_le_mul (hr.trans h1) (Nat.mul_le_mul_right 2 (hr.trans h1)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · have := Nat.mul_le_mul h3 (hμ.trans h1)
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (u1 u) (And.intro (u1 v) (u1 w))
    rw [m1, m1, m1, m1, mul_assoc]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, mul_one]
  · obtain ⟨A, rfl⟩ := u1 u
    rw [m1, one_mul]
  · rw [Pi.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · refine .congr (fun x _ => ?_) (poly_eval_coeff_decomposition Finset.univ fun j => bounded_scalar_mult_bounded_function_algebra
      ((ideal_pow_map_smooth e q.1 (h_omega_exists j q.2.1 q.2.2.1) (scaled_y0 q.2.2.2)).mono (by omega)) (ζ (e (q.1, j))))
    exact ((congrArg (scaled_y0 q.2.2.2) (Matrix.sum_apply _ _ _ _)).trans (map_sum _ _ _)).trans
      (Finset.sum_congr rfl fun j _ => map_smul (scaled_y0 q.2.2.2) _ _)
  · rintro (_ | w)
    exacts [.mono y.zero_le (.const 0), (mem_pow_implies_smooth e w.1 (h_triangle_cond w.2).1).mono (by omega)]
  · exact (m1 _ _).trans (congrArg θ (funext fun i => (bG _).1))
  · exact (m1 _ _).trans (congrArg θ (funext fun i => mul_eq_one_comm.1 (bG _).1))
  · rintro (_ | w)
    exacts [abs_zero.le.trans y.cast_nonneg, ((h_triangle_cond w.2).2 _).trans h_b_le_y]
  · rw [m1]
    refine (col_dot_symm x ζ).trans (congrArg θ (funext fun i => Matrix.ext fun a a' => ?_))
    rw [Pi.mul_apply, Finset.mul_sum, Matrix.sum_apply]
    refine (linear_map_expand_basis_smooth_fiber_analysis _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_smul_comm, Matrix.smul_apply, ← cone_membership_divisibility]
    rfl
  · obtain ⟨o, ho⟩ := Finite.exists_max fun o : Option (Fin n × μ) =>
      |fderiv ℝ (fun x : κ → ℝ => o.elim 0 fun w => ψ w.2 (x ∘ fun j => e (w.1, j))) x ζ|
    refine ⟨o, (col_dot_symm x ζ).symm ▸ theta_norm_bound_smooth_fiber_analysis (by positivity) fun i a a' => (extract_witness_from_existential_bounded_field_degree_framework _ _ a a').trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ => (congrArg abs (pullback_fderiv
      ((((zero_count_main.A.number_field_extension_bound_main.1 I L b b).2.2.2.2.2.2.2 hL).1 _ (h_triangle_cond l).1).1 1) _ x ζ)).ge.trans (ho (some (i, l))))
      b.cast_nonneg).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul h1 (hμ.trans h1)).trans (by omega))) (abs_nonneg _)
  have y0_in_domain_X : 65536 ≤ y := tower_one_lower_bound
  have t1 : (y ^ 12) ^ y ≤ bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 2 y := bounded_height_finiteness.up_pow_commutes (k := 0) (c := 1) tower_one_lower_bound (by norm_num)
    (bounded_height_finiteness.up tower_one_lower_bound (by norm_num) le_rfl) (pow_one _).ge
  have t2 : (y ^ 2) ^ (2 * y + 1) ≤ bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 2 y := bounded_height_finiteness.up_pow_commutes (k := 0) (c := 2) tower_one_lower_bound (by norm_num)
    (bounded_height_finiteness.up tower_one_lower_bound (by norm_num) le_rfl) (show _ ≤ y ^ 2 by nlinarith)
  rw [unfolding_x, unfolding_x, e1]
  refine bounded_height_finiteness.up (c := 2) tower_one_lower_bound (by norm_num) ((Nat.mul_le_mul (t1.trans (bounded_height_finiteness.iterated_op_monotone (by omega) y))
    ((bounded_height_finiteness.mono_right_2 c (max_le t2 (le_trans (by omega) (bounded_height_finiteness.iterate_extensive 2 y)))).trans_eq (bounded_height_finiteness.polynomial_ring_hom_composition c 2 y))).trans (sq _).ge)

end approximation_growth_bounds.smooth_fiber_analysis
