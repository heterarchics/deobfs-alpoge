import Proofs.height_bound_statements
import Proofs.polynomial_coefficient_sums

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds Lift main_estimates_and_descent trivial_square_zero_spec)

namespace lift_valuation_inequality
open bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.auxiliary_singularity_bound

theorem rational_sqrt_t_bound {G G' : ℕ → ℕ} (hT : properties_algebraic_number_theory_minkowski) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * height_error_bound (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ height_error_bound (G' g) F := by
  obtain ⟨-, hmono, homogeneous_component_id, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (growing_fn_exp_lower_bound hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have h_y_in_ball : 4 ≤ y := le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ h_y_in_ball
      _ ≤ G y := le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := growing_fn_iterate_monotone hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : height_error_bound (G (2 ^ g)) F ≤ height_error_bound y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ height_error_bound y F := (Nat.cast_le.2 h2).trans (homogeneous_component_id y)
  have hC : ((4 : ℕ) : ℝ) * height_error_bound y F ≤ height_error_bound (4 * y) F := hmul y 4
  have hD : height_error_bound (4 * y) F ≤ height_error_bound (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end lift_valuation_inequality

open bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.auxiliary_singularity_bound lift_valuation_inequality in
theorem implication_chain_step_11_holds : lift_valuation_inequality := by
  intro hT G G' hL h_intro_3 h_intro_16 g n N Φ hN hhom homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_extra_15 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (h_extra_15 (fun _ => 1) (by simp)) none)
  have h_param_bound_4 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have homogeneous_poly_deriv_at_zero : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have h_j_bound_2 : elimination_height_bounds.choice_admissibility β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homogeneous_iff_homogeneous_single β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1.trans hg2.le),
      fun α => (coeff_natAbs_le_pow_height _ α).trans ((maxCoeffNatAbs_rename_le e Φ).trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have det_bound_divisibility : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (homogeneous_poly_deriv_at_zero none).trans_ne hx0
  have hv1 : ∀ s t, param_matrix w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have global_presentation_existence_conjecture_trivial : ∀ s (i : Unit), ∑ l, param_matrix w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [param_matrix, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [homogeneous_poly_deriv_at_zero, homogeneous_poly_deriv_at_zero, ← hc]
    simp only [w]
    field_simp
    ring
  rcases h_intro_16 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => h_j_bound_2) F x' (param_matrix w)
    ⟨house_zero_eq_zero_house_function_and_theta_polynomials, det_bound_divisibility, hv1, global_presentation_existence_conjecture_trivial⟩ with ⟨H, h_alg_indep_apply, ⟨⟨k, hk⟩, total_coeff_degree, hcoeff⟩, h_remaining_11⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := comm_ring_property_monotone_degree hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), h_alg_indep_apply, (weighted_homogeneous_iff_homogeneous_single _ H k).1 hk,
      ⟨total_coeff_degree.trans (h1.trans (hL.2 g)), ?_⟩, h_remaining_11⟩
    calc sum_nat_abs_coeffs_height_bounds_transfer H ≤ (G (2 ^ g) + 1) ^ (n + 1) := implies_germ_weight_and_complexity_bounds_2 H total_coeff_degree hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨std_index_map j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => param_matrix w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => param_matrix w s (std_index_map j t)).det
        rw [homogeneous_poly_deriv_at_zero, det_std_basis_eq_coord]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => param_matrix w s (.inl t)).det
        rw [map_neg, homogeneous_poly_deriv_at_zero, det_std_basis_identity, ← hc, mul_one]
    have card_frame_bound : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ main_estimates_and_descent (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, degree_pderiv _ (degree_bound_rename_injective e homogeneous_poly_eval_bound_galois_valuation_analytic_structure)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, degree_neg_height_degree_bounds_2 (degree_pderiv _ (degree_bound_rename_injective e homogeneous_poly_eval_bound_galois_valuation_analytic_structure))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := h_extra_15 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have h_bound_57 := h_intro_3 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f card_frame_bound hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at h_bound_57
    have log_height_comp := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => param_matrix w s (I.1 t)).det
    have h_claim : ∀ b, elimination_height_bounds.log_height_by_label β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have h_sum_bound_15 : ∑ s : Fin n, elimination_height_bounds.log_height_by_label β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => h_claim _
        _ = n * logHeight x' := by simp
    have h_sum_eq : ∑ b : Unit, elimination_height_bounds.log_height_by_label β x' b ≤ logHeight x' := by simpa using h_claim ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_height_sum_bound : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, elimination_height_bounds.log_height_by_label β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left h_sum_eq hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have h_n_inl : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have log_bound : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * height_error_bound (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := log_bound
      _ ≤ finrank ℚ F * height_error_bound (G' g) F := mul_le_mul_of_nonneg_left (rational_sqrt_t_bound hT hL g F) hd

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
