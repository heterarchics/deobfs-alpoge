import Proofs.local_injective_parametrization
import Proofs.bounded_homogeneous_matrix_bounds
import Proofs.cocycle_lie_ideal

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace bounded_lattice_approximation
open matrix_quadratic_form_bounds.F
variable {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ}

theorem P_holds_for_algebra_map {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := matrix_quadratic_form_bounds.poly_q.aeval_homogeneous_scaling_rank_dimension_growth h (RingHom.id ℂ) s x
theorem of_constant_weight (P : MvPolynomial κ ℂ) (c₀ : κ) {e : ℕ} (he : P.totalDegree ≤ e) : ∃ Q : MvPolynomial κ ℂ,
    Q.IsHomogeneous e ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ e * eval (fun c => x c / x c₀) P := by
  refine ⟨∑ k ∈ Finset.range (P.totalDegree + 1), MvPolynomial.X c₀ ^ (e - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (e - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans he)] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e1 : x = x c₀ • fun c => x c / x c₀ := funext fun c => (mul_div_cancel₀ _ hx).symm
    have e2 := P_holds_for_algebra_map (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e1] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans he)]
omit [Fintype κ] in
theorem mem_ideal_iff_eval_vanishes {c₀ : κ} {P : MvPolynomial κ ℂ} :
    P ∈ affine_substitution θ c₀ Y ↔ ∀ y ∈ Y, θ y c₀ ≠ 0 → eval (proportional_entries_from θ c₀ y) P = 0 := by
  simp only [affine_substitution, mem_vanishingIdeal_iff, Set.forall_mem_image, Set.mem_ofPred_eq, and_imp, aeval_eq_eval]

theorem brumerkraemer_bound (fill : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (a_9_le_g_r : matrix_quadratic_form_bounds.formal_implicit_function) (matrix_right_inverse : adjoin_range_T) (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) {𝒯 : Finset (Finset κ)} (monomial_to_poly : presentation_data_descent_data_frobenius_lifting X θ 𝒯)
    {m : ℕ} (sub : Y ⊆ X) (ne : Y.Nonempty)
    (divisor_x_is_variable : ∀ f ∈ theta_specialization θ, ∀ f' ∈ theta_specialization θ, (∀ y ∈ Y, f y * f' y = 0) → (∀ y ∈ Y, f y = 0) ∨ ∀ y ∈ Y, f' y = 0)
    (sat : ∀ y ∈ Y, ∀ x ∈ X, valid_params_probabilistic_independence_bounds (θ y) (θ x) → x ∈ Y)
    (rk : ∀ c₀ (q : Fin (m + 1) → MvPolynomial κ ℂ), ∃ R : MvPolynomial (Fin (m + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ affine_substitution θ c₀ Y)
    (cl : ∀ c₀, ∀ T ∈ 𝒯, ∀ x ∈ closure (proportional_entries_from θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}), ∏ i ∈ T, x i ≠ 0 →
      x ∈ proportional_entries_from θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0})
    (derivative_injectivity : ∀ c₀, ∀ x ∈ proportional_entries_from θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}, ∃ (Φ : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, Φ w ∈ proportional_entries_from θ c₀ '' {y ∈ Y | θ y c₀ ≠ 0}) :
    matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) Y ∧ matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) Y = m := by
  have sz := (matrix_left_inverse A κ X θ 𝒯 monomial_to_poly).1 Y sub ne divisor_x_is_variable
  have e : {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ Y, f y = 0) → f τ = 0} = Y := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ⟨sub hy, fun f _ h => h y hy⟩
    obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (monomial_to_poly.ne x hx.1)
    obtain ⟨T, hT, hc⟩ := monomial_to_poly.Z_F_family x hx.1
    have idempotent_commutes_with_a : affine_substitution θ c₀ {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ Y, f y = 0) → f τ = 0} = affine_substitution θ c₀ Y := by
      ext P
      rw [mem_ideal_iff_eval_vanishes, mem_ideal_iff_eval_vanishes]
      refine ⟨fun h y hy => h y ⟨sub hy, fun f _ h => h y hy⟩, fun h z hz z0 => ?_⟩
      obtain ⟨Q, hQ, modular_e4⟩ := of_constant_weight P c₀ le_rfl
      have := hz.2 _ ⟨_, _, (isHomogeneous_X ℂ c₀).mul hQ, fun _ => trivial, rfl⟩ fun y hy => by
        by_cases y0_in_domain_X : θ y c₀ = 0
        · simp [y0_in_domain_X]
        · rw [map_mul, modular_e4 _ y0_in_domain_X]; exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (h y hy y0_in_domain_X))
      rw [map_mul, eval_X, modular_e4 _ z0] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left z0)).resolve_left (pow_ne_zero _ z0)
    have pr := (((matrix_left_inverse A κ X θ 𝒯 monomial_to_poly).2 c₀).1 _ sz ⟨x, hx, h0⟩).1
    rw [idempotent_commutes_with_a] at pr
    have ev : ∀ z : κ → ℂ, eval z (∏ i ∈ T, MvPolynomial.X i) = ∏ i ∈ T, z i := fun z => by simp
    obtain ⟨y, hy, eval_mv_poly_map⟩ := fill κ _ (∏ i ∈ T, MvPolynomial.X i) m _ pr rfl (rk c₀)
      (fun z hz h => cl c₀ T hT z hz (ev z ▸ h)) (fun z hz _ => derivative_injectivity c₀ z hz) (proportional_entries_from θ c₀ x)
      (mem_zeroLocus_iff.2 fun P hP => by
        rw [aeval_eq_eval]; exact mem_ideal_iff_eval_vanishes.1 (idempotent_commutes_with_a.symm.le hP) x hx h0)
      (by rw [ev]; exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 hc i hi) h0)
    have h1 : θ x c₀ ≠ 0 := h0
    refine sat y hy.1 x hx.1 ⟨θ x c₀ / θ y c₀, div_ne_zero h1 hy.2, funext fun c => ?_⟩
    have : θ y c / θ y c₀ = θ x c / θ x c₀ := congrFun eval_mv_poly_map c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ h1]
  rw [e] at sz
  obtain ⟨y, hy⟩ := ne
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (monomial_to_poly.ne y (sub hy))
  have le := (matrix_right_inverse κ _ (((matrix_left_inverse A κ X θ 𝒯 monomial_to_poly).2 c₀).1 _ sz ⟨y, hy, h0⟩).1).1
  refine ⟨sz, ((proj_second_component A κ X θ 𝒯 monomial_to_poly).2 Y c₀ sz ⟨y, hy, h0⟩).trans (le_antisymm (Nat.le_of_not_lt fun h => ?_) ?_)⟩
  · obtain ⟨j, hj⟩ := (le (m + 1)).1 h
    obtain ⟨R, a, b⟩ := rk c₀ fun i => MvPolynomial.X (j i)
    exact a (hj R (by rw [rename_eq]; exact b))
  · obtain ⟨Φ, r, a, -, b, c, d⟩ := derivative_injectivity c₀ _ ⟨y, ⟨hy, h0⟩, rfl⟩
    obtain ⟨j, hj⟩ := a_9_le_g_r m κ Φ r a b c
    refine (le m).2 ⟨j, fun R hR => hj R fun w hw => ?_⟩
    obtain ⟨z, hz, int_weight_to_lie⟩ := d w hw
    have := mem_ideal_iff_eval_vanishes.1 hR z hz.1 hz.2
    rwa [eval_rename, int_weight_to_lie] at this

theorem property_transfer_bounded_lattice_approximation (h : F.bounded_linear_independence_cardinality_center_axioms_and_special_points) : F.nonvanishing_multivariate_polynomial_condition := by
  intro D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed b U y c₀ n q
  obtain ⟨C, hC⟩ := h D M U y m0 ad_J_is_idempotent_cubed n
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := b.full
  generalize D.product_height U y = m at q hC ⊢
  obtain ⟨e, he⟩ : ∃ e, ∀ i, (q i).totalDegree ≤ e :=
    ⟨∑ i, _, fun i => Finset.single_le_sum (f := fun i => (q i).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  obtain ⟨d, hd⟩ : ∃ d, d = C * (k * ((m + 1) * e) + 1) ^ m := ⟨_, rfl⟩
  choose Q hQ modular_e4 using fun α : Fin (m + 1) → Fin (d + 1) => of_constant_weight (∏ i, q i ^ (α i : ℕ)) c₀ (e := (m + 1) * (d * e))
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (d * e) fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.lt_succ_iff.1 (α i).2) (he i))).trans (by simp)))
  have dep : ¬LinearIndependent ℂ fun α (x : D.shifted_set U y) => eval (θ x) (Q α) := fun li => by
    have := hC _ _ (fun α x => eval (θ x) (Q α)) (fun α => (triple_y_one_one_y_inv _ _).2 ⟨Q α, hQ α, fun _ _ => rfl⟩) li
    have a : k * ((m + 1) * (d * e)) + 1 ≤ (k * ((m + 1) * e) + 1) * (d + 1) := by nlinarith [Nat.zero_le (k * ((m + 1) * e))]
    have c := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a m))
    rw [mul_pow, ← mul_assoc, ← hd, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at c
    exact absurd (Nat.le_of_mul_le_mul_right c (by positivity)) (by omega)
  obtain ⟨c, hc, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 dep
  let t : (Fin (m + 1) → Fin (d + 1)) → Fin (m + 1) →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun i => α i
  have sc_inv_lam_pow_c : Function.Injective t := fun α β h => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  refine ⟨∑ α, monomial (t α) (c α), fun z => h0 ?_, fun x hx x0 => ?_⟩
  · have := congrArg (fun P => P.coeff (t α₀)) z
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sc_inv_lam_pow_c.eq_iff] using this
  · have := congrFun hc ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, modular_e4 _ _ x0, mul_left_comm (c _),
      ← Finset.mul_sum] at this
    refine Eq.trans ?_ ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ x0))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), map_mul, algebraMap_eq, eval_C]
    rfl
end bounded_lattice_approximation

end almost_complex_lattice_automorphic
