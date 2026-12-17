import Proofs.theta_abelian_heights
import Proofs.eval2_homogeneous_scaling
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open MvPolynomial ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry generic_point_structure eval2_polynomial_scaling_and_analytic_bounds
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem eval2_polynomial_scaling_and_analytic_bounds.nat_coe_le_top (s : symmetric_positive_definite_imaginary W) (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * to_int_finsupp 4 W v b = 0) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [to_int_finsupp, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (scaled_y0 b) (lattice_span l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (scaled_y0 b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, zero_eq_zero_theta_exponential_symmetry, this, mul_zero, Complex.ofReal_zero, ex_zero]
      map_mul' := fun l l' => by rw [toAdd_mul, isogeny_addition_formula, sym_add_right_theta_exponential_symmetry, mul_add, Complex.ofReal_add, ex_additive_law] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (scaled_y0 b) (lattice_span l) - sym (scaled_y0 b') (lattice_span l) = m := fun l => ex_eq_one_implies_integer_complex_exponential_fundamentals (mul_right_cancel₀ (exp_complex_nonzero ((2 * sym (scaled_y0 b') (lattice_span l) : ℝ) : ℂ)) (by
      rw [one_mul, ← ex_additive_law, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [embedding_second_component] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [embedding_first_component] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (dense_nonzero_theta_shift s (scaled_y0 b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic W) w) (funext fun l => by
    have q := z' (w + lattice_span l.toAdd)
    simp only [theta_quasi_periodicity_complex_exponential_fundamentals s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (exp_complex_nonzero (-(sym (lattice_span l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * ring_automorphism_lifting.K.sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic W) w * ex ((2 * sym (scaled_y0 b) (lattice_span l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (exp_complex_nonzero _) (add_comm (scaled_y0 b) w ▸ hw))

theorem differentiable_division_implies_base_property (differentiable_division_holds : theta_abelian_variety_heights.differentiable_division) : theta_abelian_variety_heights.base_property_specialization := by
  intro h e W c₀ ε θ ex_mem_degree_sum T _ x τ ρ matrix_factorization_consequence
  have s := ex_mem_degree_sum.sg
  obtain ⟨π, hπ⟩ := s.lift_equiv_from_images
  have coeff_map_sum : ∀ z, ∃ v, affine_transform W v = z := fun z => hπ ▸ π.surjective z
  have variable_inr : AnalyticOnNhd ℂ (discrete_gaussian_lattice 4 W) Set.univ :=
    analytic_on_mth_order_derivative (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have sup_valuation_of_finite_family : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ to_int_finsupp 4 W v = t • (e ∘ x a) := fun a v q => (matrix_factorization_consequence.val a v q).imp fun t k =>
    ⟨fun z => s.vector_x_one_ne_zero (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • to_int_finsupp 4 W v := fun a q => by
    obtain ⟨v, ratio_le_sum_cross⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := sup_valuation_of_finite_family a v ratio_le_sum_cross.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have height_data_distance : DenseRange (replace_form : pair_of_rational_vectors (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have vanishing_lifting : ∀ P, divisibility_at_point x P ↔ ∀ (t : ℂ) z, eval₂ e (t • discrete_gaussian_lattice 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := coeff_map_sum z
    have bound_card_product_function_space : Continuous fun v => eval₂ e (t • discrete_gaussian_lattice 4 W (affine_transform W v)) P :=
      (and_of_pred e (Y := fun z => t • discrete_gaussian_lattice 4 W z) (fun p _ => (variable_inr p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (affine_transform W))
    refine height_data_distance.induction_on v (isClosed_eq bound_card_product_function_space continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := sup_valuation_of_finite_family _ _ (matrix_factorization_consequence.tor a)
    rw [s.gaussian_power_formula] at k
    rw [(eq_inv_smul_iff₀ (exp_complex_nonzero _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.gaussian_power_formula, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (join_adjoin_refinement e variable_inr P P' ((vanishing_lifting _).1 q)).imp (vanishing_lifting _).2 (vanishing_lifting _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := eval2_polynomial_scaling_and_analytic_bounds.one_2 p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (nat_coe_le_top s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (vanishing_lifting _).1 q (ex ((4 : ℕ) ^ 2 * (cast_to_complex v.1 ⬝ᵥ affine_transform W v))) (affine_transform W v)
    rw [← s.gaussian_power_formula, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := F_b_relation e (differentiable_division_holds h) variable_inr P P' n c (fun a => nz ((vanishing_lifting _).2 a)) hc ((vanishing_lifting _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (cast_to_complex v.1 ⬝ᵥ affine_transform W v)) * r (affine_transform W v) := ⟨_, rfl⟩
  have good_pair_condition_algebraic_independence_heights_3 : ∀ (t : ℂ) v, eval₂ e (t • to_int_finsupp 4 W v) P = R v * (t * eval₂ e (t • to_int_finsupp 4 W v) P') := fun t v => by
    rw [s.gaussian_power_formula, smul_smul, r2, hR]; ring
  have sign_order_encard_bounds : Continuous R := structure_differentiable_at_zero.continuous_2 (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have galois_root_adjoin : ∀ l v, R (v + lattice_span l) = ex ((4 : ℕ) ^ 2 * sym v (lattice_span l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (lattice_span l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + lattice_span l) by fun_prop) (c1.mul sign_order_encard_bounds) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • discrete_gaussian_lattice 4 W (affine_transform W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (exp_complex_nonzero _)).2 (s.gaussian_power_formula 4 v).symm, smul_smul] at m
    have var_index_eq := exp_complex_nonzero ((4 : ℕ) ^ 2 * sym v (lattice_span l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (exp_complex_nonzero ((4 : ℕ) ^ 2 * (cast_to_complex v.1 ⬝ᵥ affine_transform W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (cast_to_complex v.1 ⬝ᵥ affine_transform W v)))⁻¹ = u at t0 m'
    have a := good_pair_condition_algebraic_independence_heights_3 (u * (ex ((4 : ℕ) ^ 2 * sym v (lattice_span l)))⁻¹) (v + lattice_span l)
    rw [s.gaussian_even_power_shift (by decide), mul_smul, inv_smul_smul₀ var_index_eq, good_pair_condition_algebraic_independence_heights_3, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + lattice_span l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ var_index_eq]
  have existence_of_z_v_t_pi : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.matrix_image (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : affine_transform W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • affine_transform W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : cast_to_complex (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • cast_to_complex a.1 := funext fun i => by simp [cast_to_complex]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ existence_of_z_v_t_pi, galois_root_adjoin, ← mul_assoc, ← ex_additive_law, sym_smul_left_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, ex_zero, one_mul]) _ _ ?_
      push_cast
      ring
  have hilbert_irreducibility_degree3 : ∀ v, R v = ∑ b, γ b * to_int_finsupp 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ existence_of_z_v_t_pi, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := tensor_extraction e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, good_pair_condition_algebraic_independence_heights_3, ← k, ← ev, hilbert_irreducibility_degree3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * to_int_finsupp 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end theta_abelian_variety_heights.P
