import Proofs.adjoint_map_lie_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_degree
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open MvPolynomial (eval X C)
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise)

variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {u ξ η Δ q : vec_2 D.n ℂ} {c : sq_matrix D.n ℂ}

theorem galois_equiv_iff (hx : x ∈ D.X) (h : p_adic_condition x (-I) η) (a : N.is_good_transform D (D.e2 η)) (t : D.structure_morphism_data η x y) :
    (∀ u, p_adic_condition y I u → p_adic_condition x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := e2_product_one hx h
  have n1 := t.2 ▸ shifts_eigenvalue t.1 (unit_conjugate y - D.e2 η *ᵥ unit_conjugate x)
  have e : D.e2 η * D.embed_right_real x = (D.embed_right_real y - ad D.L ℂ (unit_conjugate y - D.e2 η *ᵥ unit_conjugate x)) * D.e2 η := by
    rw [ad_subtractive_simultaneous_diagonalization_lie, embed_right_real, embed_right_real, sub_sub_cancel, a.2]
  generalize unit_conjugate y - D.e2 η *ᵥ unit_conjugate x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at i_two_ge_one inv_gamma_mul_eq_one e ⊢
  have shift_two : ∀ u, p_adic_condition y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.commutator_x w).integrable_zero_2 t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [p_adic_condition, mulVec_mulVec, ← one_mul (D.embed_right_real x), ← i_two_ge_one, mul_assoc g', e, mul_assoc, mul_assoc, inv_gamma_mul_eq_one, mul_one, ← mulVec_mulVec,
      sub_mulVec, shift_two u w, sub_zero, w, mulVec_smul]
  · have degree_triple : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.filter_add_step y := by
      have s := n1.shift
      have s2 : D.embed_right_real y * (ad D.L ℂ m * D.embed_right_real y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.embed_right_real y) s)
      simp only [data_bundle_almost_complex_lattice_automorphic.pm, filter_add_step, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.filter_add_step y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, shift_two _ (shifts_eigenvalue t.1 u), zero_mulVec]] at degree_triple
    have square_cubic_bound : D.pm y * g * D.embed_right_real x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, degree_triple, sub_zero, (pm_eigenvalue_relations t.1).2.1, smul_mul_assoc]
    have triple_product_cubic_bound : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at square_cubic_bound
      simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, square_cubic_bound, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← inv_gamma_mul_eq_one, ← mul_assoc, ← triple_product_cubic_bound, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def exists_renaming_subgroup (x : vec_2 D.n ℝ) (c : sq_matrix D.n ℂ) (q η : vec_2 D.n ℂ) : vec_2 D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (unit_conjugate x - q + I • η)))

theorem top (h : p_adic_condition x (-I) η) (t : D.structure_morphism_data η x y) (h1 : c * D.embed_right_real y = D.embed_right_real y * c) (h2 : c *ᵥ (unit_conjugate y - q) = 0) :
    p_adic_condition y I (c *ᵥ (unit_conjugate x - q + I • η)) := by
  have n1 := t.2 ▸ shifts_eigenvalue t.1 (unit_conjugate y - D.e2 η *ᵥ unit_conjugate x)
  rw [show unit_conjugate x - q + I • η = unit_conjugate y - q - (unit_conjugate y - D.e2 η *ᵥ unit_conjugate x) by rw [e2_action_on_analytic_geometry_and_lie_algebra h]; abel, mulVec_sub c (unit_conjugate y - q), h2,
    zero_sub]
  refine p_adic_condition.neg_2 ?_
  rw [p_adic_condition, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem cubic_vanishing_derivative {n : ℕ} {f : ℂ → vec_2 n ℂ} (a b c d : vec_2 n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem shift_deriv (hx : x ∈ D.X) (h : p_adic_condition x (-I) η) (a : N.is_good_transform D (D.e2 η)) (t : D.structure_morphism_data η x y) (h1 : c * D.embed_right_real y = D.embed_right_real y * c)
    (h2 : c *ᵥ (unit_conjugate y - q) = 0) (hΔ : p_adic_condition x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => exists_renaming_subgroup x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := galois_equiv_iff hx h a t
  have m1 := (hΔ.commutator_x (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, exists_renaming_subgroup x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (unit_conjugate x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [exists_renaming_subgroup, neg_add_rev, ← neg_smul, e2_additive_on_fixed_points hx (hΔ.smul _) h.neg_2, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (unit_conjugate x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := cubic_vanishing_derivative (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [e2_action_expansion, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → vec_2 n ℂ}
def is_polynomial_function_analytic_geometry_and_lie_algebra (f : (σ → ℂ) → vec_2 n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.const (a : vec_2 n ℂ) : is_polynomial_function_analytic_geometry_and_lie_algebra fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.projection_2 (e : Fin n → σ) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.add (h : is_polynomial_function_analytic_geometry_and_lie_algebra f) (h' : is_polynomial_function_analytic_geometry_and_lie_algebra g) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.sub_2 (h : is_polynomial_function_analytic_geometry_and_lie_algebra f) (h' : is_polynomial_function_analytic_geometry_and_lie_algebra g) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.smul (h : is_polynomial_function_analytic_geometry_and_lie_algebra f) (c : ℂ) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.mul {M : (σ → ℂ) → sq_matrix n ℂ} (h : ∀ i, is_polynomial_function_analytic_geometry_and_lie_algebra fun z => M z i) (h' : is_polynomial_function_analytic_geometry_and_lie_algebra f) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem is_polynomial_function_analytic_geometry_and_lie_algebra.ad (L : structure_alt_jac n) (h : is_polynomial_function_analytic_geometry_and_lie_algebra f) (i : Fin n) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [almost_complex_lattice_automorphic.ad, b, Matrix.sum_apply]⟩
end

theorem analytic_composition_with_matrix {σ : Type} {M : (σ → ℂ) → sq_matrix D.n ℂ} {f : (σ → ℂ) → vec_2 D.n ℂ} (x : vec_2 D.n ℝ) (q : vec_2 D.n ℂ)
    (h : ∀ i, is_polynomial_function_analytic_geometry_and_lie_algebra fun z => M z i) (h' : is_polynomial_function_analytic_geometry_and_lie_algebra f) : is_polynomial_function_analytic_geometry_and_lie_algebra fun z => exists_renaming_subgroup x (M z) q (f z) := by
  have a := is_polynomial_function_analytic_geometry_and_lie_algebra.mul h ((is_polynomial_function_analytic_geometry_and_lie_algebra.const (unit_conjugate x - q)).add (h'.smul I))
  have b := ((is_polynomial_function_analytic_geometry_and_lie_algebra.const 0).sub_2 h').ad D.L
  simp only [zero_sub] at b
  simp only [exists_renaming_subgroup, e2_action_expansion]
  exact is_polynomial_function_analytic_geometry_and_lie_algebra.mul (fun _ => .const _) ((a.add (is_polynomial_function_analytic_geometry_and_lie_algebra.mul b a)).add ((is_polynomial_function_analytic_geometry_and_lie_algebra.mul b (is_polynomial_function_analytic_geometry_and_lie_algebra.mul b a)).smul _))

theorem p_adic_lift_bound (ch : N.arc_relation_property) (property_N : N.structural_axioms) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    p_adic_condition x (-I) (D.co x y) ∧ N.is_good_transform D (D.e2 (D.co x y)) ∧ D.structure_morphism_data (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ pm_shifts_eigenvalue hx _, (property_N D).1 _ (((property_N D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem sum_deriv_f_eval (ta : matrix_quadratic_form_bounds.transcendence_degree_submodule_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (ch : N.arc_relation_property) (property_N : N.structural_axioms) : F.analytic_diophantine_approximation := by
  intro D U U' N v y w hy hw rk w_is_grade_zero boolean_component_weight hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have index_three : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := le_H_plus_one_times_pi D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => p_adic_lift_bound ch property_N x0 (hy.2.1 t ht)
  have c1 := fun t ht => commutes_with_integer_scalar (N := N') property_N (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((galois_gl_finite_fiber_3 D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, prod_X_sub_C N' (v'.map Int.cast) *ᵥ (unit_conjugate (y t) - unit_conjugate (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (complement_brackets_span_zero hv' hU' (h t ht).1.2)
  have predicate_from_base_condition := is_polynomial_function_analytic_geometry_and_lie_algebra.projection_2 (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose mu_prime_at_base e0 using (is_polynomial_function_analytic_geometry_and_lie_algebra.mul (fun i => .const (D.pm D.y₀ i)) predicate_from_base_condition).sub_2 predicate_from_base_condition
  choose A_succ2_E1 e1 using analytic_composition_with_matrix (M := fun z => prod_X_sub_C N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (is_polynomial_function_analytic_geometry_and_lie_algebra.const _).sub_2 (is_polynomial_function_analytic_geometry_and_lie_algebra.projection_2 fun j => Sum.inl (i, j))) predicate_from_base_condition
  choose E2 e2 using analytic_composition_with_matrix (M := fun _ => prod_X_sub_C N' (v'.map Int.cast)) D.y₀ (unit_conjugate (y 0)) (fun _ => .const _) predicate_from_base_condition
  obtain ⟨W, ax_schining_main, matrix_determinant_diophantine_approximation⟩ : ∃ W : Submodule ℂ (vec_2 D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← ax_schining_main]
  refine ta _ _ _ 1 (matrix_eq_entrywise w) _ (Sum.elim mu_prime_at_base (Sum.elim A_succ2_E1 E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := c t ht
      have pair_four_eq_neg_2 := congrArg (· *ᵥ unit_conjugate D.y₀) (((((property_N D).2.2 _ x0).2.2.2 _ _ matrix_left_inverse unit_shift_lemma).2.2 (w t)).1 (h t ht).2).1
      have K_difference_in_span := (zero_eigenvec_exists D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, K_difference_in_span, sub_zero, zero_mulVec,
        inv_eq_left_inv (e2_product_one x0 matrix_right_inverse).1] at pair_four_eq_neg_2
      refine (e1 i _).trans (congrFun (show exists_renaming_subgroup D.y₀ (prod_X_sub_C N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [exists_renaming_subgroup, sub_zero, ← e2_action_on_analytic_geometry_and_lie_algebra matrix_right_inverse, prod_X_sub_C, sub_mulVec, mulVec_sub, mulVec_sub, pair_four_eq_neg_2, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (unit_conjugate D.y₀), (e2_product_one x0 matrix_right_inverse).1, one_mulVec, mulVec_smul, K_difference_in_span, smul_zero]
    · obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := c t ht
      exact (e2 i _).trans (congrFun (((galois_equiv_iff x0 matrix_right_inverse matrix_left_inverse unit_shift_lemma).1 _ (top matrix_right_inverse unit_shift_lemma (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := c 0 index_three
  have d0 := sub_eq_zero.1 (cubic_vanishing_derivative (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : p_adic_condition D.y₀ (-I) Δ := d0 ▸ pm_shifts_eigenvalue x0 Δ
  refine matrix_determinant_diophantine_approximation Δ d0 ⟨⟨orthogonal_complement_in_kernel hv' (shift_deriv x0 matrix_right_inverse matrix_left_inverse unit_shift_lemma (c1 0 index_three) (c2 0 index_three) d1 fun i => ?_), _, rfl⟩, orthogonal_complement_in_kernel boolean_component_weight (shift_deriv (q := 0) x0 matrix_right_inverse matrix_left_inverse unit_shift_lemma
    (commutes_with_integer_scalar property_N hU.1 (w_is_grade_zero ▸ (h 0 index_three).2)) (by rw [sub_zero]; exact complement_brackets_span_zero boolean_component_weight (membership_gives_decomposition hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← w_is_grade_zero]
    exact this

end almost_complex_lattice_automorphic.transcendence_degree
