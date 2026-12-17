import Proofs.algebraic_independence_scaling
import Proofs.multiplier_growth_bound

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main)
open trivial_iteration_bounds (hom)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y₀ : vec_2 D.n ℝ}
  {η : vec_2 D.n ℝ → Fin r → ℂ} {𝒞 : vec_2 D.n ℝ → Prop}
theorem index_type_constructor (c : local_chart_structure_nonvanishing_interpolation D β cd) (it : galois_descent_framework.analytic_function_axioms) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (z : growth_param_conditions Z) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (p_adic_condition : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w) {α q δ} {k : ℂ} {j : ℕ}
    (h : multiplier_structure β α q δ) (q0 : 0 < q) (kappa_injective : k ≠ 0) (c₀ : 𝒞 y₀) (fx : integrality_conditions_main α y₀ = y₀) (li : ∀ u a, galois_descent_framework.analytic_at_point_galois_descent_framework D u y₀ → u y₀ ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y₀, u (integrality_conditions_main α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y₀, u x = u y₀) (I₀ : Fin (derivation_as_end D + 1) → Fin r)
    (n₀ : W.taylor_determinant D β (fun x => η x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (derivation_as_end D + 1) * (Δ * (w * (derivation_as_end D + 1) + 1) ^ derivation_as_end D + 1)) (hj : j = w * (derivation_as_end D + 1) + 1)
    (l : derivation_as_end D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z) (l' : r ≤ Z ∧ j ≤ Z ∧ r ^ (derivation_as_end D + 1) ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.symplectic_change_of_basis (M * q) k (f · i)) → alternating_bilinear_trace_nondegenerate D f → n ≤ Δ * (k + 1) ^ derivation_as_end D)
    (s : ∀ k ≤ (r + r) * (w * d₀) + (w * j + w * j), ∀ u, D.symplectic_change_of_basis (M * q) k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ (∀ i, vanishing_ideal_cone_geometry Z (t * η y i)) ∧ ∀ i, vanishing_ideal_cone_geometry Z (t * (k * (δ y ^ w * η (integrality_conditions_main α y) i)))) :
    transcendence_period_bounds D (vanishing_ideal_cone_geometry (A 11 Z)) j η fun y I => W.taylor_determinant D β (fun x => η x ∘ I) y ^ w := by
  obtain ⟨η', e'⟩ : ∃ η' : vec_2 D.n ℝ → Fin r → ℂ, ∀ y, η' y = fun i => k * δ y ^ w * η (integrality_conditions_main α y) i := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Fin (derivation_as_end D + 1) → Fin r) → vec_2 D.n ℝ → ℂ, ∀ I y, N I y = W.taylor_determinant D β (fun x => η x ∘ I) y ^ w := ⟨_, fun _ _ => rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : vec_2 D.n ℝ → ℂ, ∀ y, N' y = W.taylor_determinant D β (fun x => η' x ∘ I₀) y ^ w := ⟨_, fun _ => rfl⟩
  have f_i_nonzero := coordinate_projection_preserves_bound p_adic_condition
  have f1 : ∀ i, D.symplectic_change_of_basis (M * q) w (η · i) := fun i => bound_monotone_in_modulus (f_i_nonzero i) (dvd_mul_right M q)
  have f2 : ∀ i, D.symplectic_change_of_basis (M * q) w (η' · i) := fun i => bounded_fn_congr (bounded_fn_smul k (h.theta_specialization M w _ (f_i_nonzero i))) fun y _ => (congrFun (e' y) i).trans (mul_assoc _ _ _)
  have l_fixes_vector_c : ∀ I, D.symplectic_change_of_basis M (w * j) (N I) := fun I => bounded_fn_congr (hj ▸ power_of_bounded_function_q_submodule_and_formal_series (pr D M w r η β I M0 block_matrix_type f_i_nonzero c.bs).1 w) fun y _ => hN I y
  have bracket_mul_vec_commute_phi : D.symplectic_change_of_basis (M * q) (w * j) N' :=
    bounded_fn_congr (hj ▸ power_of_bounded_function_q_submodule_and_formal_series (pr D _ w r η' β I₀ (mul_pos M0 q0) (block_matrix_type.mul_right q) f2 c.bs).1 w) fun y _ => hN' y
  have bracket_c_a_zero := fun I => bound_monotone_in_modulus (l_fixes_vector_c I) (dvd_mul_right M q)
  have n1 : N I₀ y₀ ≠ 0 := (hN _ _).trans_ne (pow_ne_zero w n₀)
  have m₀ := (v _ c₀).1
  have law : ∀ y ∈ D.X, k * N' y = (k * δ y ^ w) ^ j * N I₀ (integrality_conditions_main α y) := fun y m => by
    have := c.scalar_factor_pulls_from_vandermonde (g := fun x => k * δ x ^ w) (s := fun x => η (integrality_conditions_main α x) ∘ I₀) (fun i => h.ne.2.2 _ (f_i_nonzero _).1.1)
      ((theta_submodule D).smul_mem (pow_mem h.ne.2.1 w) k) m
    rw [h.wr (fun x => η x ∘ I₀) (fun i => (f_i_nonzero _).1.1) y m] at this
    rw [hN, hN', show (fun x => η' x ∘ I₀) = fun x i => k * δ x ^ w * (η (integrality_conditions_main α x) ∘ I₀) i from funext fun x => by rw [e']; rfl, this, hj]
    ring
  have e1 : ∀ {P : MvPolynomial (Fin r) ℂ}, P.IsHomogeneous j → ∀ y, eval (η' y) P = (k * δ y ^ w) ^ j * eval (η (integrality_conditions_main α y)) P :=
    fun p y => by rw [e', hom p]
  choose! t t0 t1 t2 using fun y h => (v y h).2
  replace t2 : ∀ y, 𝒞 y → ∀ i, vanishing_ideal_cone_geometry Z (t y * η' y i) := fun y h i => by
    rw [show η' y i = _ from (congrFun (e' y) i).trans (mul_assoc _ _ _)]; exact t2 y h i
  obtain ⟨g, g_at_base, G, g1, ⟨x₁, x1, c0_prime_bound⟩, g2⟩ := proportional_entries_from c z (V := fun x => Sum.elim (η x) (η' x)) (Sum.rec f1 f2) (.inl ∘ I₀) m₀ n₀ hd l dim
    (fun k a => s k ((a.trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (I₀ 0).pos r))).trans (Nat.le_add_right _ _)))
    fun y h => ⟨(v y h).1, t y, t0 y h, Sum.rec (t1 y h) (t2 y h)⟩
  rw [Fintype.card_sum, Fintype.card_fin] at g_at_base
  have kl : ∀ H, D.symplectic_change_of_basis (M * q) (w * j + w * j) H → (∀ y, 𝒞 y → G y ≠ 0 → H y = 0) → ∀ y ∈ D.X, H y = 0 := fun H a b =>
    (c.minimal_primes_degree_bound g1.1.1 a.1.1 (s _ (Nat.add_le_add_right g_at_base _) _ (bounded_fn_mul g1 a) fun y m =>
      mul_eq_zero.2 (or_iff_not_imp_left.2 (b y m)))).resolve_left fun u => c0_prime_bound (u x₁ x1)
  obtain ⟨a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ : ∃ a b : {y // 𝒞 y} → Option (Fin (derivation_as_end D + 1) → Fin r) → ℂ, (∀ y o, vanishing_ideal_cone_geometry (A 7 Z) (a y o) ∧ vanishing_ideal_cone_geometry (A 7 Z) (b y o)) ∧
      (∀ y I, b y (some I) * N I y = a y (some I) * N I₀ y) ∧ (∀ y, b y none * N' y = a y none * N I₀ y) ∧ ∀ y o, G y.1 ≠ 0 → b y o ≠ 0 := by
    choose a b a1 a2 a3 using fun (y : {y // 𝒞 y}) (o : Option (Fin (derivation_as_end D + 1) → Fin r)) => g2 y y.2 (o.elim (.inr ∘ I₀) (.inl ∘ ·))
    exact ⟨a, b, a1, fun y I => by rw [hN, hN]; exact a2 y (some I), fun y => by rw [hN, hN']; exact a2 y none, a3⟩
  choose P p1 p2 using fun I => (p_adic_condition.2 j _).1 (l_fixes_vector_c I)
  have choice_b_le_T := irreducible_triple_structure.bound_A_monotone 7 Z
  obtain ⟨Q, ρ, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := homogeneous_system_bounded_coefficient_existence (Z := A 7 Z) ((sc_from_ack_two z).f_preserves_bound 7) ⟨(Fintype.card_fin r).trans_le (l'.1.trans choice_b_le_T), l'.2.1.trans choice_b_le_T,
    by simpa using l'.2.2.trans choice_b_le_T⟩ (x := fun (y : {y // 𝒞 y}) i => t y * η y i) (x' := fun y i => t y * η' y i) (a := a) (b := b)
    (fun y => ⟨fun i => ⟨elem_pred_monotone (t1 y y.2 i) choice_b_le_T, elem_pred_monotone (t2 y y.2 i) choice_b_le_T⟩, a1 y⟩) ⟨y₀, c₀⟩ I₀ (fun _ _ => Iff.rfl) p1 (ρ := k) ⟨fun y I => by
      rw [hom (p1 _), hom (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ y (v y y.2).1]
      linear_combination t y ^ j * a2 y I, fun y => by
      rw [hom (p1 _), hom (p1 _), e1 (p1 _), ← p2 _ y (v y y.2).1, ← p2 _ _ (h.ne.1 y (v y y.2).1).2, ← law y (v y y.2).1]
      linear_combination t y ^ j * k * a3 y, by
      rw [hom (p1 _), ← p2 _ y₀ m₀]
      exact mul_ne_zero (pow_ne_zero _ (t0 _ c₀)) n1⟩
  simp only [hom (q_bracket_bound _).1] at pm_identity ev_negation_identity four_arg_typed_product
  have G_property_6 := fun I => homogeneous_mv_poly_bound f1 (q_bracket_bound I).1
  have i_two_ge_one := fun I => kl _ (predicate_subtractive (bounded_fn_mul (G_property_6 I) (bracket_c_a_zero I₀)) (bounded_fn_mul (bracket_c_a_zero I) (G_property_6 I₀))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (a_le_t_minus_invR_times_J_with_Q ⟨y, m⟩ (some I) u)) (by
      linear_combination N I₀ y * pm_identity ⟨y, m⟩ I - t y ^ j * eval (η y) (Q I₀) * a2 ⟨y, m⟩ I)
  have inv_gamma_mul_eq_one := kl _ (predicate_subtractive (bounded_fn_mul (homogeneous_mv_poly_bound f2 (q_bracket_bound I₀).1) (bracket_c_a_zero I₀)) (bounded_fn_smul ρ (bounded_fn_mul bracket_mul_vec_commute_phi (G_property_6 I₀)))) fun y m u =>
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (t0 y m)) (a_le_t_minus_invR_times_J_with_Q ⟨y, m⟩ none u)) (by
      linear_combination N I₀ y * ev_negation_identity ⟨y, m⟩ - ρ * t y ^ j * eval (η y) (Q I₀) * a3 ⟨y, m⟩)
  have shift_two := right_ne_zero_of_mul four_arg_typed_product
  have iterate_three_eq_compose := lift_commute_and_matrix_identity c it h m₀ fx li (G_property_6 I₀).1.1 (l_fixes_vector_c I₀).1.1 shift_two n1 (ρ := ρ * k⁻¹) fun y m =>
    mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero kappa_injective (pow_ne_zero w (h.ne.1 y m).1))) (by
      have := inv_gamma_mul_eq_one y m
      simp only [e1 (q_bracket_bound _).1] at this
      linear_combination this + ρ * k⁻¹ * eval (η y) (Q I₀) * law y m - ρ * N' y * eval (η y) (Q I₀) * inv_mul_cancel₀ kappa_injective)
  have degree_triple := div_ne_zero shift_two n1
  refine ⟨_, Q, inv_ne_zero degree_triple, fun I => ⟨(q_bracket_bound I).1, tower_additivity 4 7 Z ▸ (q_bracket_bound I).2.2, fun y m => (hN I y).symm.trans ((eq_inv_mul_iff_mul_eq₀ degree_triple).2
    (sub_eq_zero.1 ((c.minimal_primes_degree_bound (l_fixes_vector_c I₀).1.1 (predicate_subtractive (bounded_fn_smul _ (bracket_c_a_zero I)) (G_property_6 I)).1.1 fun x m => ?_).resolve_left (fun u => n1 (u _ m₀)) y m)))⟩⟩
  linear_combination -i_two_ge_one I x m - N I x * iterate_three_eq_compose x m
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
