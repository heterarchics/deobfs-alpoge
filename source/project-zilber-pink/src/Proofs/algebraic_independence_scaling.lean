import Proofs.homogeneous_differentiability
import Proofs.homogeneous_vanishing_approx
import Proofs.algebraic_integer_closure

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main)
open trivial_iteration_bounds (hom)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y₀ : vec_2 D.n ℝ}
  {η : vec_2 D.n ℝ → Fin r → ℂ} {𝒞 : vec_2 D.n ℝ → Prop}
theorem proportional_entries_from [Fintype κ] (c : local_chart_structure_nonvanishing_interpolation D β cd) (z : growth_param_conditions Z) {V : vec_2 D.n ℝ → κ → ℂ} (theta_specialization : ∀ i, D.symplectic_change_of_basis M w (V · i)) (I₀ : Fin (derivation_as_end D + 1) → κ)
    (m₀ : y₀ ∈ D.X) (n₀ : W.taylor_determinant D β (fun x => V x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (derivation_as_end D + 1) * (Δ * (w * (derivation_as_end D + 1) + 1) ^ derivation_as_end D + 1))
    (l : derivation_as_end D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.symplectic_change_of_basis M k (f · i)) → alternating_bilinear_trace_nondegenerate D f → n ≤ Δ * (k + 1) ^ derivation_as_end D)
    (s : ∀ k ≤ w * d₀, ∀ u, D.symplectic_change_of_basis M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, vanishing_ideal_cone_geometry Z (t * V y i)) :
    ∃ k ≤ Fintype.card κ * (w * d₀), ∃ G, D.symplectic_change_of_basis M k G ∧ (∃ x ∈ D.X, G x ≠ 0) ∧ ∀ y, 𝒞 y → ∀ J, ∃ a b : ℂ, (vanishing_ideal_cone_geometry (A 7 Z) a ∧ vanishing_ideal_cone_geometry (A 7 Z) b) ∧
      b * W.taylor_determinant D β (fun x => V x ∘ J) y ^ w = a * W.taylor_determinant D β (fun x => V x ∘ I₀) y ^ w ∧ (G y ≠ 0 → b ≠ 0) := by
  classical
  choose! t t0 t1 using fun y h => (v y h).2
  obtain ⟨p, p0, p1⟩ : ∃ p : κ → Option (Fin (derivation_as_end D + 1)) → κ, (∀ i, p i none = i) ∧ ∀ i l, p i (some l) = I₀ l :=
    ⟨fun i o => o.elim i I₀, fun _ => rfl, fun _ _ => rfl⟩
  have cast_vec_int_to_rat : Fintype.card (Option (Fin (derivation_as_end D + 1))) ≤ Z := by simpa using l.1
  have k : ∀ i, ∃ d ≤ d₀, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous d ∧ analytic_path_structure (A 4 Z) Q ∧ (∀ x ∈ D.X, eval (fun o => V x (p i o)) Q = 0) ∧
      ∃ x ∈ D.X, eval (fun o => V x (p i o)) (pderiv none Q) ≠ 0 := fun i => by
    obtain ⟨P, a1, a2, a3⟩ := floor_log_theta_inverse_over_f (Δ := Δ) (w := w) (fun (x : D.X) o => V x (p i o)) fun j m P a b =>
      dim _ m (fun x k => eval (fun o => V x (p i o)) (P k)) (fun k => homogeneous_mv_poly_bound (fun o => theta_specialization _) (a k)) b
    have e0 : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d₀ ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 :=
      ⟨P, a1, hd ▸ a2, fun x m => a3 ⟨x, m⟩⟩
    have ex : ∃ d, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 := ⟨d₀, e0⟩
    have le := Nat.find_min' ex e0
    obtain ⟨P, a1, a2, a3⟩ := Nat.find_spec ex
    obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := bounded_homogeneous_vanishing z cast_vec_int_to_rat (le.trans l.2.1) (x := fun (y : {y // 𝒞 y}) o => t y * V y (p i o)) (fun y o => t1 y y.2 _) a2 a1
      fun y => (hom a2 _ _).trans (mul_eq_zero_of_right _ (a3 y (v y y.2).1))
    have field_extension_rational_function_closure := s _ (Nat.mul_le_mul_left w le) _ (homogeneous_mv_poly_bound (u := fun x o => V x (p i o)) (fun o => theta_specialization _) pm_identity) fun y h =>
      (mul_eq_zero.1 ((hom pm_identity _ _).symm.trans (four_arg_typed_product ⟨y, h⟩))).resolve_left (pow_ne_zero _ (t0 y h))
    exact ⟨_, le, Q, pm_identity, ev_negation_identity, field_extension_rational_function_closure, nonvanishing_partial_derivative_exists c (u := fun x o => V x (p i o)) (fun o => (theta_specialization _).1.1) pm_identity q_bracket_bound field_extension_rational_function_closure
      (fun j a T b e => by_contra fun n => Nat.find_min ex a ⟨T, n, b, e⟩) m₀ (by simp only [p1]; exact n₀)⟩
  choose d d1 Q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product using k
  have fg := fun i => homogeneous_mv_poly_bound (u := fun x o => V x (p i o)) (fun o => theta_specialization _) ((q_bracket_bound i).pderiv (i := none))
  obtain ⟨x, x1, c0_prime_bound⟩ := c.common_zero_exists_for_analytic_family _ fun i => (fg i).1.1
  refine ⟨_, Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul_left w ((Nat.sub_le _ 1).trans (d1 i)), _,
    bounded_fn_prod Finset.univ fun i _ => fg i, ⟨x, x1, Finset.prod_ne_zero_iff.2 fun i _ e => (four_arg_typed_product i).elim fun u h => h.2 (c0_prime_bound i e u h.1)⟩,
      fun y h J => ?_⟩
  have al : ∀ i o, vanishing_ideal_cone_geometry (A 6 Z) (eval (fun o => t y * V y (p i o)) (pderiv o (Q i))) := fun i o =>
    elem_pred_monotone (eval_polynomial_algebraic (Z := A 5 Z) ((sc_from_ack_two z).f_preserves_bound 5) (cast_vec_int_to_rat.trans (irreducible_triple_structure.bound_A_monotone 5 Z)) (tower_exp_and_integral_bounds.mv_poly_height_bound_mono (pderiv_rename_2 (Z := A 4 Z) ((sc_from_ack_two z).f_preserves_bound 4) (pm_identity i) o) (tower_additivity 1 4 Z).le)
      fun o => elem_pred_monotone (t1 y h _) (irreducible_triple_structure.bound_A_monotone 5 Z)) (tower_additivity 1 5 Z).le
  have choice_H_plus_one_le_2_b := irreducible_triple_structure.bound_A_monotone 6 Z
  refine ⟨_, _, ⟨tower_additivity 1 6 Z ▸ det_power_algebraic_integer (Z := A 6 Z) ((sc_from_ack_two z).f_preserves_bound 6) (by omega) (l.2.2.trans choice_H_plus_one_le_2_b)
    (a := of fun i k => eval (fun o => t y * V y (p (J i) o)) (pderiv (some k) (Q (J i)))) fun i k => al _ _,
      tower_additivity 1 6 Z ▸ product_power_algebraic_integer (Z := A 6 Z) ((sc_from_ack_two z).f_preserves_bound 6) (by omega) (l.2.2.trans choice_H_plus_one_le_2_b) fun i => al (J i) none⟩, ?_, fun g =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)⟩
  · rw [← mul_pow, ← mul_pow]
    refine congrArg (· ^ w) (determinant_option_matrix_identity (ρ := fun k => row β (V · (I₀ k)) y) (ρ' := fun i => row β (V · (J i)) y) fun i => ?_)
    have := rel_zero_explicit_form c (u := fun x o => V x (p (J i) o)) (fun o => (theta_specialization _).1.1) (q_bracket_bound _) (ev_negation_identity _) (v y h).1
    simp only [Fintype.sum_option, p0, p1] at this
    simp only [hom (q_bracket_bound _).pderiv, mul_smul, ← Finset.smul_sum, ← smul_add, this, smul_zero]
  · rw [zero_sub, hom (q_bracket_bound _).pderiv]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (t0 y h)) (Finset.prod_ne_zero_iff.1 g _ (Finset.mem_univ _)))
theorem joint_multiplicity (z : growth_param_conditions Z) {r' a : ℕ} {η₁ : vec_2 D.n ℝ → Fin r → ℂ} {η' : vec_2 D.n ℝ → Fin r' → ℂ} (p : 0 < a) (l : a ≤ Z ∧ r' ≤ Z)
    (h : transcendence_period_bounds D (vanishing_ideal_cone_geometry Z) 1 η' fun y i => η y i ^ a) (h' : transcendence_period_bounds D (vanishing_ideal_cone_geometry Z) 1 η' fun y i => η₁ y i ^ a) : ∃ k : ℂ, k ≠ 0 ∧ ∀ y ∈ D.X, contraction_like_map Z (η' y) →
      ∃ s : ℂ, s ≠ 0 ∧ (∀ i, vanishing_ideal_cone_geometry (A 3 Z) (s * η y i)) ∧ ∀ i, vanishing_ideal_cone_geometry (A 3 Z) (s * (k * η₁ y i)) := by
  obtain ⟨t, P, t0, e⟩ := h
  obtain ⟨t', P', t1, e'⟩ := h'
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (t / t') p
  refine ⟨k, fun u => div_ne_zero t0 t1 (by rw [← hk, u, zero_pow p.ne']), fun y m ⟨_, σ, s0, s1⟩ => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (σ / t) p
  have al : ∀ (T : MvPolynomial (Fin r') ℂ) (u : ℂ), T.IsHomogeneous 1 → (∀ μ, vanishing_ideal_cone_geometry Z (T.coeff μ)) → u ^ a = σ * eval (η' y) T →
      vanishing_ideal_cone_geometry (A 3 Z) u := fun T u a b e => tower_additivity 2 1 Z ▸ root_of_power_implies_root (Z := A 1 Z) ((sc_from_ack_two z).f_preserves_bound 1) p (l.1.trans (irreducible_triple_structure.bound_A_monotone 1 Z)) (eval_polynomial_algebraic z (by simpa using l.2)
        ⟨a.totalDegree_le.trans (le_trans (by decide) z), b⟩ s1) (by rw [hom a, pow_one, e])
  refine ⟨s, fun u => div_ne_zero s0 t0 (by rw [← hs, u, zero_pow p.ne']), fun i => al _ _ (e i).1 (e i).2.1 ?_,
    fun i => al _ _ (e' i).1 (e' i).2.1 ?_⟩
  · rw [mul_pow, hs, show η y i ^ a = _ from (e i).2.2 y m]; field_simp
  · rw [mul_pow, mul_pow, hs, hk, show η₁ y i ^ a = _ from (e' i).2.2 y m]; field_simp
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
