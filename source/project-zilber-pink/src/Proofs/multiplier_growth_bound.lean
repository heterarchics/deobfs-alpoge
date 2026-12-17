import Proofs.approximation_data_valuation
import Proofs.homogeneous_poly_vanishing_2
import Proofs.nonvanishing_integrability
import Proofs.denominator_bound_matrix

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main prime_span_is_prime)
open galois_descent_framework (analytic_at_point_galois_descent_framework)
variable {D : data_bundle_almost_complex_lattice_automorphic} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y : vec_2 D.n ℝ}
  {u : vec_2 D.n ℝ → σ → ℂ} {η : vec_2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : vec_2 D.n ℝ → ℂ}
variable (c : local_chart_structure_nonvanishing_interpolation D β cd)
include c
omit c in
structure multiplier_structure (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (α : sq_matrix D.n ℚ) (q : ℕ) (δ : vec_2 D.n ℝ → ℂ) : Prop where
  ne : (∀ y ∈ D.X, δ y ≠ 0 ∧ integrality_conditions_main α y ∈ D.X) ∧ D.smooth_decay_condition δ ∧ ∀ f, D.smooth_decay_condition f → D.smooth_decay_condition fun x => f (integrality_conditions_main α x)
  wr : ∀ s, (∀ j, D.smooth_decay_condition (s · j)) → ∀ y ∈ D.X, W.taylor_determinant D β (fun x => s (integrality_conditions_main α x)) y = δ y * W.taylor_determinant D β s (integrality_conditions_main α y)
  theta_specialization : ∀ M k f, D.symplectic_change_of_basis M k f → D.symplectic_change_of_basis (M * q) k fun y => δ y ^ k * f (integrality_conditions_main α y)
variable {α : sq_matrix D.n ℚ} {q : ℕ} {δ : vec_2 D.n ℝ → ℂ}
theorem mul_preservation (ja : smoothness_elimination_density.transfer_data_property) (a : D.matroid_isomorphism D α) {N : ℕ} (n : ∀ i k, (α i k).den ∣ N) (p : 0 < N) :
    ∃ δ, multiplier_structure β α (N ^ 2 * (transpose_relation D.L ℤ).det.natAbs) δ := by
  obtain ⟨-, h, J, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := ja D D α N β β a n p c.bs c.bs
  exact ⟨_, ⟨fun y m => ⟨delta_x_expansion_sum y m, a.2.2.2 y m⟩, delta_eq_difference, fun f h => (h_main_implication f h).1⟩, fun s h y m => Eq.trans (congrArg (log_ratio_expr _)
    (funext fun j => funext ((h_main_implication _ (h j)).2 y m))) (det_cons_matrix_identity (J y) (s (integrality_conditions_main α y)) fun j k => prime_span_is_prime D (β k) (s · j) (integrality_conditions_main α y)),
      fun M k f h => mul_assoc M _ _ ▸ commutator_prop_imp M k f h⟩
omit c in
theorem det_nat_abs_pos : 0 < (transpose_relation D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun e => L.M_nonsingular (R := ℝ) D.mem
  ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [e, Int.cast_zero]))
theorem growth_bound_with_multiplier (ja : smoothness_elimination_density.transfer_data_property) (a : D.matroid_isomorphism D α) (h : multiplier_structure β α q δ) (p : 0 < w) (ho : ∀ i, D.smooth_decay_condition (η · i))
    (im : ∀ y ∈ D.X, ∃ I, W.taylor_determinant D β (fun x => η x ∘ I) y ≠ 0)
    (b : ∀ M j f, 0 < M → D.symplectic_change_of_basis M (w * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖η y‖ ^ j) :
    data_structure_height_bounds_and_theta_series_approximation D w fun y i => δ y ^ w * η (integrality_conditions_main α y) i := ⟨p, fun j f m => by
  obtain ⟨δ', h'⟩ := mul_preservation c ja (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.inv_unit_closed a) (N := ∏ x : _ × _, (α⁻¹ x.1 x.2).den)
    (fun i k => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, k))) (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have e : ∀ x, integrality_conditions_main α⁻¹ (integrality_conditions_main α x) = x := fun x => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x)
    ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ((congrArg (Matrix.map · (Rat.castHom ℝ)) (mul_eq_one_comm.1 (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.mul_inv_cancel_2 a))).trans
      (Matrix.map_one _ (map_zero _) (map_one _)))))).trans (one_mulVec x)
  refine (b _ j _ (mul_pos three_pos (mul_pos (Nat.pow_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)) det_nat_abs_pos))
    (h'.theta_specialization 3 _ f m)).imp fun C t y n => ?_
  obtain ⟨I, i⟩ := im y n
  have s := h.wr (fun x => η (integrality_conditions_main α⁻¹ x) ∘ I) (fun j => h'.ne.2.2 _ (ho _)) y n
  rw [h'.wr (fun x => η x ∘ I) (fun j => ho _) _ (h.ne.1 y n).2] at s
  simp only [e] at s
  rw [← mul_assoc, right_eq_mul₀ i] at s
  have := mul_le_mul_of_nonneg_left (t _ (h.ne.1 y n).2) (norm_nonneg (δ y ^ (w * j)))
  rw [← norm_mul, ← mul_assoc, ← mul_pow, s, one_pow, one_mul, e, mul_left_comm, pow_mul, norm_pow, ← mul_pow, ← norm_smul] at this
  exact this⟩
theorem lift_commute_and_matrix_identity (it : galois_descent_framework.analytic_function_axioms) (h : multiplier_structure β α q δ) (m : y ∈ D.X) (fx : integrality_conditions_main α y = y) (li : ∀ u a, analytic_at_point_galois_descent_framework D u y → u y ≠ 0 →
      (∀ᶠ x in 𝓝[D.X] y, u (integrality_conditions_main α x) = a * u x) → ∀ᶠ x in 𝓝[D.X] y, u x = u y) (a : D.smooth_decay_condition f) (b : D.smooth_decay_condition g) (f_i_nonzero : f y ≠ 0) (g_at_base : g y ≠ 0)
    {ρ : ℂ} (e : ∀ x ∈ D.X, f (integrality_conditions_main α x) * g x = ρ * (g (integrality_conditions_main α x) * f x)) : ∀ x ∈ D.X, f x = f y / g y * g x := by
  have ho := fun f h => (it D f).1.1 h
  have n := (c.matrix_content b y m).eventually_ne g_at_base
  refine (it D f).2.2 (fun x => f y / g y * g x) D.X (fun x p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun x p => ⟨ho f a x p, ho _ ((theta_submodule D).smul_mem b _) x p⟩) y m ((n.and (li (fun x => f x / g x) ρ ?_ (div_ne_zero f_i_nonzero g_at_base)
      ((n.and (((c.matrix_content (h.ne.2.2 g b) y m).eventually_ne ((congrArg g fx).trans_ne g_at_base)).and self_mem_nhdsWithin)).mono fun x t => ?_))).mono
        fun x t => (div_eq_iff t.1).1 t.2)
  · obtain ⟨φ, p1, p2⟩ := ho f a y m
    obtain ⟨ψ, q_bracket_bound, pm_identity⟩ := ho g b y m
    exact ⟨_, p1.div q_bracket_bound ((pm_identity.self_of_nhdsWithin m).symm.trans_ne g_at_base), (p2.and pm_identity).mono fun x t => congrArg₂ (· / ·) t.1 t.2⟩
  · rw [← mul_div_assoc, div_eq_div_iff t.2.1 t.1, e x t.2.2]; ring
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
