import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.polynomial_vanishing_bound
import Proofs.homogeneous_vanishing_height_3
import Proofs.theta_series_modular_space
import Proofs.theta_series_deformation

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry MvPolynomial

namespace galois_action_on_theta_functions

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem analytic_function_even_multiple {F : V (Fin g) → ℂ} (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) :
    periodic_eigenform_structure (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : pair_of_rational_vectors (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • lattice_span l = replace_form (2 • k • m) := by
    ext <;> simp [replace_form, lattice_span, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem homogeneous_polynomial_preserves (h : ∀ l, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(periodic_eigenform_structure.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => analytic_function_even_multiple (h l))
    fun d hd => ?_).c_prime_is_valid, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (replace_form l) a) • (ψ · (a + replace_form l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, sqrt_eight_lambda_eta, ← zpow_natCast, ← ex_mul_pow]
    push_cast
    rw [mul_assoc]

theorem power_preserves {F : V (Fin g) → ℂ} (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) :
    ∀ n : ℕ, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (power_preserves h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem vanishing_on_lattice_implies_zero_periodic_function_lattice_vanishing {r : ℕ} {a : V (Fin g)} (delta_commutes_with_frac_ring_poly_relation_properties_3 : X.vanishing_on_multiples_implies_zero r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := power_preserves h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (delta_commutes_with_frac_ring_poly_relation_properties_3 _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem monotone_in_k_property {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (N ^ 2) (cone_eval_at_scaled_point N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (delta_commutes_with_frac_ring_poly_relation_properties_3 : X.vanishing_on_multiples_implies_zero r a) :
    dense_evaluation_property N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ 0 z).symm
    rw [e, ← e (evaluation_2 N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have split_matrix_action : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := vanishing_on_lattice_implies_zero_periodic_function_lattice_vanishing delta_commutes_with_frac_ring_poly_relation_properties_3 r₀ (homogeneous_polynomial_preserves hX hQ) split_matrix_action fun j => by
    have e : (cone_eval_at_scaled_point N X.Ω · (j • a)) = evaluation_2 N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [cone_eval_at_scaled_point, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (cone_eval_at_scaled_point N X.Ω · ((N : ℝ)⁻¹ • x)) = evaluation_2 N X.Ω x := by
    funext b
    simp only [cone_eval_at_scaled_point, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem fixed_point_scalar_mul (un : lattice_action_equivariance) (uniform_exponent_for_power_equality_in_number_fields : lattice_scaling_hermitian_bounds) {a : V (Fin g)} (fa : X.is_g_invariant_measurable a) (j : ℕ) :
    X.is_g_invariant_measurable (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [eval_zero_element] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((uniform_exponent_for_power_equality_in_number_fields _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem lift_preserves (un : lattice_action_equivariance) (uniform_exponent_for_power_equality_in_number_fields : lattice_scaling_hermitian_bounds) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (N ^ 2) (cone_eval_at_scaled_point N X.Ω l)) (ne : ∀ x, ∃ b, cone_eval_at_scaled_point N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (delta_commutes_with_frac_ring_poly_relation_properties_3 : X.vanishing_on_multiples_implies_zero r a) (σ : Γ) (fa : X.is_g_invariant_measurable a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (cone_eval_at_scaled_point N X.Ω · (j • a)) = κ • (cone_eval_at_scaled_point N X.Ω · (j • a))) :
    X.good_matrix_predicate σ (cone_eval_at_scaled_point N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => shimura_data_matrix_quadratic_forms.image_decomposition_any_s σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * cone_eval_at_scaled_point N X.Ω b' - F' b' * cone_eval_at_scaled_point N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := fixed_point_scalar_mul un uniform_exponent_for_power_equality_in_number_fields fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * cone_eval_at_scaled_point N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ infinite_place_coefficient_data ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * cone_eval_at_scaled_point N X.Ω b' x = F' b' x * cone_eval_at_scaled_point N X.Ω b x := by
    have form : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * cone_eval_at_scaled_point N X.Ω b' - F' b' * cone_eval_at_scaled_point N X.Ω b) :=
      (eigenvalue_eigenspace_submodule X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (analytic_function_even_multiple form).vanishing_extension_from_finite_range X.symm_implies (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (vanishing_on_lattice_implies_zero_periodic_function_lattice_vanishing delta_commutes_with_frac_ring_poly_relation_properties_3 r₀ form hr all) x)
  obtain ⟨t, ht⟩ := periodic_eigenform_structure.proportional_evaluation_maps X.symm_implies (by positivity) (fun b => analytic_function_even_multiple (hX b))
    (fun b => analytic_function_even_multiple (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end galois_action_on_theta_functions

open galois_action_on_theta_functions in
theorem main_composite_theorem_height_approximation_main : lattice_action_equivariance → lattice_torsion_normal_core → lattice_scaling_hermitian_bounds → galois_action_on_theta_functions := by
  intro un torus_section uniform_exponent_for_power_equality_in_number_fields g k Γ X r N n a N₀ hN r₀ hr delta_commutes_with_frac_ring_poly_relation_properties_3
  have lv := torus_section g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨monotone_in_k_property lv.1.form N₀ r₀ hr delta_commutes_with_frac_ring_poly_relation_properties_3, fun σ fa hσ => lift_preserves un uniform_exponent_for_power_equality_in_number_fields lv.1.form lv.2.1 N₀ hN r₀ ?_ delta_commutes_with_frac_ring_poly_relation_properties_3 σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end matrix_quadratic_forms_2.height_approximation_main
