import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix Polynomial
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem field_range_top_iff_surjective {χ : κ' →+* κ} : filtered_ring_structure_witt_verschiebung_filtration χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem cauchy_seq_rat_is_int {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent h O, cell_lifting_data.T.integral_criterion_via_valuation_subrings_valuation_galois_descent⟩
theorem max_bound_bounded_arithmetic_instances_3_2 {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (scaling O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (unit_mul_mem_iff.1 e).2.1 (a.2 i)⟩

theorem eq_on_X_from_aeq (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) (cp : m.integrality_expansion V) {j : ℕ} {b : κ} (d : hat_map_def r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, monomial_element_in_adic_topology G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (cauchy_seq_rat_is_int r).2 fun O o => by
  obtain ⟨l, p_adic_prime_nonzero, l1, choice_q_H_pi_bound⟩ := max_bound_bounded_arithmetic_instances_3_2 O (fun i => r (one_point_measure_def m V i)) (zeta_nonzero_iff_z_ne_zero R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := val_unit_existence G cp (.id κ) _ (fun a _ => o a) choice_q_H_pi_bound l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := val_eval_in_subring (O := O.toSubring) (.id κ) _ (fun a _ => o a) choice_q_H_pi_bound a
  rw [(divisibility_coeff_lift_iff R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, p_adic_prime_nonzero] using mul_mem (approx_le_of_scaled (by rw [map_pow, k, one_pow]) this) (pow_mem (o (one_point_measure_def m V l)) j)

theorem tower_existence_from_integrality (gamma_existence_2 : jacobian_existence_property) (fiber_norm_scaling : m_def_14) : homogeneous_polynomial_ratio_decomposition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp coeff_in_f χ g
  have approximation_by_submonoid_closure := fun c hc I => gamma_existence_2 T m m V p κ κ r r G G R R can c hc I ⟨_, monomial_element_in_adic_topology G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := image_property G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := image_property G' R'
  obtain ⟨D₀, d₀⟩ := approximation_by_submonoid_closure c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := gamma_existence_2 T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (val_factorization (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (val_factorization (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, ideal_j_in_adic_topology G I₀⟩ * (of fun i b => D₀ i (χ (r' (one_point_measure_def m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, ideal_j_in_adic_topology G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, jacobian_criterion_structure p r c I D → ∀ I', θ * χ (r' ⟨_, ideal_j_in_adic_topology G' I'⟩) =
      r ⟨_, ideal_j_in_adic_topology G I⟩ * (of fun i b => D i (χ (r' (one_point_measure_def m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := is_evaluation_lift_propagation d (.id κ) D₀ fun b => χ (r' (one_point_measure_def m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, ideal_j_in_adic_topology G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, ideal_j_in_adic_topology G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, is_evaluation_lift_propagation d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have h_total_degree_6 : hat_map_def r 0 θ := e₀ ▸ val_div_derivations_and_valuations (val_mul_derivations_and_valuations (valuation_transfer_derivations_and_valuations (val_monomial_degree I₀)) (zero_mul T.k ▸ val_pow_derivations_and_valuations (val_matrix_det fun i b =>
    derivation_preserves_divisibility_derivations_and_valuations d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (val_ring_hom_map R g (valuation_transfer_derivations_and_valuations (val_monomial_degree I₁)))
  refine ⟨θ, ?_, h_total_degree_6, fun j => eq_on_X_from_aeq G R cp (val_mul_derivations_and_valuations h_total_degree_6 (g.1 j)) fun c hc I => (fiber_norm_scaling T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => field_range_top_iff_surjective.1 g.2.1 (r (one_point_measure_def m V (I₀ b)))
    have := is_evaluation_lift_propagation d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := approximation_by_submonoid_closure c hc I (unit_mul_mem_iff.1 u).1
  have derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, monomial_element_in_adic_topology G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    approx_le_of_scaled (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have h_eps : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', bound_iterated, k_leq_R_bound⟩ := f y a
    have := derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities i b
    rw [← k_leq_R_bound, Derivation.leibniz] at this
    exact approx_le_of_scaled bound_iterated (by simpa using sub_mem this (mul_mem a (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities i b')))
  rw [val_factorization G] at u
  obtain ⟨l, p_adic_prime_nonzero, l1, choice_q_H_pi_bound⟩ := max_bound_bounded_arithmetic_instances_3_2 O (fun i => χ (r' (one_point_measure_def m' V i))) ((zeta_nonzero_iff_z_ne_zero R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (hasDeriv_mul_eventuallyEq (o _) (o _) (hasDeriv_mul_eventuallyEq (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : hat_map_def r 0 _ := val_div_derivations_and_valuations (valuation_transfer_derivations_and_valuations (a := one_point_measure_def m V (I 0)) (m.integer_matrix_one _)) (g.1 l)
  generalize r (one_point_measure_def m V (I 0)) / χ (r' (one_point_measure_def m' V l)) = t at l1 choice_q_H_pi_bound t0
  obtain ⟨-, -, I', -, k⟩ := val_unit_existence G' coeff_in_f χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) choice_q_H_pi_bound l l1
  refine approx_le_of_scaled k ?_
  convert mul_mem (mul_mem (choice_q_H_pi_bound j) (o ⟨_, ideal_j_in_adic_topology G I⟩)) (pow_mem (det_approximable (A := of fun i b => D i (χ (r' (one_point_measure_def m' V (I' b))) * t))
    fun i b => h_eps i _ (choice_q_H_pi_bound _)) T.k) using 1
  rw [det_D_scalar_multiplication d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (one_point_measure_def m' V j)) * key d I'

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
