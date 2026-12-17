import Proofs.homogeneous_differentiability

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology smoothness_elimination_density.K
open W (derivation_as_end integrality_conditions_main prime_span_is_prime)
open galois_descent_framework (analytic_at_point_galois_descent_framework)
variable {D : data_bundle_almost_complex_lattice_automorphic} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {y : vec_2 D.n ℝ}
  {u : vec_2 D.n ℝ → σ → ℂ} {η : vec_2 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : vec_2 D.n ℝ → ℂ}
theorem predicate_closed_under_pow (h : matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D j f) (t : ℂ) (e : ∀ y ∈ D.X, g y = t * f y ^ w) : matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D (w * j) g :=
  let ⟨C, c⟩ := h; ⟨‖t‖ ^ 2 * C ^ w, fun y m => by
    have : 0 ≤ matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y := norm_nonneg _
    rw [e y m, norm_mul, norm_pow, mul_pow, pow_right_comm, mul_comm w, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (c y m) w) (by positivity)⟩
theorem nonvanishing_implies_adic_approximation (bool_flag_fin4 : base_property_from_nonvanishing_cover_approximation_hypotheses_valuation_definitions) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (h : good_eta_pair D M w η) {p : Fin r → Prop} (b : ∀ i, p i → matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D w (η · i))
    (n : ∀ y ∈ D.X, ∃ i, p i ∧ η y i ≠ 0) : galois_descent_framework.cartan_matrix_condition M w η := by
  obtain ⟨T, e⟩ : ∃ T : Finset (Fin r), ∀ i, i ∈ T ↔ p i := by classical exact ⟨Finset.univ.filter p, Finset.mem_filter_univ⟩
  refine ⟨⟨_, bool_flag_fin4 D M w r η T M0 block_matrix_type h (fun i x => b i ((e i).1 x)) fun y x => (n y x).imp fun i v => ⟨(e i).2 v.1, v.2⟩, fun S x => ?_⟩,
    h.2.1, coordinate_projection_preserves_bound h.2, h.1, fun j f => (h.2.2 j f).1⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 x
  exact Finset.card_singleton i
theorem homogeneous_multivariate_bounded_representation [Fintype κ] (bool_flag_fin4 : base_property_from_nonvanishing_cover_approximation_hypotheses_valuation_definitions) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M η w) (ring_int_embedding : 0 < j) {Q : κ → MvPolynomial (Fin r) ℂ}
    (q : ∀ i, (Q i).IsHomogeneous j ∧ ∀ t, matrix_entrywise_analytic_complex_structure_analytic_matrices.shift_le_out D (w * j) fun y => t * eval (η y) (Q i)) (n : ∀ y ∈ D.X, ∃ i, eval (η y) (Q i) ≠ 0) :
    ∃ m ≤ Fintype.card κ + r ^ j, ∃ (e : Fin m → κ ⊕ (Fin j → Fin r)) (t : ℂ) (θ : vec_2 D.n ℝ → Fin m → ℂ), t ≠ 0 ∧
      (galois_descent_framework.cartan_matrix_condition M (w * j) θ ∧ ‖θ D.y₀‖ = 1) ∧ ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := by
  obtain ⟨m, l, e, t, t0, h⟩ := filtration_matroid j (fun y : D.X => η y) Q ⟨_, mem_connectedComponentIn D.mem⟩ fun y => n y y.2
  obtain ⟨θ, hθ⟩ : ∃ θ : vec_2 D.n ℝ → Fin m → ℂ, ∀ y i, θ y i = t * eval (η y) ((e i).elim Q fun I => ∏ l, X (I l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (fun y => θ y) fun y => hθ y
  have hm : ∀ a : κ ⊕ (Fin j → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous j := Sum.rec (fun i => (q i).1) product_of_variables_is_homogeneous_homogeneous_vanishing_approximation
  have theta_specialization : ∀ i, D.symplectic_change_of_basis M (w * j) (θ · i) := fun i => bounded_fn_congr (bounded_fn_smul t (homogeneous_mv_poly_bound (coordinate_projection_preserves_bound W) (hm (e i)))) fun y _ => hθ y i
  refine ⟨m, l, e, t, θ, t0, ⟨nonvanishing_implies_adic_approximation bool_flag_fin4 M0 block_matrix_type ⟨h1, mul_pos W.1 ring_int_embedding, fun i f => ⟨fun a => ?_, fun ⟨P, a, b⟩ => bounded_fn_congr (homogeneous_mv_poly_bound theta_specialization a) b⟩⟩
    (p := fun i => ∃ b, e i = .inl b) (fun i ⟨b, x⟩ => ?_) fun y x => h3 ⟨y, x⟩, h2⟩, hθ⟩
  · obtain ⟨P, p1, p2⟩ := (W.2 (j * i) f).1 (by rwa [← mul_assoc])
    obtain ⟨P', two_pow_le_ack_three, pow_four_le_two_pow⟩ := h4 i P p1
    exact ⟨P', two_pow_le_ack_three, fun y x => (p2 y x).trans (pow_four_le_two_pow ⟨y, x⟩)⟩
  · rw [show (θ · i) = fun y => t * eval (η y) (Q b) from funext fun y => by rw [hθ, x]; rfl]
    exact (q b).2 t
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
