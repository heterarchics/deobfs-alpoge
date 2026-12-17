import Proofs.torsion_lift_propagation
import Proofs.integral_dependence_zero_locus
import Proofs.algebraic_elimination_height
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
open W (structure_ambient_group_axioms definable_lattice_transfer)
open matrix_quadratic_form_bounds (symm_implies rational_theta_series)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {κ κ' : Type} {β β' : ℝ}

theorem theta_proportionality (hL : matrix_quadratic_form_bounds.symplectic_action_axiom) {g M : ℕ} {δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g} (h : δ ∈ matrix_quadratic_form_bounds.lift_matrix_invariance g M) : ∀ τ ∈ symm_implies g, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 τ)) := by
  obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := hL g
  have mul : ∀ x y : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ τ ∈ symm_implies g, matrix_quadratic_form_bounds.multiplicative_action_instance y.1 τ ∈ symm_implies g ∧ matrix_quadratic_form_bounds.multiplicative_action_instance (x * y).1 τ = matrix_quadratic_form_bounds.multiplicative_action_instance x.1 (matrix_quadratic_form_bounds.multiplicative_action_instance y.1 τ) :=
    fun x y τ m => by
      rw [l1, l1, l1, ← ((choice_cp_log_q_bound _ (choice_q_H_pi_bound y).1).2 τ m).2.2 _ (choice_q_H_pi_bound x).1]
      exact ⟨((choice_cp_log_q_bound _ (choice_q_H_pi_bound y).1).2 τ m).1, congrArg (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds · τ) (Matrix.map_mul (f := Int.castRingHom ℚ))⟩
  have one : ∀ τ, matrix_quadratic_form_bounds.multiplicative_action_instance (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative g).1 τ = τ := fun τ =>
    (l1 _ τ).trans ((congrArg (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds · τ) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (m_divisible_by_three τ).1)
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by rw [one, one_smul]⟩
  | mul x y _ _ a b =>
    intro τ m
    obtain ⟨⟨s, s0, e⟩, s', s1, e'⟩ := a _ (mul x y τ m).1, b τ m
    exact ⟨s * s', mul_ne_zero s0 s1, by rw [(mul x y τ m).2, e, e', smul_smul]⟩
  | inv x _ a =>
    intro τ m
    obtain ⟨s, s0, e⟩ := a _ (mul x x⁻¹ τ m).1
    rw [← (mul x x⁻¹ τ m).2, mul_inv_cancel, one] at e
    exact ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem mk_derivative_from_leibniz [Fintype κ] {A : Type} {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : structure_ambient_group_axioms Y β k a b) {y : A} (m : y ∈ Y) {l : ℂ}
    (z : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions β' (l * b y i)) : bounded_integral_element_conjecture_hypothesis_coercions (β + k * β') (l ^ k * a y) := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := (almost_complex_lattice_automorphic.W.algebraic_closure_elimination.algebraic_closure_main_theorem A κ κ Y β β k 1 a b b one_pos h).2.2.2.2 fun _ => l
  obtain ⟨q, e, -, q_bracket_bound⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap (integralClosure ℤ ℂ) ℂ)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨eval (l • b y) (P.coeff n), eval_mem (s := integralClosure ℤ ℂ)
      (fun μ _ => (p2 n).2 μ) fun i => (z i).1⟩, (Polynomial.coeff_map (eval (l • b y)) n).symm⟩) (p1.map (eval (l • b y)))
  refine ⟨isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, q_bracket_bound, by rw [← Polynomial.eval_map, e, Polynomial.eval_map, two_pow_le_ack_three y m]⟩,
    fun σ => (pow_four_le_two_pow σ (fun i => σ (l * b y i)) _ ?_).trans ?_⟩
  · exact (congrArg (P.eval₂ · _) (ringHom_ext (fun c => by simp) fun i => by simp)).trans
      ((P.hom_eval₂ _ σ.toRingHom _).symm.trans ((congrArg _ (two_pow_le_ack_three y m)).trans (map_zero _)))
  · rw [Real.exp_add, Real.exp_nat_mul]
    gcongr
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i => (z i).2 σ
theorem eval_weighted_homogeneous_preserves_holomorphicity {p j : ℕ} {w : κ → ℕ} {u : vec_2 D.n ℝ → κ → ℂ} (h : ∀ o, poly_degree_bound_structure D Γ 1 (p * w o) (u · o)) {P : MvPolynomial κ ℂ}
    (q : IsWeightedHomogeneous w P j) : poly_degree_bound_structure D Γ 1 (p * j) fun y => eval (u y) P := equivariant_function_characterization_filtered_ring_approximation.2 ⟨eval_pair_in (symplectic_family_condition D)
  (fun o => (equivariant_function_characterization_filtered_ring_approximation.1 (h o)).1) P, fun γ g y m => by
    rw [show u (multiplicative_action_instance γ y) = fun o => (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p) ^ w o * u y o from funext fun o =>
      (automorphic_function_transformation_law_descent_approximation_framework_3 (h o) g m).trans (by rw [pow_mul]), pow_mul]
    exact W.scaled_power_adjoin_integral.scaling (RingHom.id ℂ) q _ _⟩
theorem ring_hom_agreement_on_vanishing_elements (i : D.irreducible_set_property D.X) (L : Γ ≤ D.tag_of 3) (d : Module.Finite ℂ (unitary_embedding D Γ 0)) {f} (h : poly_degree_bound_structure D Γ 1 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  haveI := affine_set i
  have := isIntegral_of_smul_mem_submodule (unitary_embedding D Γ 0) ((Submodule.ne_bot_iff _).2 ⟨1, fun _ _ _ _ _ => by simp, one_ne_zero⟩)
    (Module.Finite.iff_fg.1 d) (mk h) fun n m => weight_product_rule_filtered_ring_approximation (twist_elements_in_domain h) m
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible this))
  exact ⟨c, fun y m => (congrArg (evaluation_alg_hom_at_point ⟨y, m⟩) e).symm⟩

set_option maxHeartbeats 800000 in
theorem ad_surjective (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (mu : symmetric_nonempty_conjecture) (up : group_action_theta_compatibility) (ball_norm_equivalence : twist_bound_statement) (fg : commuting_set_cardinality_bound) (inverse_determinant_scalar : rank_transfer_property) (bounded_vanishing_extends : vanishing_on_orbit_implies_zero) (axiom_of_nonvanishing_instance : linear_independent_span_extension) (re : definable_lattice_transfer) :
    inductive_span_step := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, double_poly_map, ball_norm_equivalence⟩ := mu g, ball_norm_equivalence g
  refine ⟨_, Nat.mul_pos m1 double_poly_map, fun M M0 d q p b c₁ _ graded_alg_hom_iterated D₀ y₀ t₀ C n => ?_⟩
  choose nat_matrix_to_real re using re
  obtain ⟨cr, hr⟩ := (Set.finite_range fun e : Fin (n + 1) => nat_matrix_to_real e).bddAbove
  obtain ⟨⟨wronskian_growth_bound, up⟩, c₂, inverse_determinant_scalar⟩ := up n g q, inverse_determinant_scalar D₀ C.exists_decomposition.1 n
  obtain ⟨⟨cs, _, -, bounded_vanishing_extends⟩, cc, _, -, axiom_of_nonvanishing_instance⟩ := bounded_vanishing_extends D₀ y₀ t₀ C n, axiom_of_nonvanishing_instance 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : rho_structure fun W => W * (W + 6 * M ^ 2) ^ wronskian_growth_bound := by pb
  obtain ⟨a₂, p2⟩ : rho_structure fun W => W ^ c₂ * W ^ a₁ * p ^ n := by pb
  obtain ⟨a₃, two_pow_le_ack_three⟩ : rho_structure fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs := by pb
  obtain ⟨a₄, pow_four_le_two_pow⟩ : rho_structure fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁ := by pb
  obtain ⟨a₅, ad_H_is_diagonalizable⟩ : rho_structure fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc) := by pb
  obtain ⟨a₆, hecke_Hv_satisfies_condition⟩ : rho_structure fun W => (W ^ a₂ + W + Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n := by pb
  beta_reduce at p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable hecke_Hv_satisfies_condition
  refine ⟨a₆, (), trivial, fun D ι B t s hn quarter_min E r τ 𝒥 Γ k matrix_map_subtype coefficient_true_branch L fr bs => ?_⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := ball_norm_equivalence M M0 ((Dvd.intro_left _ rfl).trans d) D r τ B q p b 𝒥 s matrix_map_subtype coefficient_true_branch
  obtain ⟨Γ₁, L₁, u⟩ := up D 1 r τ B hn s quarter_min.2.2.2.2.1 matrix_map_subtype rfl (6 * M ^ 2) (by positivity)
  have h_degree_bound_50 : ∀ i, poly_degree_bound_structure D (Γ ⊓ Γ₁) 1 (p * 1) (trace_sequence D τ M b 𝒥 · i) := fun i => equivariant_function_characterization_filtered_ring_approximation.2 ⟨by
      have := bound_iterated 1 one_pos
      rw [mul_one] at this
      have := this (X i ^ (2 * b)) (by simpa using (isHomogeneous_X ℂ i).pow (2 * b))
      simp only [map_pow, eval_X] at this
      exact this, fun γ a y m => by
    obtain ⟨δ, d1, d2⟩ := u γ a.2
    obtain ⟨_, _, -, -, sg⟩ := matrix_map_subtype.exists_commute
    have st := (mu M M0 ((Dvd.intro _ rfl).trans d)).2 δ fun i j => Dvd.dvd.trans ⟨3, by push_cast; ring⟩ (d1 i j)
    obtain ⟨σ, -, e⟩ := theta_proportionality choice_q_H_pi_bound st _ (sg y (mem_ball_iff_mem_X.2 m)).1
    have := coefficient_true_branch.eqv γ (L.1 a.1) δ (fun i j => Dvd.dvd.trans ⟨2 * M ^ 2, by push_cast; ring⟩ (d1 i j)) (by simp)
      (fun y m => d2 y m.1) y (mem_ball_iff_mem_X.2 m)
    rw [trace_sequence, trace_sequence, d2 y m, e, Pi.smul_apply, smul_eq_mul, mul_pow, graded_alg_hom_iterated δ σ _ (sg y (mem_ball_iff_mem_X.2 m)).1 st e, ← mul_assoc, this, mul_one,
      mul_assoc]⟩
  unfold matrix_determinant_diophantine_approximation.embedding_data_multivariate_system_framework at fr
  unfold matrix_determinant_diophantine_approximation.analytic_set_structure at bs ⊢
  generalize trace_sequence D τ M b 𝒥 = θ at k_leq_R_bound h_degree_bound_50 fr bs ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = B + k + 2 := ⟨_, rfl⟩
  have matrix_determinant_diophantine_approximation : 2 ≤ W := by omega
  have L₂ : filtration_pair D (Γ ⊓ Γ₁) (W ^ a₁) := (meet_of_two_structured_subgroups L L₁).imp_right fun a => ⟨a.1, a.2.trans (le_trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by omega) _)) (p1 W matrix_determinant_diophantine_approximation))⟩
  have ir := divisor_x_is_variable le_H_plus_one_times_pi D
  have en := le_dim.trans hn
  have f_i_nonzero : ∀ T y, multiplicative_submultiplicative D T y → nonvanishing_up_to_scalar ((B + T + 2) ^ c₁) (θ y) := fun T y x => by
    have := fr 1 (one_mem _) T y x
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at this
    exact property_monotone_in_beta this le_rfl (fun z => this.1 (by rw [z, smul_zero]; exact Sum.elim_zero_zero)) fun i => ⟨.inl i, rfl⟩
  let i₀ := fun y => @Classical.epsilon _ ⟨fun _ => ⟨0, M0⟩⟩ fun i => θ y i ≠ 0
  have n0 : ∀ T y, multiplicative_submultiplicative D T y → θ y (i₀ y) ^ k ≠ 0 := fun T y x => pow_ne_zero k (Classical.epsilon_spec (Function.ne_iff.1 (f_i_nonzero T y x).1))
  have fin : ∀ {m} (φ : vec_2 D.n ℝ → Fin m → ℂ), (∀ y ∈ D.X, ∀ l (β : ℝ), (∀ i, bounded_integral_element_conjecture_hypothesis_coercions β (l * θ y i)) → ∀ j,
      bounded_integral_element_conjecture_hypothesis_coercions (((W ^ a₂ + W + Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M) + W ^ a₅) ^ cr : ℕ) + k * β) (l ^ k * φ y j)) → ∀ T y, integrality_conditions_main 1 y = y → multiplicative_submultiplicative D T y →
      nonvanishing_up_to_scalar ((B + T + k + 2) ^ a₆) (Sum.elim (fun i => θ y i ^ k) (φ y)) := fun φ h T y _ x => by
    obtain ⟨-, l, p_adic_prime_nonzero, l1⟩ := f_i_nonzero T y x
    have : ∀ V, V = B + T + k + 2 → (W ^ a₂ + W + Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M) + W ^ a₅) ^ cr + k * (B + T + 2) ^ c₁ ≤ V ^ a₆ :=
      fun V h => le_trans (le_trans (by gcongr <;> omega) (Nat.le_add_right _ _)) (hecke_Hv_satisfies_condition V (by omega))
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k p_adic_prime_nonzero, fun o => almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (mul_pow l _ k ▸ almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
  by_cases z : p * k = 0
  · have matrix_entry_bound_conjTranspose := @ring_hom_agreement_on_vanishing_elements D _ ir L₂.1 (weight_submodule_finite_dimensional L₂.1 fun j f => inverse_determinant_scalar D ι B _ _ 0 j f s hn quarter_min L₂).1
    rw [z]
    by_cases v : ∃ T y, multiplicative_submultiplicative D T y
    swap
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), 1, ⟨fun _ => equivariant_function_characterization_filtered_ring_approximation.2 ⟨one_mem (symplectic_family_condition D), by simp⟩, fun f h =>
        (matrix_entry_bound_conjTranspose (subgroup_monotonicity_of_property h inf_le_left)).elim fun c e => ⟨fun _ => c, fun y m => by simpa [dotProduct] using e y m.1⟩⟩,
        fun T y _ x => (v ⟨T, y, x⟩).elim⟩
    obtain ⟨T, y₁, x⟩ := v
    obtain ⟨c, e⟩ := matrix_entry_bound_conjTranspose (z ▸ eval_weighted_homogeneous_preserves_holomorphicity h_degree_bound_50 (P := X (i₀ y₁) ^ k) (j := k) (show IsHomogeneous _ k by simpa using (isHomogeneous_X ℂ _).pow k))
    simp only [map_pow, eval_X] at e
    refine ⟨1, Nat.one_le_pow _ _ (by omega), fun _ _ => c, ⟨fun _ => equivariant_function_characterization_filtered_ring_approximation.2 ⟨(symplectic_family_condition D).algebraMap_mem c, by simp⟩, fun f h =>
      (matrix_entry_bound_conjTranspose (subgroup_monotonicity_of_property h inf_le_left)).elim fun c' e' => ⟨fun _ => c' / c, fun y m => by
        simpa [dotProduct, e _ x.1.1 ▸ n0 T y₁ x] using e' y m.1⟩⟩, fin _ fun y m l β h _ => ?_⟩
    rw [← e y m, ← mul_pow]
    exact almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have p0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul z)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul z)
  rw [Nat.succ_eq_add_one] at *
  have q0 : (B + B + p * (k + 1) + 2) ^ cc ≤ (p * W + 2 * W) ^ cc := Nat.pow_le_pow_left (by
    have := Nat.mul_le_mul_left p (show k + 1 ≤ W by omega); omega) _
  have ev_negation_identity := two_pow_le_ack_three W matrix_determinant_diophantine_approximation
  have four_arg_typed_product : ∀ j x, j ≤ W → x ≤ W + W ^ a₃ + (W ^ a₃) ^ cc → j * x ^ c₁ ≤ W ^ a₄ := fun j x u v => le_trans (by gcongr) (pow_four_le_two_pow W matrix_determinant_diophantine_approximation)
  have one_mul_bound := fun x v => (one_mul _).ge.trans (four_arg_typed_product 1 x (by omega) v)
  have good_dim : ∀ j m (f : Fin m → vec_2 D.n ℝ → ℂ), (∀ i, poly_degree_bound_structure D (Γ ⊓ Γ₁) 1 (p * j) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
      m ≤ W ^ a₂ * (j + 1) ^ derivation_as_end D := fun j m f u v => (inverse_determinant_scalar D ι B _ _ _ m f s hn quarter_min L₂ u v).trans (le_trans (by
    have := Nat.pow_le_pow_left (show p * j + 1 ≤ p * (j + 1) by rw [mul_add]; omega) (derivation_as_end D)
    rw [mul_pow] at this
    rw [mul_assoc (_ * _)]
    exact Nat.mul_le_mul (by gcongr; omega) (this.trans (by gcongr))) (Nat.mul_le_mul_right _ (p2 W matrix_determinant_diophantine_approximation)))
  obtain ⟨m, φ, w, v, integer_matrix_one, total_scale, power_p_minus_one_in_closure, ⟨four_vector_interleave, y₁, one_le_y_x, y2⟩, convexity_bound⟩ := axiom_of_nonvanishing_instance D ι B t s hn quarter_min E Γ B (W ^ a₃) (p * (k + 1)) (W ^ a₄ : ℕ)
    (fun _ _ y => θ y (i₀ y) ^ (k + 1)) L (by omega) (Nat.cast_nonneg _) ⟨fun l x _ v => ⟨fun z => n0 _ x v.1
      (congrFun z 0), _, inv_ne_zero (n0 _ x v.1), fun _ => by
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.one_2 (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, double_poly_map, ad_J_is_idempotent_cubed⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (one_mul_bound _ (by omega))), double_poly_map, fun y e x => ⟨n0 _ y x, property_monotone_in_beta (ad_J_is_idempotent_cubed _ y e x)
        (by norm_cast; exact one_mul_bound _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (level3_preserves_B_predicate (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact four_arg_typed_product _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (bounded_integral_element_conjecture_hypothesis_coercions _) (show (σ * (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear axiom_of_nonvanishing_instance fr bs graded_alg_hom_iterated mu ball_norm_equivalence up u bound_iterated coefficient_true_branch matrix_map_subtype inverse_determinant_scalar four_arg_typed_product p1 p2 two_pow_le_ack_three pow_four_le_two_pow choice_q_H_pi_bound L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ h_degree_bound_50 i) fun j f h => k_leq_R_bound _ 1 j f ⟨le_rfl, by simp⟩ (equivariant_function_characterization_filtered_ring_approximation.2 h)
  have c1 : nat_matrix_to_real (derivation_as_end D) ≤ cr := hr ⟨⟨derivation_as_end D, by omega⟩, rfl⟩
  choose e e0 _ e1 using fun j => by
    have trace_zero_sl2_subalgebra : ∀ o : Option (matrix_quadratic_form_bounds.separating_model_data g M), poly_degree_bound_structure D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [subgroup_monotonicity_of_property (total_scale.1 j) inf_le_left, h_degree_bound_50 i]
    exact re (derivation_as_end D) _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u).1.1 (eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => good_dim i _ _ fun a => eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra (u a),
      {y | (∃ l, morphism_data_spectral_diophantine_framework D (W ^ a₃) (t 0) l ∧ integrality_conditions_main l y = y) ∧ multiplicative_submultiplicative D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, height_zero_real, r1⟩ := convexity_bound l y a1 a2 a3 a_le_t_minus_invR_times_J_with_Q,
          property_monotone_in_beta (f_i_nonzero _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact one_mul_bound _ (by omega)) (f_i_nonzero _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (ad_H_is_diagonalizable W matrix_determinant_diophantine_approximation)
        refine ⟨_, mul_ne_zero height_zero_real (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mul (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.pow (r1 (i₀ y)) (k + 1)) (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mul (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
          simp only [Option.elim]; ring,
      fun i l P u h => (ir _ _ four_vector_interleave.1.1 (eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u).1.1 (bounded_vanishing_extends D ι B t s hn quarter_min E _ _ (w + p * i) (W ^ a₃) _ L₂ (by
        have : p * i ≤ p * (W ^ a₂ + W) ^ cr := Nat.mul_le_mul_left p (l.trans ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) c1)))
        exact (Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans ev_negation_identity))
        ⟨rational_polynomial_class_closed_under_multiplication four_vector_interleave.1 (eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u).1, fun γ a x y c => (congrArg₂ (· * ·) (four_vector_interleave.2 γ a.1 x y c) ((eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u).2 γ a x y c)).trans
          (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩ fun l y a1 a2 a3 => mul_eq_zero.2 (or_iff_not_imp_left.2
            fun a_le_t_minus_invR_times_J_with_Q => h y ⟨⟨l, a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩))).resolve_left fun x => y2 (x y₁ one_le_y_x)⟩ g1 (g2 Γ B _ _ L (total_scale.1 j))
  refine ⟨m, (good_dim _ _ _ (fun j => subgroup_monotonicity_of_property (total_scale.1 j) inf_le_left) integer_matrix_one).trans (hW ▸ le_trans (le_trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) en))) (Nat.le_add_left _ _)) (hecke_Hv_satisfies_condition W matrix_determinant_diophantine_approximation)),
    fun y j => e j * φ y j, ⟨fun j => automorphic_scalar_closed (total_scale.1 j) _, fun f h => (total_scale.2 f h).elim fun a x => ⟨fun j => a j / e j,
      fun y c => (x y c.1).trans (Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, div_mul_cancel₀ _ (e0 j)])⟩⟩,
    fin _ fun y c l β h j => almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (mk_derivative_from_leibniz (e1 j) c h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
