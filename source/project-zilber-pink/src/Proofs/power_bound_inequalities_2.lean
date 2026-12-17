import Proofs.lie_symplectic_action
import Proofs.free_lattice_comm_instances
import Proofs.growth_bound_predicates_2
import Proofs.conjecture_ratios_lattice
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.H
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
open W (structure_ambient_group_axioms definable_lattice_transfer)
open matrix_quadratic_form_bounds (symm_implies rational_theta_series)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {κ κ' : Type} {β β' : ℝ}
theorem polynomial_bound_witness_exists {f : ℕ → ℕ} {e : ℕ} (h : ∀ W, 2 ≤ W → f W ≤ W ^ e) : ∃ a, a = e ∧ ∀ W, 2 ≤ W → f W ≤ W ^ a := ⟨e, rfl, h⟩
theorem sum_of_power_bounds_filtration_bound_helpers {W x y i j : ℕ} (w : 2 ≤ W) (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x + y ≤ W ^ (i + j + 1) := by
  have u := a.trans (Nat.pow_le_pow_right (by omega) (i.le_add_right j))
  have v := b.trans (Nat.pow_le_pow_right (by omega) (j.le_add_left i))
  have := Nat.mul_le_mul_left (W ^ (i + j)) w
  rw [pow_succ]; omega
theorem product_of_power_bounds_filtration_bound_helpers {W x y i j : ℕ} (a : x ≤ W ^ i) (b : y ≤ W ^ j) : x * y ≤ W ^ (i + j) := (Nat.mul_le_mul a b).trans_eq (pow_add _ _ _).symm
theorem power_of_power_bound {W x i c : ℕ} (a : x ≤ W ^ i) : x ^ c ≤ W ^ (i * c) := (Nat.pow_le_pow_left a _).trans_eq (pow_mul _ _ _).symm
theorem nat_le_self_power {W c : ℕ} (w : 2 ≤ W) : c ≤ W ^ c := (Nat.lt_pow_self w).le
theorem nat_le_self_first_power (W : ℕ) : W ≤ W ^ 1 := (pow_one W).ge
set_option maxHeartbeats 800000 in
theorem opaque_main_result_hypothesis_dim88_inductive_step (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (mu : conjecture_8_statement) (up : group_action_compatibility_property) (ball_norm_equivalence : polynomial_eval_growth_bound_matrix_determinant_diophantine_approximation) (fg : commuting_set_cardinality_bound) (inverse_determinant_scalar : linear_independence_bound_exponent_48) (bounded_vanishing_extends : conjecture_vanishing_exponent_56) (axiom_of_nonvanishing_instance : almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.main_hypothesis_80) (re : almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.conjecture_integer_relation_bound_conjecture_hypothesis_coercions) :
    almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.hypothesis_dim88_inductive_step := fun g => by
  obtain ⟨⟨M₁, m1, mu⟩, M₂, double_poly_map, ball_norm_equivalence⟩ := mu g, ball_norm_equivalence g
  refine ⟨_, Nat.mul_pos m1 double_poly_map, fun M M0 d q p b c₁ _ graded_alg_hom_iterated D₀ y₀ t₀ C n => ?_⟩
  obtain ⟨cr, hr⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_choice_functional re n
  obtain ⟨⟨wronskian_growth_bound, up⟩, c₂, inverse_determinant_scalar⟩ := up n g q, inverse_determinant_scalar D₀ C.exists_decomposition.1 n
  obtain ⟨⟨cs, _, -, bounded_vanishing_extends⟩, cc, _, -, axiom_of_nonvanishing_instance⟩ := bounded_vanishing_extends D₀ y₀ t₀ C n, axiom_of_nonvanishing_instance 1 one_pos D₀ y₀ t₀ C n
  obtain ⟨a₁, poly_bound_witness, p1⟩ := polynomial_bound_witness_exists (f := fun W => W * (W + 6 * M ^ 2) ^ wronskian_growth_bound) fun W w => product_of_power_bounds_filtration_bound_helpers (nat_le_self_first_power W) (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (nat_le_self_first_power W) (nat_le_self_power w)))
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq poly_bound_witness
  obtain ⟨a₂, h_poly_bound_9, p2⟩ := polynomial_bound_witness_exists (f := fun W => W ^ c₂ * W ^ a₁ * p ^ n) fun W w => product_of_power_bounds_filtration_bound_helpers (product_of_power_bounds_filtration_bound_helpers le_rfl le_rfl) (power_of_power_bound (nat_le_self_power w))
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq h_poly_bound_9
  obtain ⟨a₃, h_a3_bound, two_pow_le_ack_three⟩ := polynomial_bound_witness_exists (f := fun W => (p * W + 2 * W) ^ cc + (W + W ^ a₁ + ((p * W + 2 * W) ^ cc + p * (W ^ a₂ + W) ^ cr)) ^ cs) fun W w => sum_of_power_bounds_filtration_bound_helpers w (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (product_of_power_bounds_filtration_bound_helpers (nat_le_self_power w) (nat_le_self_first_power W)) (product_of_power_bounds_filtration_bound_helpers (nat_le_self_power w) (nat_le_self_first_power W)))) (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (sum_of_power_bounds_filtration_bound_helpers w (nat_le_self_first_power W) le_rfl) (sum_of_power_bounds_filtration_bound_helpers w (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (product_of_power_bounds_filtration_bound_helpers (nat_le_self_power w) (nat_le_self_first_power W)) (product_of_power_bounds_filtration_bound_helpers (nat_le_self_power w) (nat_le_self_first_power W)))) (product_of_power_bounds_filtration_bound_helpers (nat_le_self_power w) (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w le_rfl (nat_le_self_first_power W)))))))
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq h_a3_bound
  obtain ⟨a₄, h_pow_four, pow_four_le_two_pow⟩ := polynomial_bound_witness_exists (f := fun W => W * (W + W ^ a₃ + (W ^ a₃) ^ cc) ^ c₁) fun W w => product_of_power_bounds_filtration_bound_helpers (nat_le_self_first_power W) (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (sum_of_power_bounds_filtration_bound_helpers w (nat_le_self_first_power W) le_rfl) (power_of_power_bound le_rfl)))
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq h_pow_four
  obtain ⟨a₅, a5_witness, ad_H_is_diagonalizable⟩ := polynomial_bound_witness_exists (f := fun W => W * (W ^ a₄ + (W ^ a₃ + W ^ a₄ + 2) ^ cc)) fun W w => product_of_power_bounds_filtration_bound_helpers (nat_le_self_first_power W) (sum_of_power_bounds_filtration_bound_helpers w le_rfl (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (sum_of_power_bounds_filtration_bound_helpers w le_rfl le_rfl) (nat_le_self_power w))))
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq a5_witness
  obtain ⟨a₆, a6_witness, hecke_Hv_satisfies_condition⟩ := polynomial_bound_witness_exists (f := fun W => (W ^ a₂ + W + Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M) + W ^ a₅) ^ cr + W * W ^ c₁ + W ^ a₂ * W ^ n) fun W w => sum_of_power_bounds_filtration_bound_helpers w (sum_of_power_bounds_filtration_bound_helpers w (power_of_power_bound (sum_of_power_bounds_filtration_bound_helpers w (sum_of_power_bounds_filtration_bound_helpers w (sum_of_power_bounds_filtration_bound_helpers w le_rfl (nat_le_self_first_power W)) (nat_le_self_power w)) le_rfl)) (product_of_power_bounds_filtration_bound_helpers (nat_le_self_first_power W) le_rfl)) (product_of_power_bounds_filtration_bound_helpers le_rfl le_rfl)
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq a6_witness
  beta_reduce at p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable hecke_Hv_satisfies_condition
  have := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level (show Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M) ≤ M ^ (g + g) by simp)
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
  unfold embedding_data_multivariate_system_framework at fr
  unfold analytic_set_structure at bs ⊢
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
    refine ⟨fun z => n0 T y x (congrFun z (.inl _)), _, pow_ne_zero k p_adic_prime_nonzero, fun o => conjecture_hypothesis_coercions.P.mono ?_
      (show ((_ : ℕ) + k * (B + T + 2) ^ c₁ : ℝ) ≤ _ by exact mod_cast this _ rfl)⟩
    rcases o with i | j
    exacts [conjecture_hypothesis_coercions.P.mono (mul_pow l _ k ▸ conjecture_hypothesis_coercions.P.pow (l1 i) k) (le_add_of_nonneg_left (Nat.cast_nonneg _)), h y x.1.1 l _ l1 j]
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
    exact conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.pow (h _) k) (le_add_of_nonneg_left (Nat.cast_nonneg _))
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
        rw [inv_mul_cancel₀ (n0 _ x v.1)]; exact conjecture_hypothesis_coercions.P.mono conjecture_hypothesis_coercions.P.one_2 (Nat.cast_nonneg _)⟩, fun i l h => by
      obtain ⟨m, m1, φ, double_poly_map, ad_J_is_idempotent_cubed⟩ := bs i _ l h
      refine ⟨m, φ, Nat.cast_le.2 (m1.trans (one_mul_bound _ (by omega))), double_poly_map, fun y e x => ⟨n0 _ y x, property_monotone_in_beta (ad_J_is_idempotent_cubed _ y e x)
        (by norm_cast; exact one_mul_bound _ (by omega)) (fun z => n0 _ y x (congrFun z none)) (by
          rintro (_ | j); exacts [⟨.inl _, rfl⟩, ⟨.inr j, rfl⟩]), fun γ a => ?_⟩⟩
      obtain ⟨-, σ, s0, s1⟩ := fr γ a _ y x
      refine ⟨fun z => n0 _ _ (level3_preserves_B_predicate (L.1 a) x) (congrFun z 0), _, pow_ne_zero (k + 1) s0, fun o => conjecture_hypothesis_coercions.P.mono ?_
        (show ((k + 1 : ℕ) * (B + ((W ^ a₃) ^ cc : ℕ) + 2) ^ c₁ : ℝ) ≤ _ by norm_cast; exact four_arg_typed_product _ _ (by omega) (by omega))⟩
      fin_cases o
      · exact mul_pow σ _ _ ▸ conjecture_hypothesis_coercions.P.pow (s1 (.inl _)) (k + 1)
      · exact (congrArg (bounded_integral_element_conjecture_hypothesis_coercions _) (show (σ * (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p * θ y (i₀ y))) ^ (k + 1) = σ ^ (k + 1) *
          (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (p * (k + 1)) * θ y (i₀ y) ^ (k + 1)) by ring)).mp (conjecture_hypothesis_coercions.P.pow (s1 (.inr (i₀ y))) (k + 1))⟩
  clear axiom_of_nonvanishing_instance fr bs graded_alg_hom_iterated mu ball_norm_equivalence up u bound_iterated coefficient_true_branch matrix_map_subtype inverse_determinant_scalar four_arg_typed_product p1 p2 two_pow_le_ack_three pow_four_le_two_pow choice_q_H_pi_bound L₁
  obtain ⟨g1, g2⟩ := fg D _ _ p _ θ s L₂ p0 (fun i => mul_one p ▸ h_degree_bound_50 i) fun j f h => k_leq_R_bound _ 1 j f ⟨le_rfl, by simp⟩ (equivariant_function_characterization_filtered_ring_approximation.2 h)
  obtain ⟨sigma_embedding_s_component, c1, h_obtained_8⟩ := hr (derivation_as_end D) (by omega)
  choose e e0 _ e1 using fun j => by
    have trace_zero_sl2_subalgebra : ∀ o : Option (matrix_quadratic_form_bounds.separating_model_data g M), poly_degree_bound_structure D (Γ ⊓ Γ₁) 1 (p * o.elim (k + 1) fun _ => 1) fun y => o.elim (φ y j) (θ y) := by
      rintro (_ | i); exacts [subgroup_monotonicity_of_property (total_scale.1 j) inf_le_left, h_degree_bound_50 i]
    exact h_obtained_8 _ _ D.X (φ · j) θ (k + 1) (W ^ a₂) (W ^ a₅ : ℕ) k.succ_pos (Nat.cast_nonneg _) ⟨fun _ _ P P' u u' h =>
      ir _ _ (eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u).1.1 (eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra u').1.1 fun y a => (map_mul _ _ _).symm.trans (h y a),
      fun i _ P u => good_dim i _ _ fun a => eval_weighted_homogeneous_preserves_holomorphicity trace_zero_sl2_subalgebra (u a),
      {y | (∃ l, morphism_data_spectral_diophantine_framework D (W ^ a₃) (t 0) l ∧ integrality_conditions_main l y = y) ∧ multiplicative_submultiplicative D (W ^ a₃) y ∧ v y ≠ 0}, fun y a => a.2.1.1.1, fun y ⟨⟨l, a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ => by
        obtain ⟨⟨-, σ, s0, s1⟩, -, ρ, height_zero_real, r1⟩ := convexity_bound l y a1 a2 a3 a_le_t_minus_invR_times_J_with_Q,
          property_monotone_in_beta (f_i_nonzero _ y a3) (β' := (W ^ a₄ : ℕ)) (by norm_cast; exact one_mul_bound _ (by omega)) (f_i_nonzero _ y a3).1 fun i => ⟨i, rfl⟩
        have : ∀ j ≤ W, (j * ((W ^ a₄ : ℕ) + ((W ^ a₃ : ℕ) + (W ^ a₄ : ℕ) + 2) ^ cc) : ℝ) ≤ (W ^ a₅ : ℕ) := fun j l => by
          norm_cast; exact (Nat.mul_le_mul_right _ l).trans (ad_H_is_diagonalizable W matrix_determinant_diophantine_approximation)
        refine ⟨_, mul_ne_zero height_zero_real (mul_ne_zero s0 (n0 _ y a3)), ?_⟩
        rintro (_ | i)
        · convert conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.mul (conjecture_hypothesis_coercions.P.pow (r1 (i₀ y)) (k + 1)) (conjecture_hypothesis_coercions.P.mul (conjecture_hypothesis_coercions.P.pow (s1 none) k) (s1 (some j))))
            (le_of_eq_of_le (by push_cast; ring) (this (k + 1) (by omega))) using 1
          simp only [Option.elim]; ring
        · convert conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.mul (r1 i) (s1 none)) (le_of_eq_of_le (by push_cast; ring) (this 1 (by omega))) using 1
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
    fin _ fun y c l β h j => conjecture_hypothesis_coercions.P.mono ((e1 j).2 y c l β h) (add_le_add_left ?_ _)⟩
  norm_cast
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c1)
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.H
