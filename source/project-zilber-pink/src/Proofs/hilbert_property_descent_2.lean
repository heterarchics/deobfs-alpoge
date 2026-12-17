import Proofs.hilbert_property_descent
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Ab.H
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_quadratic_form_bounds (triplet_structure matrix_over)
section
variable {g : ℕ} (M N b c p : ℕ) (q : ℚ) (D : data_bundle_almost_complex_lattice_automorphic) (l : sq_matrix D.n ℚ) (r : Fin D.n → matrix_over g ℚ) (τ : vec_2 D.n ℝ → triplet_structure g) (𝒥 : vec_2 D.n ℝ → ℂ)
  (Γ : Subgroup (gl_int D.n)) (X : ℕ)
variable {M N b c p q D l r τ 𝒥 Γ X}
end
theorem main_theorem_hilbert_property_descent (main_result_48 : def_descent_approximation_framework_5) (holds_cone_pullback_descent : def_descent_approximation_framework_6) (opaque_quadratic_form_transfer_conclusion : hypothesis_g) {D₀ H₀ : data_bundle_almost_complex_lattice_automorphic} {t₀ φ₀ c₀} (s₀ : irreducibility_and_nonzero D₀) (i₀ : D₀.matroid_isomorphism D₀ t₀) (q₀ : t₀ * t₀ = 1)
    (u₀ : algebra_homomorphism_data D₀ t₀ H₀ φ₀ c₀) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 65) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (q' : ℚ) => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 65) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (p : ℕ) => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 65) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (p' : ℕ) => 0 < p ∧ 0 < p' ∧ ∀ g q c, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds q).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c)))))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 66) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun e => ∀ M N b a D ι X t α l l₀ r τ 𝒥 Γ,
      irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι (fun _ => t₀) (fun _ => t) → admissible_automorphism D X α → l * α = α * t → l₀ = l ∨ l₀ = 1 →
      base_change_data (g := g) M N b c (p * a) q D l₀ r τ 𝒥 Γ X → ∃ H φ ι' r' h_j_2 Γ', algebra_homomorphism_data D l H φ (integrality_conditions_main (α * ι) c₀) ∧ denominators_bounded_by 1 φ ∧
        φ * ι' = α * ι * φ₀ ∧ H.n ≤ n ∧ X ≤ (X + 2) ^ e ∧ theta_functoriality H₀ H ι' ((X + 2) ^ e) ((X + 2) ^ e) ∧ (D.matroid_isomorphism D l ∧ l * l = 1) ∧
        base_change_data M N b e (p' * a) (q * q') H 1 r' (fun x => τ (integrality_conditions_main φ x + integrality_conditions_main (α * ι) c₀)) h_j_2 Γ' ((X + 2) ^ e) ∧
        (∀ γ ∈ Γ, map_int_to_rat γ * l = l * map_int_to_rat γ → ∃ γ' ∈ Γ', ∀ y, integrality_conditions_main φ (multiplicative_action_instance γ' y) + integrality_conditions_main (α * ι) c₀ = multiplicative_action_instance γ (integrality_conditions_main φ y + integrality_conditions_main (α * ι) c₀)) ∧
        ∀ k c₂, analytic_set_structure H (fun x => τ (integrality_conditions_main φ x + integrality_conditions_main (α * ι) c₀)) M (N * (p' * a)) (N * b) (h_j_2 ^ N) Γ' ((X + 2) ^ e) c₂ 1 k →
          analytic_set_structure D τ M (N * (p * a)) (N * b) (𝒥 ^ N) Γ X ((e + 2) * c₂) l k := by
  obtain ⟨c₁, q', main_result_48⟩ := main_result_48 D₀ t₀ H₀ φ₀ c₀ s₀ i₀ q₀ u₀ n
  obtain ⟨p, p', p0, p1, holds_cone_pullback_descent⟩ := holds_cone_pullback_descent n q'
  refine ⟨q', p, p', p0, p1, fun g q c => ?_⟩
  obtain ⟨c₃, opaque_quadratic_form_transfer_conclusion⟩ := opaque_quadratic_form_transfer_conclusion q' n g q
  have : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds q).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c)))))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c₁) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 65) := ⟨fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.le⟩
  have : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds t₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds H₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds φ₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds q).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c)))))))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c₃) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 65) := ⟨fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.le⟩
  obtain ⟨e, he⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.exists_implies_eventually_at_top (P := fun e => ∀ X : ℕ, X + (X * 3 + 2) ^ c₁ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c₃ + (X + (X * 3 + 2) ^ c₁ + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using trace_bound_odd_powers (.X + (.X * 3 + 2) ^ c₁ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c₃ + (.X + (.X * 3 + 2) ^ c₁ + 2) ^ c))
  simp only [mul_comm _ 3] at he
  refine ⟨e, fun M N b a D ι X t α l l₀ r τ 𝒥 Γ s bounded_of_succ quarter_min ex ia la height_of_nat_inv_le_two o => ?_⟩
  obtain ⟨H, φ, ι', u, d1, e1, h_ceil_bound_6, kl, rel_index_multiplicative_formula, choice_q_H_pi_bound, dl, lv, sp⟩ := main_result_48 D ι X t X α l s bounded_of_succ quarter_min ex ia la
  obtain ⟨Γ', step_function_half, g1, g2⟩ := lv Γ X o.lv
  obtain ⟨hl, j, ideal_map_preservation, h_valuation_ratio, hj⟩ := holds_cone_pullback_descent D H l φ _ bounded_of_succ s rel_index_multiplicative_formula choice_q_H_pi_bound u kl
  generalize integrality_conditions_main (α * ι) c₀ = z at *
  obtain ⟨ψ, inv_apply_2⟩ := height_inv_inv_le u
  have fx : ∀ y ∈ H.X, integrality_conditions_main φ y + z ∈ symplectic_structure D (over_morphism_component_properties l) := fun y m => u.g_S_bound.le ⟨y, m, rfl⟩
  obtain ⟨f_i_nonzero, cm⟩ : symplectic_structure D (over_morphism_component_properties l) ⊆ symplectic_structure D (over_morphism_component_properties l₀) ∧ ∀ γ, map_int_to_rat γ * l = l * map_int_to_rat γ → map_int_to_rat γ * l₀ = l₀ * map_int_to_rat γ := by
    rcases height_of_nat_inv_le_two with rfl | rfl
    exacts [⟨subset_rfl, fun _ => id⟩, ⟨fun _ m => X_in_W_level_set.ge m.1, fun _ _ => by rw [mul_one, one_mul]⟩]
  have ring_int_embedding : ∀ y ∈ H.X, j y ≠ 0 := fun y m k => (pow_pos (positive_galois_analytic_approximation arc_relation_property_instance eventual_algebraicity_holds (fx y m).1) p).ne (by rw [← (hj y m).1, k]; simp)
  have ac : ∀ γ ∈ Γ, ∀ γ', map_int_to_rat γ * φ = φ * map_int_to_rat γ' → map_int_to_rat γ * l = l * map_int_to_rat γ → ∀ y, integrality_conditions_main φ (multiplicative_action_instance γ' y) + z = multiplicative_action_instance γ (integrality_conditions_main φ y + z) :=
    fun γ m γ' a b y => by
      obtain ⟨_, -, k⟩ := g1 γ m b
      rw [← of_equals, ← matrix_product_composition_filtered_ring_approximation, ← a, matrix_product_composition_filtered_ring_approximation, of_equals, multiplicative_action_instance, multiplicative_action_instance, mulVec_add]
      exact congrArg _ k.symm
  have hX := he X
  have m1 : (X + X + 2) ^ c₁ ≤ (3 * X + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have coordinate_growth_bound : ∀ y i, trace_sequence H (fun x => τ (integrality_conditions_main φ x + z)) M (N * b) ((fun y => 𝒥 (integrality_conditions_main φ y + z) * j y ^ a) ^ N) y i =
      j y ^ (a * N) * trace_sequence D τ M (N * b) (𝒥 ^ N) (integrality_conditions_main φ y + z) i := fun y i => by simp only [trace_sequence, Pi.pow_apply]; ring
  have co : ∀ γ ∈ Γ, ∀ γ', map_int_to_rat γ * φ = φ * map_int_to_rat γ' → map_int_to_rat γ * l = l * map_int_to_rat γ → ∀ y ∈ H.X, ∀ k,
      j (multiplicative_action_instance γ' y) ^ (a * N * k) * D.twisted_determinant (integer_cast_bound_at_level D γ) (integrality_conditions_main φ y + z) ^ (N * (p * a) * k) =
        H.twisted_determinant (integer_cast_bound_at_level H γ') y ^ (N * (p' * a) * k) * j y ^ (a * N * k) := fun γ m γ' a b y v k => by
    rw [mul_comm N, mul_comm N, mul_assoc p, mul_assoc p, mul_assoc p', mul_assoc p', pow_mul _ p, pow_mul _ p', ← mul_pow, ← mul_pow,
      (hj y v).2 γ (o.lv.1 m) γ' a b]
  refine ⟨H, φ, ι', _, fun y => 𝒥 (integrality_conditions_main φ y + z) * j y ^ a, Γ', u, d1, e1, u.hom.2.1.ge.trans ((rank_le_height φ).trans bounded_of_succ), by omega,
    monotone_pair_relation_in_Y h_ceil_bound_6 (by omega), ⟨rel_index_multiplicative_formula, choice_q_H_pi_bound⟩, ⟨monotonicity_in_bound_parameter (opaque_quadratic_form_transfer_conclusion D l₀ r τ (X + (3 * X + 2) ^ c₁) bounded_of_succ s (monotone_pair_relation_in_Y quarter_min (by omega)).2.2.2.2.1
      (monotonicity_in_bound_parameter o.matrix_map_subtype (by omega)) l H φ z f_i_nonzero rel_index_multiplicative_formula choice_q_H_pi_bound (denominator_bound_monotone dl (by omega)) u d1 kl) (by omega),
      ⟨mul_pow_diophantine_bounds_and_eigenspaces ((hl _).2 ⟨𝒥, o.fiber_norm_scaling.1, fun _ _ => rfl⟩) ideal_map_preservation.1 a, o.fiber_norm_scaling.2.imp fun C k => ⟨k.1, fun y m => ?_⟩⟩,
      ⟨step_function_half.1, step_function_half.2.1, step_function_half.2.2.trans ((Nat.pow_le_pow_left (by omega) _).trans (show (3 * X + 2) ^ c₁ ≤ _ by omega))⟩,
      fun γ' m _ T y _ v => ?_⟩, fun γ m b => ?_, fun k c₂ ⟨m, one_le_I_one, F, ⟨f1, f2⟩, l_fixes_vector_c⟩ => ?_⟩
  · rw [← k.2 _ (f_i_nonzero (fx y m.1)), pow_mul, pow_mul, ← (hj y m.1).1, norm_mul, norm_pow]; ring
  · obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
    have := co γ m' γ' a1 a2 y v.1.1 1
    simp only [mul_one] at this
    refine bounded_family_scalar_rescaling (o.fr γ m' (cm γ a2) _ _ (f_i_nonzero (fx y v.1.1)).2 ((sp y v.1.1 T).1 v)) ?_
      (pow_ne_zero (a * N) (ring_int_embedding _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (step_function_half.1 m)) v.1.1))) one_ne_zero ?_
    · have h1 := he (X + T)
      have h2 : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ (X + T + (3 * (X + T) + 2) ^ c₁ + 2) ^ c := by gcongr <;> omega
      have h3 : (X + T + 2) ^ e ≤ ((X + 2) ^ e + T + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast (by omega : (X + (X + X + T + 2) ^ c₁ + 2) ^ c ≤ ((X + 2) ^ e + T + 2) ^ e)
    rintro (i | i)
    · rw [Sum.elim_inl, Sum.elim_inl, coordinate_growth_bound, ac γ m' γ' a1 a2, one_mul]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, coordinate_growth_bound, one_mul, ← mul_assoc (j _ ^ _), this, mul_assoc (H.twisted_determinant _ _ ^ _)]
  · obtain ⟨γ', a, -⟩ := g1 γ m b
    exact ⟨γ', (g2 γ').2 ⟨γ, m, a, b⟩, ac γ m γ' a b⟩
  have w := fun y m => pow_ne_zero (a * N * k) (ring_int_embedding y m)
  have product_height := fun i => (symplectic_family_condition H).mul_mem (equivariant_function_characterization_filtered_ring_approximation.1 (f1 i)).1 ((symplectic_family_condition H).pow_mem h_valuation_ratio (a * N * k))
  choose G h_main_conjunction G2 using fun i => (hl _).1 (product_height i).1
  have ad_cubed_eq_ad : ∀ i, ∀ y ∈ H.X, F y i = j y ^ (a * N * k) * G i (integrality_conditions_main φ y + z) := fun i y m => by
    rw [← G2 i y m, Pi.mul_apply, Pi.pow_apply, inv_pow, mul_comm (F y i), mul_inv_cancel_left₀ (w y m)]
  refine ⟨m, one_le_I_one.trans (by exact_mod_cast weight_function_sieve_bilinear_intersection_axioms (t := X + k) (Nat.pow_le_pow_left (by omega) e) (Nat.zero_le _) (by omega) le_rfl),
    fun x i => G i x, ⟨fun i => ⟨⟨h_main_conjunction i, ?_⟩, fun γ m b => ?_⟩, fun f h => ?_⟩, fun T x v v' => ?_⟩
  · obtain ⟨-, C, J, h⟩ := product_height i
    obtain ⟨C', h'⟩ := affine_substitution ψ (-integrality_conditions_main ψ z) C J
    refine ⟨C', J, u.g_S_bound ▸ Set.forall_mem_image.2 fun y m => ?_⟩
    exact ((congrArg norm (G2 i y m)).ge.trans (h y m)).trans ((congrArg (fun x => C * (1 + ‖x‖) ^ J) (inv_apply_2 y)).ge.trans (h' _))
  · obtain ⟨γ', a1, -⟩ := g1 γ m b
    have m' := (g2 γ').2 ⟨γ, m, a1, b⟩
    refine u.g_S_bound ▸ Set.forall_mem_image.2 fun y v => mul_left_cancel₀ (w _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (step_function_half.1 m')) v)) ?_
    rw [← ac γ m γ' a1 b, ← ad_cubed_eq_ad i _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (step_function_half.1 m')) v), ← mul_assoc, co γ m γ' a1 b y v, mul_assoc, ← ad_cubed_eq_ad i y v]
    exact (equivariant_function_characterization_filtered_ring_approximation.1 (f1 i)).2 γ' m' y v
  · obtain ⟨⟨h1, C, J, h2⟩, h3⟩ := h
    obtain ⟨C', h'⟩ := affine_substitution φ z C J
    obtain ⟨β, hβ⟩ := f2 (fun y => j y ^ (a * N * k) * f (integrality_conditions_main φ y + z)) (equivariant_function_characterization_filtered_ring_approximation.2 ⟨(symplectic_family_condition H).mul_mem ((symplectic_family_condition H).pow_mem ideal_map_preservation _)
      ⟨(hl _).2 ⟨f, h1, fun _ _ => rfl⟩, C', J, fun y m => (h2 _ (fx y m)).trans (h' y)⟩, fun γ' m y v => by
        obtain ⟨γ, m', a1, a2⟩ := (g2 γ').1 m
        rw [ac γ m' γ' a1 a2, h3 γ m' a2 _ (fx y v), ← mul_assoc, co γ m' γ' a1 a2 y v, mul_assoc]⟩)
    refine ⟨β, u.g_S_bound ▸ Set.forall_mem_image.2 fun y m => mul_left_cancel₀ (w y m) ((hβ y (X_in_W_level_set.ge m)).trans ?_)⟩
    rw [← smul_eq_mul, ← dotProduct_smul]
    exact congrArg _ (funext fun i => ad_cubed_eq_ad i y m)
  obtain ⟨y, m, rfl⟩ := u.g_S_bound.ge ⟨v'.1.1, v⟩
  refine bounded_family_scalar_rescaling (l_fixes_vector_c _ y (one_power_is_identity y) ((sp y m T).2 v')) ?_ one_ne_zero (w y m) ?_
  · have h1 := he (X + T + k)
    have h2 : (X + X + T + 2) ^ c₁ ≤ (3 * (X + T + k) + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast weight_function_sieve_bilinear_intersection_axioms (t := X + T + k) (Nat.pow_le_pow_left (by omega) e) (show (X + X + T + 2) ^ c₁ ≤ _ by omega) (by omega) le_rfl
  rintro (i | i)
  · rw [Sum.elim_inl, Sum.elim_inl, coordinate_growth_bound, mul_pow, ← pow_mul, one_mul]
  · exact (one_mul _).trans (ad_cubed_eq_ad i y m)
end almost_complex_lattice_automorphic.descent_approximation_framework.Ab.H
