import Proofs.bilinear_form_approximation
import Proofs.galois_analytic_approximation
import Proofs.equivariant_homomorphism
import Proofs.scalar_mul_congruence
import Proofs.lie_algebra_ad_stability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Std
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure height_growth_structure isomorphism_intertwining one_step_reduction irreducibility_and_nonzero theta_functoriality root_system_parameters multiplicative_submultiplicative)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property uniformly_expressible_family)
open L (gl_int_to_matrix_R)
open L (rat_det_mul coe_matrix_one hom_equivariance_of_ad field_property_instance gl_int_to_matrix_R_inv)
open W (commutant_of_lie_element)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (galois_fixed_point_implies_condition group_action_preserves_subset bool_flag_fin4 localized_domain_carrier_is_X)
variable {D₀ D D' : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n} {x y : vec_2 D.n ℝ} {l t α : sq_matrix D.n ℚ} {B Z : ℕ}

theorem commuting_intertwining {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : theta_functoriality D₀ D' ι' N X) {t₀ : sq_matrix D₀.n ℚ}
    {t' : sq_matrix D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ commutant_of_lie_element D', ω * t' = t' * ω) (e : g * map_to_real_x ι' = map_to_real_x ι)
    (h : ∀ ω ∈ commutant_of_lie_element D', ∃ ω' ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), g * over_morphism_component_properties ω = ω' * g) : map_to_real_x t * g = g * map_to_real_x t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((map_to_real_x t * g - g * map_to_real_x t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * map_to_real_x t = map_to_real_x t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (map_to_real_x t))
      (LinearMap.mulLeft ℝ (map_to_real_x t)))).2 (Set.forall_mem_image.2 fun z m => (rat_det_mul z t).symm.trans
        ((congrArg map_to_real_x (a.2 z m)).trans (rat_det_mul t z))) w'
    change (map_to_real_x t * g - g * map_to_real_x t') *ᵥ int_to_rat_coe (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show int_to_rat_coe ((ω * ι') *ᵥ x) = map_to_real_x (ω * ι') *ᵥ int_to_rat_coe x from funext fun i => by simp [int_to_rat_coe, map_to_real_x, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← rat_det_mul, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      rat_det_mul, rat_det_mul, rat_det_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * map_to_real_x ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← rat_det_mul, ← a.1, rat_det_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (map_to_real_x t * g - g * map_to_real_x t') *ᵥ int_to_rat_coe (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show int_to_rat_coe (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [int_to_rat_coe, e], mulVec_single_one] at this
  exact congrFun this i
theorem involution_preservation (a : D.matroid_isomorphism D l) (e : l * l = 1) : uniformly_expressible_family D (over_morphism_component_properties l) ∧ over_morphism_component_properties l * over_morphism_component_properties l = 1 :=
  have k := (rat_det_mul l l).symm.trans ((congrArg map_to_real_x e).trans coe_matrix_one)
  ⟨⟨⟨isUnit_det_of_right_inverse k, hom_equivariance_of_ad a.2.2⟩, a.2.2.2⟩, k⟩
theorem approximation_main_estimate (cn : image_density_property) (tr : lie_algebra_padic_definitions) (gp : gl_n_over_l) (st : one_step_reduction) (theta_specialization : isomorphism_existence) (quarter_min : involution_and_irreducible_submodule) {η : ℝ} (eta_pos : 0 < η) :
    simplified_uniform_bound fun c D _ y t => ∃ c₁ ≤ c, finset_inr_univ c₁ η D y fun i => over_morphism_component_properties (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, irreducibility_and_nonzero D → D.n = m → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → finset_inr_univ c η D (integrality_conditions_main ι y₀) fun i => over_morphism_component_properties (t i) := fun m => by
    by_cases h : ∃ D ι X t, irreducibility_and_nonzero D ∧ D.n = m ∧ theta_functoriality D₀ D ι X X ∧ root_system_parameters D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, quarter_min⟩ := quarter_min D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, bound_iterated, k_leq_R_bound⟩ := quarter_min D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := transfer_approximation_property cn tr gp st (bool_flag_fin4 hy) (fun i => over_morphism_component_properties (t' i)) eta_pos (fun i => let r := involution_preservation (k_leq_R_bound i).1 (k_leq_R_bound i).2.1
      ⟨⟨r.1.1, fun y m => (localized_domain_carrier_is_X hy).ge (r.1.2 y ((localized_domain_carrier_is_X hy).le m))⟩, r.2, (k_leq_R_bound i).2.2.1⟩) bound_iterated
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := theta_specialization D₀ D' ι' D ι _ _ _ _ C.exists_decomposition.1 a a' b b' e.symm
    have k : g *ᵥ integrality_conditions_main ι' y₀ = integrality_conditions_main ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.exists_decomposition.2.2.2⟩ fun i => commuting_intertwining b (d' i) (d i) g2 eta2_over_eta3_cubed
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem gamma_in_level3_implies_L_property (h : γ ∈ D.tag_of 3) : preserves_structure D.L D.y₀ γ := (((field_property_instance D 3).1 γ).1 h).1
theorem mapping_identity (γ : gl_int D.n) : map_to_real_x (map_int_to_rat γ) = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem casted_element_in_set (property_downward : joint_property_prop) (s : irreducibility_and_nonzero D) (h : γ ∈ D.tag_of 3) : gl_int_to_matrix_R ℝ γ ∈ height_growth_structure D := by
  choose A hA using (((field_property_instance D 3).1 γ).1 h).2
  exact mapping_identity γ ▸ property_downward D _ 1 s ((field_property_instance D 3).2 γ (gamma_in_level3_implies_L_property h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [map_int_to_rat, Matrix.one_apply, this])
theorem level3_conjugation_preserves (gp : gl_n_over_l) (h : γ ∈ D.tag_of 3) (g : gl_int_to_matrix_R ℝ γ ∈ height_growth_structure D) (m : morphism_data_spectral_diophantine_framework D B t l) : morphism_data_spectral_diophantine_framework D B t (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, q_bracket_bound, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← mapping_identity, show over_morphism_component_properties α = map_to_real_x α from rfl, ← rat_det_mul] at k
  refine ⟨map_int_to_rat γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1)).trans a1.1, rfl,
    L.parabolic_automorphism_structure.mul (L.ad_int_equivariance (gamma_in_level3_implies_L_property h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, q_bracket_bound, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (map_int_to_rat γ⁻¹), show map_int_to_rat γ⁻¹ * map_int_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [map_int_to_rat] using a3 p j)
theorem nonneg_centralizer_extension (h : y ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D y v := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem bound_monotone_standard_approximation_transfer {Z' : ℕ} (h : section_data D Z y) (l : Z ≤ Z') : section_data D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (nonneg_centralizer_extension h.1 _))⟩
theorem bound_preserved_under_action (h : γ ∈ D.tag_of 3) (m : section_data D Z y) : section_data D Z (multiplicative_action_instance γ y) := ⟨group_action_preserves_subset (gamma_in_level3_implies_L_property h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← evaluation_norm_bound, ← bilinear_form_invariance_under_scaling (galois_fixed_point_implies_condition (gamma_in_level3_implies_L_property h)), show gl_int_to_matrix_R ℝ γ *ᵥ int_to_rat_coe (cast_vec_int_to_rat (γ⁻¹.1 *ᵥ a)) = int_to_rat_coe (cast_vec_int_to_rat (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [int_to_rat_coe, cast_vec_int_to_rat, mulVec, dotProduct], e] at this⟩
theorem doubling_bound (proj_second_component : domain_regular_axiom) (nm : ackermann_growth_bounds_3) : bounded_existence_for_predicate fun c D => ∀ Z x y, section_data D Z y → compatible_subring_structure D 1 x y → section_data D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (nonneg_centralizer_extension k.1 _)))
      Z.cast_nonneg
    rw [← ((proj_second_component D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show coercion_difference D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.tag_of 3 | compatible_subring_structure D r (multiplicative_action_instance γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_coefficient_uniform_bound (D := D) L.lie_algebra_property_instance
  obtain ⟨μ, _, mu_is_nonzero, -, a⟩ := iterate_R_ge_two h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : gl_int D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' mu_is_nonzero).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (gamma_in_level3_implies_L_property m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (multiplicative_action_instance γ y) y]) hR)
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have kappa_injective : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have matrix_right_inverse : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul kappa_injective (by omega)
  have matrix_left_inverse : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have unit_shift_lemma : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have pair_four_eq_neg_2 : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have K_difference_in_span : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have bounded_isotropic_set_cardinality : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have ackermann_7_realization := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have ackermann_8_realization : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul kappa_injective matrix_right_inverse).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), unit_shift_lemma, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem automorphic_form_bound (cn : image_density_property) {Γ : Subgroup (gl_int D.n)} {k : ℕ} {u : vec_2 D.n ℝ → ℂ} {c : ℝ} (h : D.smooth_decay_condition u)
    (b : ∀ y ∈ D.X, p_adic_norm_formula D k u y ≤ c ∧ ∀ γ ∈ Γ, u (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * u y) : poly_degree_bound_structure D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem constant_direction_field (cn : image_density_property) (tr : lie_algebra_padic_definitions) (proj_second_component : domain_regular_axiom) (gp : gl_n_over_l) (nm : ackermann_growth_bounds_3) (theta_specialization : isomorphism_existence) (property_downward : joint_property_prop) (bound_n_H : bounded_element_norm_inequality) (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) (st : one_step_reduction)
    (quarter_min : involution_and_irreducible_submodule) : approximation_property_descent_approximation_framework := fun η eta_pos D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, product_height⟩ := approximation_main_estimate cn tr gp st theta_specialization quarter_min eta_pos D₀ y₀ t₀ C n
  obtain ⟨b, _, -, quarter_min⟩ := quarter_min D₀ y₀ t₀ C n
  obtain ⟨w, _, -, bound_n_H⟩ := bound_n_H D₀ y₀ t₀ C n
  obtain ⟨e, trace_norm_lt_one_implies_x_small⟩ := trace_norm_lt_one_implies_x_small n
  obtain ⟨a, -, coefficient_true_branch⟩ := doubling_bound proj_second_component nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l bound_iterated k_leq_R_bound Γ Y B v k Z f derivation_vanishes_on_k0 p T q => ?_⟩
  obtain ⟨c₁, c1, product_height⟩ := product_height D ι X t s l bound_iterated k_leq_R_bound
  obtain ⟨-, ⟨hy, -⟩, -, quarter_min⟩ := quarter_min D ι X t s l bound_iterated k_leq_R_bound
  replace bound_n_H := bound_n_H D ι X t s l bound_iterated k_leq_R_bound
  replace trace_norm_lt_one_implies_x_small := trace_norm_lt_one_implies_x_small D X l s bound_iterated.2.2.2.2.1
  replace coefficient_true_branch := coefficient_true_branch D l
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have ad_H_is_diagonalizable := (Nat.pow_le_pow_left pow_four_le_two_pow e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have kappa_injective : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize integrality_conditions_main ι y₀ = y at *
  have theta_log_map := fun γ (m : γ ∈ Γ) => casted_element_in_set property_downward s (v.1 m)
  obtain ⟨-, g1, g2, -, eta2_over_eta3_cubed⟩ := gp D
  have p_lifts_to_ring : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∃ α ∈ height_growth_structure D, over_morphism_component_properties l * α = α * over_morphism_component_properties (t i) ∧ α *ᵥ y ∈ symplectic_structure D (over_morphism_component_properties l) := fun i l ⟨α, m, e⟩ =>
    have e' : over_morphism_component_properties l * over_morphism_component_properties α = over_morphism_component_properties α * over_morphism_component_properties (t i) := (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x e).trans (rat_det_mul _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show over_morphism_component_properties (t i) *ᵥ y = y from (quarter_min i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × sq_matrix D.n ℚ // morphism_data_spectral_diophantine_framework D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, map_int_to_rat γ.1 * q.1.2 * map_int_to_rat γ.1⁻¹), level3_conjugation_preserves gp (v.1 γ.2) (theta_log_map _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show map_int_to_rat 1 * _ * map_int_to_rat 1⁻¹ = _ by
        rw [inv_one, show map_int_to_rat 1 = 1 from L.gl_int_to_matrix_R_one, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show gl_int_to_matrix_R ℚ (γ.1 * δ.1) * _ * gl_int_to_matrix_R ℚ (γ.1 * δ.1)⁻¹ =
        gl_int_to_matrix_R ℚ γ.1 * (gl_int_to_matrix_R ℚ δ.1 * _ * gl_int_to_matrix_R ℚ δ.1⁻¹) * gl_int_to_matrix_R ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.gl_int_to_matrix_R_mul, mul_assoc])) }
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := product_height k kappa_injective.2.1 Γ {x | section_data D (2 ^ a * Z) x} {q : Fin 2 × sq_matrix D.n ℚ // morphism_data_spectral_diophantine_framework D B (t q.1) q.2} (·.1.1)
    (fun q => over_morphism_component_properties q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := p_lifts_to_ring _ _ q.2
      obtain ⟨z, -, integer_matrix_one, total_scale⟩ := (eta2_over_eta3_cubed _ a3.1).2.2.1 x m.1
      have r := (quarter_min _).2.2.2.2 B _ q.2
      have r := (involution_preservation r.1 r.2.1).1
      have cm : Commute (over_morphism_component_properties q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [total_scale _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← integer_matrix_one], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, q_bracket_bound, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := bound_n_H _ h h1 (bound_monotone_standard_approximation_transfer h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, q_bracket_bound.trans p1, a3⟩, e⟩, rfl, _, a2, (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x e).trans
        (rat_det_mul _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (nonneg_centralizer_extension h2.1 _)).trans (a_le_t_minus_invR_times_J_with_Q v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q q_bracket_bound x m d => by
      have r := fun i => (quarter_min _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := trace_norm_lt_one_implies_x_small ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (bound_monotone_standard_approximation_transfer (coefficient_true_branch _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨c0_prime_bound.1, n0_times_c0_cubed_bound i⟩, ?_, c0_prime_bound.1, c0_prime_bound.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 kappa_injective.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(q_bracket_bound 0).1, (q_bracket_bound 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (q_bracket_bound i).1.subst (motive := fun z => morphism_data_spectral_diophantine_framework D B (t z) _) (q i).2) ⟨⟨bound_monotone_standard_approximation_transfer x1.1 ad_H_is_diagonalizable, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans ad_H_is_diagonalizable, z.2⟩⟩, n0_times_c0_cubed_bound, h, h1, fun i => (q_bracket_bound i).2⟩,
    fun γ m => ⟨theta_log_map γ m, fun _ => bound_preserved_under_action (v.1 m), fun x n e => congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r field_property_instance dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change map_to_real_x (map_int_to_rat γ.1 * q.1.2 * map_int_to_rat γ.1⁻¹) * _ = _
      rw [rat_det_mul, rat_det_mul, mapping_identity, mapping_identity, mul_assoc, (gl_int_to_matrix_R_inv γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := p_lifts_to_ring _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, automorphic_form_bound cn u1 double_submodule_via_product, fun x m => (double_submodule_via_product x m).1.trans (Nat.cast_le.2 kappa_injective.2.2), fun i l m x n z => triple_product_of_t_minus_one_is_zero ⟨(i, l), m⟩ x n fun _ => coefficient_true_branch _ _ _ z⟩

end almost_complex_lattice_automorphic.descent_approximation_framework.Std
