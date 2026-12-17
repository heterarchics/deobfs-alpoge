import Proofs.adic_embedding_diagonalization
import Proofs.bounded_field_degree_2
import Proofs.free_lattice_card_bounds
import Proofs.unit_product_valuation
import Proofs.bounded_denominator_approx
import Proofs.bounded_power_coset_transfer
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K Polynomial IsLocalRing
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open frobenius_lift_framework (map_int_to_rat graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open E (theta_linear_map)
variable {p n l : ℕ} [Fact p.Prime]
theorem algebraic_number_p_adic_approximation {a : ℂ} (h : IsAlgebraic ℚ a) : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds a) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 9 (algebraic_number_in_image_for_large_p h) fun R => fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2.opaque_main_result R a
variable {H : graded_structure n l}
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem composite_main_property_level_2 (rel : algebraic_group_decomposition.graded_ring_structured_existence) (aut : algebraic_group_decomposition.integral_lattice_basis_property) (Iwasawa_decomposition : algebraic_group_decomposition.group_decomposition_property_algebraic_group_decomposition) (map_preserves_matrix : E.nilpotent_exp_approximation) (approximation_main_estimate : auxiliary_field_reduction) : main_property_at_level_2_with_tower_condition := fun D C g s => by
  have implies_E := (approximation_main_estimate D _ s g.tower_one_lower_bound).1
  obtain ⟨σ, u₀, al, e₀, action_preserves_C⟩ := g.approximation_main_estimate
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, Iwasawa_decomposition⟩ := Iwasawa_decomposition _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_is_algebraic_6⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : sq_matrix D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := fast_growing_bounds_algebraic.bounded_field_degree_framework.unit_product_implies_val_condition i₀
  choose c h_eq_10 hc using fun x : Fin D.n × Fin D.n => (algebraic_number_p_adic_approximation (al x.1 x.2)).ex
  choose c' h_eq_10 hc' using fun x : Fin D.n × Fin D.n => (algebraic_number_p_adic_approximation (h_is_algebraic_6 x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := exists_isometry_embedding_qbar_to_C e.toLoc
  have scale_integer_matrix : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.tolocal_data_structure_weight_decomposition_proximity.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P poly_q lie_adjoint_and_bilinear_forms using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q bad_prime_condition matrix_auxiliary_linear_relation_existence using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ scale_integer_matrix i j)
  obtain ⟨P, poly_q⟩ : ∃ P, ι.mapMatrix P = e.tolocal_data_structure_weight_decomposition_proximity.P₀ := ⟨P, Matrix.ext poly_q⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext bad_prime_condition⟩
  rw [← poly_q] at e₀ action_preserves_C i₀ lie_adjoint_and_bilinear_forms
  have nat_log_eval : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := nat_log_eval (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.tolocal_data_structure_weight_decomposition_proximity.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => nat_log_eval (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), map_ad_map, map_ad_map, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have real_to_complex_matrix_algebra_map_integer_matrix_properties : ∀ β, ι.mapMatrix (φ β) = le_pow_base_bound β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → algebraic_group_decomposition.base_change_data c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.valuation_power_set_bound _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (hasDerivAt_product_scaled.coprime_iff_not_dvd.2 (mt hasDerivAt_product_scaled.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_out_component : ∀ c, c < p → algebraic_group_decomposition.base_change_data c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_out_component c₁ (by omega))
  obtain ⟨-, minimum_exponential_sum_implies_zero_derivative, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, matrix_right_inverse, matrix_left_inverse⟩ := ((aut _ (h_out_component c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (right_inv_2 h)).map φ)).mul (.of_mul_eq_one _ i₁), conjugate_adjoint_locus_transfer i₁ e₁ (ad_intertwining_map _ h.2.1.1)⟩).exists
  obtain ⟨k', unit_shift_lemma, pair_four_eq_neg_2⟩ := (r2 k (r1 ▸ matrix_right_inverse)).2.2
  obtain ⟨u, u1, t, t1, k₀, K_difference_in_span, rfl⟩ := (Iwasawa_decomposition ⊤ _ _ (ok c₃ (by omega)) k' unit_shift_lemma).2
  obtain ⟨k₁, bounded_isotropic_set_cardinality, ackermann_7_realization⟩ := (minimum_exponential_sum_implies_zero_derivative k₀ K_difference_in_span).2.2
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← k_leq_R_bound, mul_smul, matrix_left_inverse, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← ackermann_7_realization, ← mul_assoc (u * t),
      ← mul_assoc k, pair_four_eq_neg_2, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem bound_iterated (intCast_mem _ _)) (minimum_exponential_sum_implies_zero_derivative k₁ bounded_isotropic_set_cardinality).2.1
  obtain ⟨v, v1, v2⟩ := intertwining_unipotent_via_split_surjection i₁ e₁ (std_unit_group_bound σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := torsion_element_is_diagonal t1
  obtain ⟨β, h_beta_le_iterate, w, dg, beta_plus_one_le_iter⟩ := weight_diagonalization_existence e σ i₀ e₀ action_preserves_C ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero
  have h_intro_56 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonal_in_valuation_subring fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.tolocal_data_structure_weight_decomposition_proximity.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (beta_plus_one_le_iter i) ((e.valuation_power_set_bound _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have gaussian_sum_period_domain : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := lie_adjoint_and_bilinear_forms
  have bounded_rational_combination : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := matrix_auxiliary_linear_relation_existence
  have m₃ := mul_mem (mul_mem (mul_mem gaussian_sum_period_domain m₁) m₂) bounded_rational_combination
  rw [map_mul, map_mul, map_mul, map_mul, integrality_transfer_through_injective_map (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [real_to_complex_matrix_algebra_map_integer_matrix_properties, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_intro_56 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, c0_prime_bound, x1⟩ := norm_one_approximation map_preserves_matrix implies_E h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.valuation_power_set_bound _).1 (m₃ i j))
  obtain ⟨⟨j, one_le_y_x⟩, y2⟩ := mul_mem c0_prime_bound h_beta_le_iterate
  obtain ⟨d', integer_matrix_one, total_scale⟩ := coprime_denominator_reduction (p := p) (mul_integral_extension_automorphism_3 h one_le_y_x) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, integer_matrix_one, total_scale, inv_integral_extension_automorphism one_le_y_x, equiv_from_data three_pos (by rw [← det_inv_eq_inv_det one_le_y_x, map_preserves_one_p_adic_valuation_galois_2]; exact (inverse_in_level_set h3 y2).2.1),
    by rw [mul_assoc, right_inv_2 one_le_y_x, mul_one]⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
