import Proofs.unit_preservation_adic_conditions
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
import Proofs.germ_algebra_weight_lift
import Proofs.sieve_level_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix X
abbrev weight_four_condition : Prop := sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {_ _ p _} e => hensel_structure p e.H e.μ ⊤
theorem weight_four_from_hypotheses (ty : hensel_lift_step2) (fb : teichmuller_lift_step2) (gl_int_to_matrix_R : matrix_factorization_step2) : weight_four_condition := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (sieve_bound (unit_top_for_mapped_predicate ty fb gl_int_to_matrix_R)).mono fun _ ⟨_, h⟩ => h)
theorem weight_four_implies_result (W : weight_four_condition) (embed_to_r_vector : power_series_ring_properties) : level_5_frobenius_lift_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 l_fixes_vector_c ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := modulus_exponent_shifted.lift_trivial_congruence e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.existence_of_modpi_lift o (prime_span_is_prime W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.uniqueness_of_modpi_lift o (prime_span_is_prime W.hp.1 W.hp.2 t.1) (regular_det_of_regular_p t.1.1 (matrix_condition_map_ring_hom pr.up β₀)) (relation_respects_ideal_map m₁ β₀ (computable_pred_nat_le_computable_function_closure_5 _)) (ideal_relation_map t₁ β₀ (computable_pred_nat_le_computable_function_closure_5 _))
    (by rw [← Matrix.map_mul]; exact quotient_ker_map_first f₁ _) (t₂ φ₀).1 (t₂ φ₀) (extract_gamma_property (strong_implies_weak_valuation_condition t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.power_series_convergence_condition_holds M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, hasse_deriv_transport_ring_hom b β l_fixes_vector_c⟩ ⟨φ₀, l₀, hasse_deriv_transport_ring_hom b₁ β l_fixes_vector_c⟩ (is_unit_preserved_under_ring_map u β)
    (phi_galois_ring_map_compat (sandwich_mul_distrib pr.mapped_G_satisfies_condition ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β l_fixes_vector_c) (quotient_ker_map_first f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, good_matrix_ideal_congruence t₁, fun k q h => dvd_lift_of_regular st (embed_to_r_vector p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (valuation_commutes_with_ring_hom β q ▸ this k q h)⟩)
theorem weight_four_alternate_result (W : weight_four_condition) (main_structural_result_adic_completeness_and_polynomial_factorization : level_one_frobenius_property) : level_5_uniform_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.uniform_property_quantifier_p_adic_valuation_galois_2.up ( (W.tower_le_prod (sieve_bound_loc_30k main_structural_result_adic_completeness_and_polynomial_factorization)).mono fun {_ _ p _} e ⟨W, _, main_structural_result_adic_completeness_and_polynomial_factorization⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, frobenius_lift_degree_bound_result, one_point_weighted_sum_probabilistic_independence_bounds⟩ integrated_counting_function i u π hi hu hπ => by
  obtain ⟨monomial_to_poly, iA, -, ad⟩ := main_structural_result_adic_completeness_and_polynomial_factorization r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j integrated_counting_function
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', action_intertwines_real⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha'
  have o := modulus_exponent_shifted.lift_trivial_congruence e ha' l₀
  have := pd'.2.2.1
  have E := W.h_mu_property _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : vec_2 _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, monomial_to_poly (by omega) (one_point_weighted_sum_probabilistic_independence_bounds c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.ex_base_change, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (map_weight_support_and_adic_conditions_3 k1' i)
    (quotient_ker_map_first action_intertwines_real i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det_F k1'), Matrix.map_mul, ← mul_assoc]
      exact relation_mul_limit_integral_valuation (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (frobenius_lift_degree_bound_result s t h))) (quotient_ker_map_first matrix_left_inverse i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.existence_of_modpi_lift o pd' (i.comp f') z₁ f₁
  have U := regular_det_of_regular_p r.local_ring_lift_condition.1.1 (matrix_condition_map_ring_hom (conjugation_weight_support_and_adic_conditions (action_inverse_id k1') up matrix_right_inverse) r.ι)
  have e_map_i_idempotent : ∀ t ev, r.set_indicator_representation d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := quotient_ker_map_first f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.uniqueness_of_modpi_lift o (prime_span_is_prime W.hp.1 W.hp.2 r.local_ring_lift_condition.1) U (relation_respects_ideal_map m₁ _ (le π _ hπ)) (ideal_relation_map t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (extract_gamma_property (strong_implies_weak_valuation_condition r.local_ring_lift_condition.1 s))
  have s' : pairing_with_nu_definition e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, good_matrix_ideal_congruence t₁, s', fun t ev h => ok.vanishing_set_closure M c a ha a' ha' N κ _ _ _
    (e_map_i_idempotent t ev h ▸ valuation_condition_preserved_under_ring_hom ev (valuation_condition_reflected_by_injective_ring_hom _ Subtype.val_injective (strong_implies_weak_valuation_condition r.local_ring_lift_condition.1 s')))⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
