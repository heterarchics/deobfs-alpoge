import Proofs.fibonacci_growth_bounds
import Proofs.arithmetic_function_properties
import Proofs.factorial_invertibility_bound
import Proofs.automorphic_lift_regularity
import Proofs.congruence_adic_completion
import Proofs.eigenvalue_fixed_weight

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
variable {n l p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : sq_matrix n A} {x y Z Z' : vec_2 n A} {S T U : Set (Fin l → ℤ)}
def _root_.fast_growing_bounds_algebraic.M.def_inductive_property_over_bases {P : ∀ {n l : ℕ}, graded_structure n l → ℕ → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (k : ℕ) (X : Prop) (_ : X = algebraic_group_decomposition.holds_free_lattice_evaluation P) : Prop :=
  ∀ n l (H : graded_structure n l), algebraic_group_decomposition.Std H → ∃ c ≤ k * ((transpose_relation H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem prime_adic_completion_result (s : algebraic_group_decomposition.Std H) : ∃ c ≤ 1 * ((transpose_relation H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A := by
  refine ⟨(transpose_relation H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (transpose_relation H.L A).det = (transpose_relation H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (ring_hom_map_identity_matrix _))).symm
  exact ⟨d A ▸ u _ (fun z => s.transpose_relation (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m m' m'' p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : sq_matrix n A} {u : Fin m → A}
theorem bounded_coefficient_instance_1 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 1 existence_uniqueness_of_solutions rfl := fun _ _ H s => (prime_adic_completion_result s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h product_height => by
  have o := lift_condition_for_members ok
  refine ⟨o.unique_transition_matrix hp h product_height, fun Y t => ?_⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := o.implies_conditions hp h product_height t
  have := h.2.2.1
  exact ⟨bound_iterated, fun i j => Ideal.mem_span_singleton.2 (k_leq_R_bound i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).regular_p_divisibility_factorization h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) bound_iterated (low (e ▸ k_leq_R_bound)), fun _ _ => o.transition_matrix_transitivity hp h product_height t⟩⟩
theorem bounded_coefficient_instance_2 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 1 intertwiner_compatibility rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_out_component fl _ _ _ _ _ _ h product_height t =>
  (lift_condition_for_members ok).transition_matrix_ring_homomorphism_compat hp h product_height t (lift_condition_for_members h_out_component) fl⟩
theorem bounded_coefficient_instance_3 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 1 frobenius_lift_theta_axioms_bundle rfl := fun _ _ H s => (prime_adic_completion_result s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa p_lifts_to_ring => by
  have o := lift_condition_for_members ok
  have h := prime_span_self_condition hp (by have := (g.2 p μ hp l w).1; omega) pa
  have product_height := fun x : R →+* A => lift_ring_homomorphism_compat (x := x) p_lifts_to_ring ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.unique_transition_matrix hp h (product_height x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := o.implies_conditions hp h (product_height x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).regular_p_divisibility_factorization h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) bound_iterated (low k_leq_R_bound)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ok.wn
  refine ⟨⟨_, bounded_mul_F c1 (map_weight_support_and_adic_conditions_3 matrix_right_inverse x), by rw [matrix_left_inverse, Matrix.map_mul, map_weight_support_and_adic_conditions_4, ← mul_assoc, c2, mul_assoc]⟩, fun d => flat_mul_right
    (o.flat_map_eq h.2.2.2.1 (derivative_transition_matrix ok) d) (o.derivation_transition_matrix hp h (product_height x) t (d.map_natCast p) (derivation_preserves_span_powers d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have double_poly_map : cell_lifting_data _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.unique_transition_matrix hp h double_poly_map
  have z' := lift_ideal_map φ (span_t_le_R_one φ) z
  have t₃ := o.transition_matrix_transitivity hp h double_poly_map t₂ (product_height x') t₁
  rw [commutes_with_all_tovs, mul_assoc, ← o.transition_matrix_ring_homomorphism_compat hp h z.1 z o (derivative_transition_matrix ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.unique_transition_matrix hp h t₃.1).unique t₃ (o.transition_matrix_transitivity hp h (product_height x) t z'.1 z')]⟩
theorem bounded_coefficient_instance_4 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 1 parametric_solver_property rfl := fun _ _ H s => (prime_adic_completion_result s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.global_lift_condition.elim fun e he => (lift_condition_for_members ok).action_identity_compat hp h G e he x, fun _ => G.unique_Z_mod_pi_exists h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end almost_complex_lattice_automorphic.weight_decomposition_data
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : sq_matrix n A}
theorem bounded_coefficient_instance_5 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 1 uniqueness_part_inductive_claim rfl := fun _ _ H s => (prime_adic_completion_result s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' property_N proper_subgroup_existence fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (matrix_mv_polynomial_entries H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.ad_antisymmetric_simultaneous_diagonalization_lie _ G.h, G.ad_h_maps_to_mu]; simp [matrix_mv_polynomial_entries, weight_diagonal_matrix, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (matrix_mv_polynomial_entries H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (bounded_det_F property_N), ← mul_assoc k⁻¹ _ k, (action_inverse_id property_N).1.2,
      nonsing_inv_mul_cancel_right _ _ (bounded_det_F property_N), add_mulVec, mulVec_add, G.pred_implies_annihilates_fGh (relation_mul_limit_integral_valuation (product_inverse_in_S proper_subgroup_existence (bounded_det_F property_N)) (condition_preserved_under_map_adic_completion_fundamentals _ proper_subgroup_existence)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : frame_structure_pade_approximation_main p (η ∘ a.t) := o'.etale_and_subring.epsilon_ratio_multiplicative o'.dt J
  obtain ⟨-, _, f, algebraic_extension_formally_etale, amf_construction⟩ := id r
  obtain ⟨-, _, f', ceil_bound, ft'⟩ := id r'
  have := r'.prime_implies_char_p_quotient hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => lift_conjugation_transfer hp r' o.etale_and_subring e', fun V _ _ x x' _ u v =>
    (tale_quotient_properties ceil_bound ft').2.2.1.elim fun _ y => e'.unit_avoidance_subset y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (tale_quotient_properties algebraic_extension_formally_etale amf_construction).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.indep_2 (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩
theorem bounded_coefficient_instance_6 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 1 valuation_agreement_on_range rfl := fun _ _ H s => (prime_adic_completion_result s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := lift_condition_for_members ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ base_case_specialization, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ galois_span fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa p_lifts_to_ring ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := prime_span_self_condition hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.unique_transition_matrix hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := lift_ideal_map x (span_t_le_R_one x) t₀
    rw [commutes_with_all_tovs, (o.unique_transition_matrix hp h t₂.1).unique t₂ (o.transition_matrix_transitivity hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((lift_condition_for_members galois_span).transition_matrix_ring_homomorphism_compat hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa p_lifts_to_ring ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ property_N proper_subgroup_existence cm
    have a' := map_weight_support_and_adic_conditions_3 property_N φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (bounded_det_F a')] using relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first proper_subgroup_existence φ) (bounded_det_F a')) (relation_mul_limit_integral_valuation z proper_subgroup_existence),
      fun z => cancel_2 proper_subgroup_existence (bounded_det_F property_N).isRegular (cm.symm ▸ relation_mul_limit_integral_valuation (quotient_ker_map_first proper_subgroup_existence φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := specialization_is_unit w a' (quotient_ker_map_first proper_subgroup_existence φ)
    obtain ⟨v, boolean_component_weight⟩ := specialization_is_unit w property_N proper_subgroup_existence
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ M)) cm
    beta_reduce at this
    rw [specialization_multiplicative_weight_bound w proper_subgroup_existence, map_mul, specialization_commutes_with_map_adic_completion_fundamentals, specialization_commutes_with_map_adic_completion_fundamentals (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : sq_matrix _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.implies_conditions hp (prime_span_self_condition hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, has_sum_mul_pair (N := (weight_condition_commute_frobenius p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [weight_condition_commute_frobenius, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← specialization_commutes_with_map_adic_completion_fundamentals] at this hu
    rw [← hu, ← boolean_component_weight] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [matrix_left_inverse, show filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ (weight_condition_commute_frobenius p H μ R * k) = filtration_structure_module_map_teichmuller_2.restricted_submatrix_determinant H μ k from congrArg det (Matrix.ext fun i j => by simp [weight_condition_commute_frobenius, i.2])]
    exact specialization_is_unit w matrix_right_inverse fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ matrix_left_inverse i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨integer_matrix_one, total_scale⟩, -⟩ := G.tower_one_lower_bound (action_inverse_id matrix_right_inverse) (G.unit_det_neg_mu_implies_unit_inverse matrix_right_inverse (by rwa [matrix_left_inverse, det_product_identity_weight_support_and_adic_conditions] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * weight_condition_commute_frobenius p H μ R := by
    rw [matrix_left_inverse, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F matrix_right_inverse), G.mul_ex_right integer_matrix_one]
  have d : strict_weight_vanishing H μ (weight_condition_commute_frobenius p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, strict_weight_vanishing H μ (Y * ex H ((p : R) • Z)) ↔ strict_weight_vanishing H μ (Y * a.G) := fun Y =>
    ⟨fun z => cancel_2 total_scale (bounded_det_F (bounded_mul_F (action_inverse_id matrix_right_inverse) (G.ex_mul_vec_eq_id integer_matrix_one))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact relation_mul_limit_integral_valuation z d),
      fun z => cancel_2 d (by rw [weight_condition_commute_frobenius, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact relation_mul_limit_integral_valuation z total_scale)⟩
  obtain ⟨e, he⟩ := ok.global_lift_condition
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.action_identity_compat hp (prime_span_self_condition hp p2 o.pad) G e he a.φ Z integer_matrix_one)⟩
end almost_complex_lattice_automorphic.weight_decomposition_data
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem bounded_coefficient_instance_k2 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 2 algebra_extension_step rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := prime_adic_completion_result s
  obtain ⟨c', _, -, g'⟩ := bounded_coefficient_instance_3 _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o global_lift_condition r h galois_span lc e => ?_⟩
  have o' := lift_condition_for_members galois_span
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨two_pow_le_ack_three, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := regular_implies_property_adic_completion_fundamentals hp p2 o.pad.1
  have T' := regular_implies_property_adic_completion_fundamentals hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, fiber_norm_scaling⟩ := main_result_inductive_hypothesis p m R a.t hp r
  obtain ⟨r', inj, -⟩ := fiber_norm_scaling S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.error_bound_for_injective_evaluation pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (map_ad_map η _)
  have hj : ∀ u, o'.small_nats_distinct_mod_p_private.cons_vector u = (o.small_nats_distinct_mod_p_private.cons_vector u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [differential_matrix_data.cons_vector, differential_matrix_data.cons_vector, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := galois_span.wn
  have gamma_existence_2 : ∀ E, 0 < E → ∀ j, o.small_nats_distinct_mod_p_private.abs_val_le_pow p j (8 * E + j / E) := fun E mu_prime_at_base j I y u v =>
    (max_distance T' o'.small_nats_distinct_mod_p_private o'.etale_and_subring o'.dt (fun f => Ideal.mem_span_singleton.1 (galois_span.pad.2 f)) (fun i => o'.error_bound_for_injective_evaluation pS (b.d i))
      (fun i => (galois_span.flat i).trans (congrArg (· * b.G) (ad_sum_linearity _))) (G' := k⁻¹ * weight_condition_commute_frobenius p H (-μ) S) (by
        have := G.neg_2.product_mu_neg_mu (p := p)
        rw [neg_neg] at this
        rw [matrix_left_inverse, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (bounded_det_F matrix_right_inverse),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E mu_prime_at_base j I y u v).elim fun Q q => hensel_lemma_style hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E mu_prime_at_base => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ p_lifts_to_ring => ?_⟩
  · choose Q q using gamma_existence_2 E mu_prime_at_base _ I rfl
    exact ⟨of Q, o.coincidence _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_conj_witness_2, cm⟩ := lift_conjugation_transfer hp r' o.etale_and_subring r'.etale_and_subring p_lifts_to_ring
  have bounded_index_implies_property : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_eq_8, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b galois_span S φ' (.id S) o'.pad h_conj_witness_2
  obtain ⟨wn, fl, -⟩ := f2 G' h_eq_8
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [derivation_compatibility_condition_p_adic_valuation_galois_2, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← bounded_index_implies_property, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.list_to_fin_function k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have gamma_bound_to_self_bound : ∀ y, polynomial_data_structure η y → is_O_at_point p η y := fun y ⟨_, q0, q⟩ =>
    root_implies_p_approximable P o'.pad.1 lc.2.2.1 inj discrete_valuation_ring_factorization.1 (lc.spectrum_ncard P) lc.2.1 lc.2.2.2 q0 q
  have pd := prime_span_self_condition hp p2 o'.pad
  obtain ⟨-, _, f, algebraic_extension_formally_etale, amf_construction⟩ := id r
  obtain ⟨_, _, -, al⟩ := tale_quotient_properties algebraic_extension_formally_etale amf_construction
  have tau_f_in_valuation_ring : ∀ i j, is_O_at_point p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_eq_8
    obtain ⟨v, bound_iterated, k_leq_R_bound, -⟩ := o.strict_fderiv_matrix_exp hp pd (x := η.comp φ) (x' := b.φ.comp η) (lift_ring_homomorphism_compat galois_span.pad.2 p_lifts_to_ring)
    simp only [RingHom.comp_apply, (e _).1] at bound_iterated
    rw [((o'.mem_open_map_mul hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [bound_iterated, ← (e i).1, bounded_index_implies_property]; ring).2 _).1 y, ← (lift_zmod_equidistribution_approximation o.small_nats_distinct_mod_p_private o'.small_nats_distinct_mod_p_private o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from k_leq_R_bound.symm]
    exact matrix_entry_congruence hp p2 P (lie_ideal_is_full hp pd) rfl (fun _ _ => pp_characterization.1) o.small_nats_distinct_mod_p_private φ (fun i => is_O_at_point.bounded_div_instance P o'.pad.1 lc.2.2.1 (bound_iterated i ▸ gamma_bound_to_self_bound _ (a1 i)))
      fun i j => gamma_bound_to_self_bound _ (a2 i j)
  choose G₀ hG using pad_index_with_zeros hp o'.pad.1 lc.2.2.1 P cell_lifting_data.T.main_hypothesis_bundle_instance al (lc.spectrum_ncard P) lc.2.1 lc.2.2.2 tau_f_in_valuation_ring (restricted_submatrix_determinant T T' o.small_nats_distinct_mod_p_private o'.small_nats_distinct_mod_p_private o.etale_and_subring r'.etale_and_subring o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (p_lifts_to_ring f)) (fun i => o.error_bound_for_injective_evaluation (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ad_sum_linearity _))) gamma_existence_2)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, p_lifts_to_ring⟩, o.etale_and_subring, o.dt, o.sub, o.valuation_implies, global_lift_condition, fun i => Matrix.map_injective inj ?_,
    regularity_lift G o'.pad.1 lc.2.2.1 inj wn⟩, h_conj_witness_2, cm, h_eq_8⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← map_ad_map]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]
end almost_complex_lattice_automorphic.weight_decomposition_data
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition Filter
open frobenius_lift_framework (graded_structure)
variable {n l m m' p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : matrix_inverse_data n m R} {a' : matrix_inverse_data n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : sq_matrix n A} {π : A}
theorem bounded_coefficient_instance_k4 : fast_growing_bounds_algebraic.M.def_inductive_property_over_bases 4 (uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => hensel_lift_structure p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := prime_adic_completion_result s
  obtain ⟨c1, _, -, h1⟩ := weight_decomposition_data.bounded_coefficient_instance_1 n l H s
  obtain ⟨c2, _, -, h2⟩ := weight_decomposition_data.bounded_coefficient_instance_2 n l H s
  obtain ⟨abs_le_one_cases, _, -, h3⟩ := weight_decomposition_data.bounded_coefficient_instance_4 n l H s
  exact ⟨c0 + c1 + c2 + abs_le_one_cases, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition IsLocalRing
open frobenius_lift_framework (graded_structure)
theorem bounded_coefficient_via_function {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) {n l R₀ : ℕ} {H : graded_structure n l} (σ : algebraic_group_decomposition.Std H) (B : fast_growing_bounds_algebraic.growth_param_conditions R₀) (s₀ : fast_growing_bounds_algebraic.algebraic_group_decomposition.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, bounded_chart_structure H c := by
  obtain ⟨c, _, -, h⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.exists_bound_for_two_properties (σ := σ) (s := s₀) (h := fast_growing_bounds_algebraic.algebraic_group_decomposition.R_at_least_99 B)
  have := fast_growing_bounds_algebraic.algebraic_group_decomposition.spectrum_integer_gap_bound (k := 3) isomorphism_property_F B
  obtain ⟨c', _, -, h'⟩ := (fast_growing_bounds_algebraic.algebraic_group_decomposition.multilinear_component_sum isomorphism_property_F).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have triple_y_one_one_y_inv : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → algebraic_group_decomposition.base_change_data c' (⊤ : Subring R) := fun u =>
    (triple_y_one_one_y_inv u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : sq_matrix n R}, IsUnit ((c + c').factorial : R) → g ∈ algebraic_group_decomposition.G H Λ ⊤ →
      weight_condition_and_lattice_diff H Λ g ∧ g⁻¹ ∈ algebraic_group_decomposition.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.G_is_in_domain m, fun i j z => by_contra fun k => z (algebraic_group_decomposition.differential_order.G_subset m i j k)⟩,
    ((h _ u).1.G_has_inverses m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (bounded_det_F a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((action_inverse_id a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_weight_support_and_adic_conditions_3 a τ).1
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit (h _ u').1.two] at q'
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit t] at q
  obtain ⟨δ, ⟨d1, k, matrix_right_inverse, matrix_left_inverse⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', unit_shift_lemma, pair_four_eq_neg_2⟩, -⟩ := (q 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  have mp : ∀ {δ : sq_matrix n ℤ} {g k : sq_matrix n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, algebraic_group_decomposition.map_matrix_preserves_group τ t matrix_right_inverse, mp matrix_left_inverse⟩ ⟨d2, _, mul_mem (algebraic_group_decomposition.map_matrix_preserves_group τ t unit_shift_lemma) m, by
    rw [← mul_assoc, ← mp pair_four_eq_neg_2, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from regular_scalar_cancellation (triple_y_one_one_y_inv u).isRegular (by
    rw [matrix_left_inverse, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, pair_four_eq_neg_2, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (a1 u unit_shift_lemma).1)])]
  exact mul_mem (a1 u unit_shift_lemma).2 matrix_right_inverse
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open frobenius_lift_framework (map_int_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d : ℕ} {α β : sq_matrix D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : vec_2 D.n ℝ} {u : ℕ → sq_matrix D.n ℤ}
theorem growth_function_bound_property {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) : fast_growing_bounds_algebraic.algebraic_group_decomposition.state_type_bounded_approximation_arrays (fun R => 2 * ℱ R + 1) jacobson_radical_condition rfl := fun _ _ H s R₀ B s₀ =>
  (bounded_coefficient_via_function isomorphism_property_F s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ algebraic_group_decomposition.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ algebraic_group_decomposition.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (map_weight_support_and_adic_conditions_3 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          algebraic_group_decomposition.map_matrix_preserves_group (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
