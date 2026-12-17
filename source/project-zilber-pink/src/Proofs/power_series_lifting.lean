import Proofs.frobenius_lift_transfer
import Proofs.pair_triple_doubling

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
section
variable {n l p : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : sq_matrix n A}
theorem x_divides_polynomial_minus_constant_term (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem constant_coeff_comp_commute {φ₀ : A →+* A} {φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A} (p0 : p ≠ 0) (h : frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := x_divides_polynomial_minus_constant_term f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem evaluation_mul_under_vanishing (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : restricted_submatrix_determinant H μ (X' * Y) = restricted_submatrix_determinant H μ X' * restricted_submatrix_determinant H μ Y := by
  rw [restricted_submatrix_determinant, restricted_submatrix_determinant, restricted_submatrix_determinant, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem evaluation_commutes_with_map_sieve_and_relation_foundation (τ : A →+* B) : restricted_submatrix_determinant H μ (G.map τ) = τ (restricted_submatrix_determinant H μ G) := (τ.map_det _).symm
theorem is_unit_transfer_under_evaluation {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : p_adic_complete_regular p A) (c : commutes_with_all_tovs φ G₁ G k) (u : index_type_third_coproduct p H μ Λ G₁) (a : IsUnit k.det)
    (f : strict_weight_vanishing H μ k) (h : IsUnit (restricted_submatrix_determinant H μ G)) : IsUnit (restricted_submatrix_determinant H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (restricted_submatrix_determinant H μ k) := .of_mul_eq_one_right (restricted_submatrix_determinant H μ k⁻¹) (by
    rw [← evaluation_mul_under_vanishing z, nonsing_inv_mul _ a, restricted_submatrix_determinant, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← evaluation_mul_under_vanishing z, c, ← evaluation_commutes_with_map_sieve_and_relation_foundation, Matrix.map_mul, evaluation_mul_under_vanishing, evaluation_commutes_with_map_sieve_and_relation_foundation (G := G₁)] at this
  · exact is_unit_mod_p_adic ((Ideal.span_singleton_le_iff_mem _).2 (filtration_structure_filtration_weight_decomposition.twisted_discriminant P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, weight_condition_commute_frobenius, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
variable (e) in
structure extended_solution_structure : Prop extends hensel_lift_structure e where
  power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations : power_series_ring_properties
  combined_p_adic_implicit_function_existence : ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data _ m R), a.base_change_data p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → is_eisenstein_conjugate p e.H a φ₀ x₀ G₀ →
    index_type_third_coproduct p e.H e.μ ⊤ G → weight_condition_and_lattice_diff e.H ⊤ k₀ → commutes_with_all_tovs φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × sq_matrix _ _,
    weight_condition_and_lattice_diff e.H ⊤ z.2 ∧ strict_weight_vanishing e.H e.μ z.2 ∧ (∃ G₁, is_eisenstein_conjugate p e.H a φ z.1 G₁ ∧ commutes_with_all_tovs φ G₁ G z.2) ∧
    ∃ Y, weight_decomposition_data e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  trivial_implication_to : ∀ (r : PerfectoidData e.toLoc) N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.unit_congruence_pair ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.unit_congruence_pair ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem construct_extended_solution (k : set_indicator_representation hensel_lift_structure) (power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations : power_series_ring_properties) (combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence) : set_indicator_representation extended_solution_structure := (k.tower_le_prod ((ev_as_linear_map combined_p_adic_implicit_function_existence).tower_le_prod (ev_as_linear_map (trivial_implication_to power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.w_is s).2.2 1 _ _ _ _ r.nat_poly_bound_growth_bound_predicates.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : PerfectoidData e.toLoc} {𝔞 : local_data_structure_p_adic_valuation_galois_2 r N} {P P' Q Q' : triplet_structure e}
theorem local_ring_hom_commutes_with_constant_coeff (r : PerfectoidData e.toLoc) : e.sigma_on_W.comp constantCoeff = constantCoeff.comp r.φ₁ := constant_coeff_comp_commute hasDerivAt_product_scaled.ne_zero r.nat_poly_bound_growth_bound_predicates.1
theorem local_ring_lift_condition (r : PerfectoidData e.toLoc) : maximal_ideal_lift_condition e (r.ι.comp C) r.φ := ⟨r.local_ring_lift_condition.1, r.local_ring_lift_condition.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.nat_poly_bound_growth_bound_predicates.2.1 (C c)).trans (congrArg r.ι (r.nat_poly_bound_growth_bound_predicates.1.2.2.2 c)), r.local_ring_lift_condition.2.2.1⟩
theorem unit_of_not_dvd_O {f} (h : ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.local_ring_lift_condition.2.2.1.exists_inv fun z => h (r.local_ring_lift_condition.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (modulus_exponent_shifted.unit_of_one_minus_in_ideal (z := y * r.ι f) r.local_ring_lift_condition.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem solution_pair_exists {a a' : refined_local_solution_data e.w 𝒞 e.s L} {x x'} (s : 𝔞.matrix_reduction_relation a a' x x' P Q) :
    (∃ E, a.is_pull_family (e.ι.comp x) P.y E) ∧ ∃ E, a'.is_pull_family (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace extended_solution_structure
variable (κ : extended_solution_structure e)
include κ
theorem pS : p_adic_complete_regular p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) := (κ.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p 1 _ _ hasDerivAt_product_scaled κ.w_is κ.lift_p_exists).2.2.1
theorem phi_one_is_lift (r : PerfectoidData e.toLoc) : Lift p r.φ₁ := (κ.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p 1 _ _ hasDerivAt_product_scaled κ.w_is κ.lift_p_exists).2.1 _ r.nat_poly_bound_growth_bound_predicates.1
theorem local_inclusion_injective (r : PerfectoidData e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  infinite_divisibility_implies_zero κ.pS fun i => dvd_lift_of_regular r.local_ring_lift_condition.2.2.2 r.local_ring_lift_condition.1.1 i f (h ▸ dvd_zero _)
section
variable {a : refined_local_solution_data e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} {f : a.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W}
include ha
theorem bounded_iff_threshold {x k₀} (w : index_type_third_coproduct p e.H e.μ ⊤ G) (h : lift_approximation_property a e.sigma_on_W (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) × sq_matrix _ _,
    lift_approximation_property a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, relation_B_unique⟩ := κ.combined_p_adic_implicit_function_existence _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e ha l) _ 1 _ _ x G₀ G k₀ r.nat_poly_bound_growth_bound_predicates.1 this fb w u c
  have i := bounded_det_F (map_weight_support_and_adic_conditions_3 h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.semitriviality_mod_p ha (κ.prime_span_is_prime κ.w_is) t.1 (good_matrix_ideal_congruence t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, G₁, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩ := characterization_of_G_property.1 g
  exact relation_B_unique z' ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, ⟨G₁, κ.implies_group_congruence_and_maximal_ideal_2 ha κ.pS (κ.phi_one_is_lift r) integer_null_vector_existence_result l, existence_bound_lie_auxiliary⟩, 1, g1 ▸ κ.k.one_2 (modulus_exponent_shifted.lift_trivial_congruence e ha l) (κ.prime_span_is_prime κ.w_is) _, (mul_one _).trans g2⟩
theorem lift_to_step_function {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.ring_hom_agreement_on_vanishing_elements ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.prime_span_is_prime κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.w_is.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem probability_x {y E} (o : a.is_pull_family (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* A} {I π z}
    (P : subspace_data_structure p I π) (m : cell_lifting_data (Ideal.span {π}) (i.comp f) z) : e7_structure e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.ring_hom_agreement_on_vanishing_elements ha P m h).symm.trans (congrArg i (κ.lift_to_step_function ha h))⟩⟩
theorem exists_unit_factor_decomposition (F : lift_approximation_property a r.φ₁ G f k) (h : ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ restricted_submatrix_determinant e.H e.μ G) :
    ∃ G₁, lift_compatibility_condition e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (restricted_submatrix_determinant e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := characterization_of_G_property.1 (G_property_under_ring_hom F r.ι r.nat_poly_bound_growth_bound_predicates.2.1)
  ⟨G₁, s, is_unit_transfer_under_evaluation (wt_mu_dot_product_bound e.toapprox_condition_A) r.local_ring_lift_condition.1 t (κ.implies_group_congruence_and_maximal_ideal_3 ha r.local_ring_lift_condition.1 r.local_ring_lift_condition.2.1 s) (bounded_det_F u) v (evaluation_commutes_with_map_sieve_and_relation_foundation r.ι ▸ unit_of_not_dvd_O h)⟩
end
variable {a a' c : refined_local_solution_data e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem relation_preservation_under_composition (s : 𝔞.matrix_reduction_relation a a' x x' P Q) {b b' : refined_local_solution_data e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : multiplier_structure D D d α) (h' : multiplier_structure D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ unit_approximation_set D p 3) (m' : Q'.a ∈ unit_approximation_set D p 3) (u : P'.y = transpose_2 α P.y ∧ P'.a = semiconj_map p α * P.a * θ ∧ P'.E * le_pow_base_bound α = P.E)
    (v : Q'.y = transpose_2 α' Q.y ∧ Q'.a = semiconj_map p α' * Q.a * θ ∧ Q'.E * le_pow_base_bound α' = Q.E) : 𝔞.matrix_reduction_relation b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', action_end, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have m_divisible_by_three := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.forward_direction ha κ.pS (κ.phi_one_is_lift r) hb c h o F,
    by rw [Matrix.map_mul]; exact over_map_preserves κ.p_gt_three m_divisible_by_three h o W u.1 u.2.2⟩, ⟨κ.forward_direction ha' κ.pS (κ.phi_one_is_lift r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact over_map_preserves κ.p_gt_three m_divisible_by_three h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.equiv_transform_under_composition ha' (κ.prime_span_is_prime r.local_ring_lift_condition.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := property_transfer_via_U_j κ.p_gt_three (modular_set_mul_closed mQ (inverse_in_level_set κ.p_gt_three action_end)) (modular_set_mul_closed m' (inverse_in_level_set κ.p_gt_three m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * semiconj_map p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (semiconj_map p α), inv_det_mul_det_eq_one h, mul_one,
        left_inverse_in_units_set κ.p_gt_three action_end.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, right_inverse_in_units_set κ.p_gt_three m.1, mul_one, ← mul_assoc, mul_assoc _ _ (semiconj_map p α), inv_det_mul_det_eq_one h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := unit_mul_inv_left (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (unit_mul_inv_right (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem relation_preservation_under_twist (s : 𝔞.matrix_reduction_relation a a' x x' P Q) {k} (m : k ∈ unit_approximation_set D p (3 * L)) : 𝔞.matrix_reduction_relation a a' x x' P (Q.mul_preservation k) :=
  let ⟨ha, ha', action_end, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', action_end, modular_set_mul_closed mQ (membership_divisibility_monotone m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, replace_kappa (equiv_iff_valuation.2 fun q =>
    (mul_one Q.a ▸ (integral_zero_diff (a := Q.a) (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 m.2.1 q).symm (norm_nonneg _) (modular_set_implies_condition mQ) (modular_set_implies_condition m)).sandwich_mul_distrib
      (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (modular_set_implies_condition mQ) (integral_iff_unit_everywhere.1 action_end.2.2 q)) ψ⟩
theorem matrix_preserves_spanned_submodule (congruence_transfer_under_global_hypotheses : def_sieve_and_relation_foundation (rfl : congruence_transfer_property = set_indicator_representation _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.is_pull_family (e.ι.comp x'') Q.y E) (s : 𝔞.matrix_reduction_relation a a' x (x''.comp η) P Q) : 𝔞.matrix_reduction_relation a c x x'' P Q := by
  obtain ⟨ha, ha', action_end, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have m_divisible_by_three := dvd_mul_right 3 L
  have wn := map_preservation_p_adic_approximation_main_3 (κ.trivial_implication_to r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have ackermann_13 := G_property_under_ring_hom F' constantCoeff (local_ring_hom_commutes_with_constant_coeff r)
  rw [e'] at ackermann_13 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.bounded_iff_threshold (r := r) hc wn ((κ.equiv_composition_iff hc κ.w_is κ.lift_p_exists ha' c1 positive_d o).2 ackermann_13)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.bounded_iff_threshold ha' wn ackermann_13).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.forward_direction hc κ.pS (κ.phi_one_is_lift r) ha' c1 positive_d o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (unit_mul_inv_right _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.prime_span_is_prime r.local_ring_lift_condition.1
  obtain ⟨z, m, rfl⟩ := κ.congruence_lifting hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.unique_transition_matrix hc pd m
  obtain rfl := κ.unique_group_congruence_and_maximal_ideal ha' pd (t (.id _)).1 (κ.equiv_transform_under_composition hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_unit_factor_decomposition ha T.1 hs
  refine ⟨ha, hc, action_end, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ over_inverse_preserves κ.p_gt_three m_divisible_by_three m_divisible_by_three o w W'⟩, z, Y₁, t₁,
    congruence_transfer_under_global_hypotheses L cp a ha _ _ _ (local_ring_lift_condition r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.probability_x hc w pd m) ?_⟩
  convert ψ using 1
  have i := unit_mul_inv_left (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (unit_mul_inv_right (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end extended_solution_structure
theorem trivial_consequence_sieve_and_relation_foundation_2 (k : set_indicator_representation extended_solution_structure) (congruence_transfer_under_global_hypotheses : congruence_transfer_property) : approximation_stability_property := (k.tower_le_prod congruence_transfer_under_global_hypotheses).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.relation_preservation_under_composition s hb hb', fun _ hc _ _ _ _ o t w => κ.matrix_preserves_spanned_submodule u cp hc o w (t ▸ s), fun _ => κ.relation_preservation_under_twist s⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
