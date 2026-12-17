import Proofs.diophantine_approximation_props
import Proofs.ackermann_growth_bound_2
import Proofs.lie_algebra_embedding_nilpotent
import Proofs.diophantine_approx_bound_4
import Proofs.polynomial_eval_growth
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups theta_series_lie_algebra.LT.block_matrix_bilinear augmented_filter_structure
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] fast_growing_bounds_algebraic.A

open Polynomial in
theorem alpha_k_is_integer {R : ℕ} {c : ℤ} (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R (c : ℚ)) : |c| ≤ R := by
  obtain ⟨P, p0, -, b, e⟩ := h
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  obtain ⟨Q, q, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P p0 0
  generalize rootMultiplicity 0 P = k at q
  rw [map_zero, sub_zero] at q n
  replace e : P.eval c = 0 := Int.cast_injective (α := ℚ) ((aeval_algebraMap_apply_eq_algebraMap_eval c P).symm.trans (e.trans Int.cast_zero.symm))
  rw [q, eval_mul, eval_pow, eval_X, mul_eq_zero_iff_left (pow_ne_zero k c0)] at e
  have := b (0 + k)
  rw [q, coeff_X_pow_mul] at this
  exact (Int.le_of_dvd (abs_pos.2 (mt X_dvd_iff.2 n)) ((abs_dvd _ _).2 ((dvd_abs _ _).2 (IsRoot.dvd_coeff_zero e)))).trans this
theorem axiom_of_nonvanishing_instance {μ : Type} [Fintype μ] {n X : ℕ} {M : Matrix μ (Fin n) ℤ} (inj : ∀ s, M *ᵥ s = 0 → s = 0) {s : Fin n → ℤ}
    (hM : ∀ i j, |M i j| ≤ X) (ht : ∀ i, |(M *ᵥ s) i| ≤ X) (j) : |s j| ≤ (n.factorial * (Fintype.card μ * (X * X)) ^ n : ℕ) := by
  have d : (Mᵀ * M).det ≠ 0 := fun z => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine v0 (inj v (dotProduct_self_eq_zero.1 ?_))
    have := congrArg (v ⬝ᵥ ·) e
    simp only [dotProduct_zero] at this
    rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  have b (f t : μ → ℤ) (p : ∀ i, |f i| ≤ X) (q : ∀ i, |t i| ≤ X) : |∑ i, f i * t i| ≤ (Fintype.card μ * (X * X) : ℕ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * X) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
  have a := det_le (A := (Mᵀ * M).updateCol j ((Mᵀ * M) *ᵥ s)) (abv := AbsoluteValue.abs)
    (x := ((Fintype.card μ * (X * X) : ℕ) : ℤ)) fun i k => by
      rw [updateCol_apply, ← mulVec_mulVec]
      split_ifs
      exacts [b _ _ (hM · i) ht, b _ _ (hM · i) (hM · k)]
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Fintype.card_fin,
    AbsoluteValue.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (a.trans_eq (by push_cast; rfl))
theorem pred_sum_equiv_iff {α : Type} {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {x : Fin n → α} {x' : Fin n' → α} (P : α → Prop) :
    (∀ i, P (vec_concat e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  ⟨fun h => ⟨fun i => by simpa [vec_concat] using h (e (.inl i)), fun i => by simpa [vec_concat] using h (e (.inr i))⟩, fun h i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    exacts [by simpa [vec_concat] using h.1 i, by simpa [vec_concat] using h.2 i]⟩
theorem bilinear_form_as_sum {g n : ℕ} (b : Fin n → matrix_over g ℤ) (a : vec_2 n ℤ) (p q) : threshold_count ℤ b a p q = ∑ i, a i * b i p q := by
  rw [rank_equals_kR, Matrix.sum_apply]; rfl
theorem basis_entry_bound {g R : ℕ} {B : augmented_filter_structure g} {b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} (s : diophantine_approximation_bounds_7.basis_good_condition B R) (ρ : B.ρ = threshold_count ℚ b) (i p q) : |b i p q| ≤ R := by
  have := s.2.2.2 i p q
  rw [ρ, eval_single_eq_coeff] at this
  exact alpha_k_is_integer this

variable {g : ℕ} {B B' : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} {E₂ : data_bundle_almost_complex_lattice_automorphic} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b' : Fin B'.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b₂ : Fin B₂.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : lifting_condition_integrality_embedding_bounded e e₂ b b' b₂ Λ)
include h
theorem lifting_condition_integrality_embedding_bounded.weight_function_sieve_bilinear_intersection_axioms {R : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions R) (hg : g ≤ R) (n1 : B.transfer_structure_transfer_structure_and_integral_closure.n ≤ R) (shift_two : B'.transfer_structure_transfer_structure_and_integral_closure.n ≤ R) (degree_triple : B₂.transfer_structure_transfer_structure_and_integral_closure.n ≤ R) (s1 : ∀ i p q, |b i p q| ≤ R)
    (s2 : ∀ i p q, |b' i p q| ≤ R) (cancellation_mod_three : ∀ i p q, |b₂ i p q| ≤ R) (i k) : |Λ i k| ≤ fast_growing_bounds_algebraic.A 9 R := by
  obtain ⟨a, d, a', d', w⟩ := surj_onto_image (e₂ := e₂) (Pi.single k (1 : ℤ))
  have o : ∀ j, |(Pi.single k 1 : vec_2 E₂.n ℤ) j| ≤ (1 : ℕ) := fun j => by rw [Pi.single_apply]; split_ifs <;> simp
  obtain ⟨s, u, v⟩ := h.ex ℤ a d a' d'
  rw [← w] at u
  rw [w, pred_sum_equiv_iff (|·| ≤ ((1 : ℕ) : ℤ)), pred_sum_equiv_iff (|·| ≤ ((1 : ℕ) : ℤ)), pred_sum_equiv_iff (|·| ≤ ((1 : ℕ) : ℤ))] at o
  have : R ≤ R := le_rfl
  have r1 : ((1 : ℕ) : ℤ) ≤ fast_growing_bounds_algebraic.A 9 R := Int.ofNat_le.2 (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))
  have m (t : vec_2 B₂.transfer_structure_transfer_structure_and_integral_closure.n ℤ) (p : fin_g_coproduct (g + g) × fin_g_coproduct (g + g)) : (of (fun (p : fin_g_coproduct (g + g) × fin_g_coproduct (g + g)) j => b₂ j p.1 p.2) *ᵥ t) p =
      threshold_count ℤ b₂ t p.1 p.2 := (Finset.sum_congr rfl fun j _ => mul_comm (b₂ j p.1 p.2) (t j)).trans (bilinear_form_as_sum b₂ t p.1 p.2).symm
  rw [show Λ i k = vec_concat B₂.e s (vec_concat e d d') i by rw [← u]; simp]
  refine (pred_sum_equiv_iff (|·| ≤ (fast_growing_bounds_algebraic.A 9 R : ℤ))).2 ⟨fun j => (axiom_of_nonvanishing_instance (X := R * (1 * R))
    (M := of fun (p : fin_g_coproduct (g + g) × fin_g_coproduct (g + g)) j => b₂ j p.1 p.2) (fun t z => h.m₂.inj ((Matrix.ext fun p q =>
      (m t (p, q)).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => (cancellation_mod_three ..).trans (Int.ofNat_le.2 ?_))
      (fun p => ?_) j).trans (Int.ofNat_le.2 ?_),
    (pred_sum_equiv_iff (|·| ≤ (fast_growing_bounds_algebraic.A 9 R : ℤ))).2 ⟨fun j => (o.1.2 j).trans r1, fun j => (o.2.2 j).trans r1⟩⟩ i
  · rw [one_mul]; exact Nat.le_mul_self R
  · rw [m, v, block_diagonal_alg_hom_spec, reindex_apply, submatrix_apply]
    rcases (theta_series_lie_algebra.g_inverse_lipschitz g g).symm p.1 with x | x <;> rcases (theta_series_lie_algebra.g_inverse_lipschitz g g).symm p.2 with y | y
    · exact (congrArg abs (bilinear_form_as_sum b a x y)).trans_le ((integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework o.1.1 (s1 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ n1)))
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · exact (congrArg abs (bilinear_form_as_sum b' a' x y)).trans_le ((integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework o.2.1 (s2 · x y)).trans (Int.ofNat_le.2 (Nat.mul_le_mul_right _ shift_two)))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem lifting_condition_integrality_embedding_bounded.property_case_25 (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (G : theta_series_lie_algebra.composite_prop_bundle) (x : full_theorem_hypotheses) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) {R₀ R : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions R) (sz : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data B₂.E R) (n₂ : E₂.n ≤ R)
    (hA : ∀ i k, |Λ i k| ≤ R) (re : fast_growing_bounds_algebraic.uniform_bounded_approximation E₂ R₀) (monomial_inverse_map : fast_growing_bounds_algebraic.lie_lattice_approximation_property E₂ R₀ R) : ∃ c ≤ fast_growing_bounds_algebraic.A 36 R, ∀ U N y, E₂.compatible_tau_lie U y → E₂.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.valuation_divisibility_property_bounded_integer_matrix_constructions (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, _, ha⟩ := submatrix_2 B₂.E R f_preserves_bound sz
  obtain ⟨k, bound_composed, hk⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds ((C E₂.n * (C R * (C R * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk bound_composed
  have : R ≤ R := le_rfl
  refine ⟨k, bound_composed.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, q⟩ := re y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank t o).1
  obtain ⟨v, predicate_from_base_condition⟩ := ((x.le_H_plus_one_times_pi E₂ _ _ o').2.1 N).1 (bounded_lattice_approximation.map_preserves_dependence t d)
  have s : bounded_rational_submodule (U.map (int_vec_to_rat γ).mulVecLin) (R * N ^ 2) := bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 predicate_from_base_condition o' fun i => Submodule.subset_span ⟨(predicate_from_base_condition.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast monomial_inverse_map _ _ N v q o' predicate_from_base_condition j i⟩
  obtain ⟨N', nb, bounded_of_succ⟩ := (ha _ (E₂.n * (R * (R * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (integral_lift_result.lift_equiv s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (bounded_lattice_approximation.embedding_mul_vec _ _).symm, fun i => integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (hA i) v⟩))).1 _
    (h.prime_bound.top_divides_y0 (fun w => by rw [int_cast_q_to_r_commutes, h.commutator_x]) (h.scalar_multiple_in_eigenspace l o'.1) o')
  obtain ⟨η, i, j⟩ := h.gamma_in_level3_implies_L_property G.f.complexification_tensor_lift G.f.gram_det_bounds x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert bounded_lattice_approximation.map_preserves_dependence i bounded_of_succ using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (int_vec_to_rat γ⁻¹), show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, one_mulVec]
omit h

theorem iterated_function_has_property (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) {F : ℕ → ℕ} (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure F) (re : fast_growing_bounds_algebraic.self_referential_property F) : diophantine_approximation_bounds_7.uniform_pair_reduction F^[6] := by
  intro g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd
  obtain ⟨b, ρ, m⟩ := good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨b', ρ', m'⟩ := good_config_implies_basis B'.pi_single_one_degree_bound
  obtain ⟨b₂, ρ₂, m₂⟩ := good_config_implies_basis B₂.pi_single_one_degree_bound
  obtain ⟨Λ, h⟩ := lifting_exists p p₂ m m' m₂
  have u (R) := (diophantine_approximation_bounds_7.F_strictly_exceeds_identity to_onnf_abbrev R).le
  have double_submodule_via_product := (u R).trans (u _)
  have h_mem : fast_growing_bounds_algebraic.bounded_integral_element_bounded_integrality E₂ (F R) := ⟨sd.1.trans (u R), ⟨sd.2.1.1.trans (u R), fun i j k => (sd.2.1.2 i j k).trans (Int.ofNat_le.2 (u R))⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := sd.2.2 j; ⟨P, a, b.trans (u R), fun i => (c i).trans (Int.ofNat_le.2 (u R)), d⟩⟩
  obtain ⟨c, tuple_x, hc⟩ := h.property_case_25 a.l a.G x submatrix_2 (R := F (F R)) (sd.1.trans double_submodule_via_product) ⟨s₂.2.2.1.2.1.1.trans double_submodule_via_product, fun i k m =>
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s₂.2.2.1.2.1.2 i k m))).trans double_submodule_via_product⟩ (sd.2.1.1.trans double_submodule_via_product)
    (fun i k => (h.weight_function_sieve_bilinear_intersection_axioms sd.1 hg s.2.1.2.1.1 s'.2.1.2.1.1 s₂.2.1.2.1.1 (basis_entry_bound s ρ) (basis_entry_bound s' ρ') (basis_entry_bound s₂ ρ₂) i k).trans
      (Int.ofNat_le.2 ((to_onnf_abbrev.le R).trans (u _)))) (re E₂ R sd).1 (re E₂ _ h_mem).2.1
  refine fun G => ⟨_, fun N y o d => (hc G N y o d).imp fun _ q => ⟨q.1.trans (Nat.pow_le_pow_right (by omega)
    (tuple_x.trans (diophantine_approximation_bounds_7.A_9i_le_iterated_F to_onnf_abbrev 4 _))), q.2⟩, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, double_poly_map⟩ := (mem_set_block_diag_iff _ _).1 u.1
  refine and_congr ((maps_into_E_X B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (maps_into_E_X B m1) (maps_into_E_X B' double_poly_map))).symm))
    (and_congr h.prime_bound.sub_2 ?_)
  rw [h.shifted_value a.l m1 double_poly_map, ← int_cast_q_to_r_commutes]
  exact h.prime_bound.lift_zero_mem
theorem monotone_preserves_property {F G : ℕ → ℕ} (h : diophantine_approximation_bounds_7.uniform_pair_reduction F) (l : ∀ R, F R ≤ G R) : diophantine_approximation_bounds_7.uniform_pair_reduction G := fun g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U =>
  (h g r B B' B₂ e E₂ e₂ R p p₂ hg s s' s₂ sd U).imp fun _ q => ⟨fun N y o d => (q.1 N y o d).imp fun _ q =>
    ⟨q.1.trans (Nat.pow_le_pow_right (by omega) (l R)), q.2⟩, q.2⟩
theorem combined_height_bound_with_jacobian (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) : diophantine_approximation_bounds_7.complex_traversal_chain := fun _ _ p =>
  monotone_preserves_property (iterated_function_has_property a x submatrix_2 p.to_onnf_abbrev.tofast_growing_structure p.red) (diophantine_approximation_bounds_7.iterate_F_monotone_diophantine_approximation_bounds_8 p.to_onnf_abbrev.tofast_growing_structure (by norm_num))
end automorphic_transfer_framework.T
