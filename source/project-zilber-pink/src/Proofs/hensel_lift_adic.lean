import Proofs.adic_fixed_point_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix MvPowerSeries
open frobenius_lift_framework (graded_structure)
variable {n l p m : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A R : Type} [CommRing A] [CommRing R] {a : matrix_inverse_data n m R}

variable (m A) in
abbrev irrelevant_ideal : Ideal (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := Ideal.span (Set.range X)
theorem mem_variable_ideal_pow_iff_coefficients (r : ℕ) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) : f ∈ irrelevant_ideal m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have cast_to_complex : ∀ i (g : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v boolean_component_weight d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, cast_to_complex]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ boolean_component_weight) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [cast_to_complex, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, i_two_ge_one, inv_gamma_mul_eq_one⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have iterate_three_eq_compose : ∀ j < i, d j = 0 := fun j c => by_contra fun q => inv_gamma_mul_eq_one j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (iterate_three_eq_compose j c))
          fun c => i_two_ge_one (q.2 i c)) (by simp), ite_eq_left ⟨i_two_ge_one, iterate_three_eq_compose⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem mem_variable_ideal_iff_constant_coeff_zero (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) : f ∈ irrelevant_ideal m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (irrelevant_ideal m A), mem_variable_ideal_pow_iff_coefficients]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem quotient_by_variable_ideal_pow_is_finite (P : p_adic_complete_regular p A) (r : ℕ) : p_adic_complete_regular p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A ⧸ irrelevant_ideal m A ^ r) := by
  classical
  refine property_P_preserved_under_ring_equiv (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (irrelevant_ideal m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (mem_variable_ideal_pow_iff_coefficients r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_variable_ideal_pow_iff_coefficients r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def hensel_lift_multiplicative : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) x x' →
  (∃! Y, weight_decomposition_data H a I x x' Y) ∧ ∀ Y, weight_decomposition_data H a I x x' Y → weight_condition_and_lattice_diff H Λ Y ∧ algebraic_group_decomposition.comparison_condition (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', weight_condition_and_lattice_diff H Λ Y' ∧ Y * weight_condition_commute_frobenius p H μ A = weight_condition_commute_frobenius p H μ A * Y') ∧
    ∀ x'' Y', cell_lifting_data (Ideal.span {π}) x' x'' → weight_decomposition_data H a I x' x'' Y' → weight_decomposition_data H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def hensel_lift_surjective : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, subspace_data_structure p I π →
  ∀ Z, main_arithmetic_geometry_results H μ Λ Z → ∃! x', cell_lifting_data (Ideal.span {π}) x x' ∧ ∃ Y, weight_decomposition_data H a I x x' Y ∧ strict_weight_vanishing H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure hensel_structure : Prop where
  hp : p.Prime ∧ 3 < p
  h_mu_property : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data n m R), a.base_change_data p H μ Λ → hensel_lift_multiplicative p H μ Λ a ∧ hasse_deriv_uniqueness_and_properties p H μ Λ a ∧ hensel_lift_surjective p H μ Λ a
theorem measure_m_equals_opaque_constant (ty : existence_uniqueness_of_solutions) (fb : frobenius_lift_theta_axioms_bundle) (gl_int_to_matrix_R : parametric_solver_property) : uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => hensel_structure p H μ Λ :=
  both ty (both fb (both gl_int_to_matrix_R (prime_adic_implication fun _ _ _ _ _ _ _ hp o E gl_int_to_matrix_R fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (gl_int_to_matrix_R m R a k A I π x h).1⟩⟩)))
namespace hensel_structure
variable (W : hensel_structure p H μ Λ) (o : a.base_change_data p H μ Λ)
include W
theorem beta_characterization_via_ring_hom (P : p_adic_complete_regular p A) : hypothesis_structure_nonzero_weights H μ A := W.h_mu_property A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem Z_satisfies_relation {I : Ideal A} {π : A} (d : subspace_data_structure p I π) (x : R →+* A) {k : sq_matrix n A} (matrix_right_inverse : weight_condition_and_lattice_diff H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × sq_matrix n A, cell_lifting_data (Ideal.span {π}) x s.1 ∧
      weight_decomposition_data H a I x s.1 s.2 ∧ strict_weight_vanishing H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, gl_int_to_matrix_R⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.h_mu_property A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.unique_Z_mod_pi_exists d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) matrix_right_inverse h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := gl_int_to_matrix_R A I π x d Z z
  have e := E.ex_mul_vec_eq_id (vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨double_poly_map, t', y'⟩ => ?_⟩
  · have := relation_mul_limit_integral_valuation f (product_inverse_in_S y (bounded_det_F (bounded_mul_F ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F e)] at this
  have b := ((ty A I π x _ d double_poly_map).2 _ t').1
  have := relation_mul_limit_integral_valuation (product_inverse_in_S y' (bounded_det_F (bounded_mul_F matrix_right_inverse (action_inverse_id b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F matrix_right_inverse), nonsing_inv_nonsing_inv _ (bounded_det_F b)] at this
  obtain rfl := u _ ⟨double_poly_map, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d double_poly_map).1.unique t' t)
theorem move {φ : A →+* A} (P : p_adic_complete_regular p A) (L' : Lift p φ) (r : prime_power_divisibility_property p A) {x : R →+* A} {G₀ G k : sq_matrix n A} (b : is_eisenstein_conjugate p H a φ x G₀)
    (w : index_type_third_coproduct p H μ Λ G) (matrix_right_inverse : weight_condition_and_lattice_diff H Λ k) (c : commutes_with_all_tovs φ G₀ G k) : ∃! s : (R →+* A) × sq_matrix n A, compatible_family_truncated_gauge_approximation p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, weight_decomposition_data H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := prime_span_is_prime W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.Z_satisfies_relation o d x matrix_right_inverse fun i j h => truncated_composition_in_kernel L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : weight_condition_commute_frobenius p H μ A * (g * k * g₀⁻¹) = k.map φ * weight_condition_commute_frobenius p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det_F g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.beta_characterization_via_ring_hom P).w i); have := abs_le.1 ((W.beta_characterization_via_ring_hom P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [weight_condition_commute_frobenius, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have one_le_y_x := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, bound_iterated, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨bounded_mul_F matrix_right_inverse (action_inverse_id one_le_y_x), y, G₁, bound_iterated, sandwich_mul_distrib (phi_galois_inverse (((fb A φ x P L').2 _ b).2.2 _ _ _ bound_iterated t) (bounded_det_F one_le_y_x)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (bounded_det_F one_le_y_x)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (bounded_det_F ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem E_diag_sandwich_identity (embed_to_r_vector : power_series_ring_properties) {m' : ℕ} {φ₀ : A →+* A} {φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m' A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m' A} (w : frobenius_lift_condition_p_adic_valuation_galois_2 p φ₀ φ) {G : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m' A)} (wn : index_type_third_coproduct p H μ Λ G)
    {x : R →+* A} {k : sq_matrix n A} (f : compatible_family_truncated_gauge_approximation p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m' A) × sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m' A),
      compatible_family_truncated_gauge_approximation p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := embed_to_r_vector p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨matrix_right_inverse, matrix_left_inverse, G₁, b, c⟩ := hasse_deriv_transport_with_module f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : irrelevant_ideal m' A ≤ (irrelevant_ideal m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (index_type_constructor o fb (W.beta_characterization_via_ring_hom P) (irrelevant_ideal m' A) c2 P
    (quotient_by_variable_ideal_pow_is_finite w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) matrix_right_inverse matrix_left_inverse fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (mem_variable_ideal_iff_constant_coeff_zero _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (mem_variable_ideal_iff_constant_coeff_zero _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, mem_variable_ideal_iff_constant_coeff_zero]; simp))
end hensel_structure

theorem combined_p_adic_implicit_function_existence (ty : existence_uniqueness_of_solutions) (fb : frobenius_lift_theta_axioms_bundle) (gl_int_to_matrix_R : parametric_solver_property) (embed_to_r_vector : power_series_ring_properties) : p_adic_implicit_function_existence := both (measure_m_equals_opaque_constant ty fb gl_int_to_matrix_R) (prime_adic_implication fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn matrix_right_inverse c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (map_preservation_p_adic_approximation_main_3 wn _) matrix_right_inverse c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.E_diag_sandwich_identity o embed_to_r_vector w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨hasse_deriv_transport_with_module ⟨one_le_y_x, y2, h_zero_set_cover⟩ constantCoeff (constant_coeff_comp_commute embed_to_r_vector hp w).symm, def_delta_weighted_term⟩)
  exact u' y ⟨⟨one_le_y_x, y2, h_zero_set_cover⟩, this⟩)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
