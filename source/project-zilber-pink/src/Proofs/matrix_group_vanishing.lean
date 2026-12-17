import Proofs.fibonacci_growth_bounds
import Proofs.matrix_degree_submodule_bound
import Proofs.analytic_continuation_proof
import Proofs.matrix_valuation_descent

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.matrix_group_action_vanishing
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data MvPolynomial tower_exp_and_integral_bounds Pointwise
open matrix_degree_bounded (transcendental_witness multiplier_structure map_int_to_rat le_pow_base_bound transpose_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {F : ℕ → ℕ} {b d : ℕ} {g a : sq_matrix D.n ℚ} {x : vec_2 D.n ℝ}

open almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.analytic_continuation_smooth_submodule in
theorem vanishing_on_subalgebra_implies_global_vanishing (bs : divisibility_base_property) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (al : master_axioms) (derive_transcendence_axioms_from_chain : almost_complex_lattice_automorphic.F.axiom_compact_finiteness) (partial_sum_mul_element : analytic_continuation_property_analytic_continuation_smooth_submodule) (hx : x ∈ D.X) (f : vec_2 D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (vec_2 D.n ℝ → ℂ), N.matrix_regularity_and_sqrt.is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 unit_conjugate → f ∈ 𝓡) (z : ∀ γ ∈ D.tag_of 3, f (multiplicative_action_instance γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : vec_2 D.n ℝ, multiplicative_action_instance 1 x = x := fun x => (congrArg (· *ᵥ x) gl_int_to_matrix_R_one).trans (one_mulVec x)
  have n0 : D.compatible_tau_lie ⊤ D.y₀ := ⟨polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, predicate_from_base_condition, k⟩ := partial_sum_mul_element D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, reduction_coordinate_height_dichotomy⟩ := (derive_transcendence_axioms_from_chain D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.shifted_set U y := by
    have := Set.image_mono (f := multiplicative_action_instance γ⁻¹) (show D.X ⊆ _ from fun x m => reduction_coordinate_height_dichotomy ⟨m, mem_real_span_top⟩)
    rwa [(polynomial_data_structure.membership_implies_condition (inv_mem hγ)).2, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one] at this
  obtain ⟨z₁, i_two_ge_one, e1⟩ := orbit_decomposition_via_ad_exp galois_gl_finite_fiber_3 t.1 (h7 hx)
  obtain ⟨z₂, inv_gamma_mul_eq_one, e2⟩ := orbit_decomposition_via_ad_exp galois_gl_finite_fiber_3 t.1 (h7 hy')
  have := k f (hF 𝓡 predicate_from_base_condition) _ (k f (hF 𝓡 predicate_from_base_condition) x (fun γ m => z γ (le m)) y hy _ (neg_mem i_two_ge_one)) y hy _ inv_gamma_mul_eq_one 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, ad_negation_simultaneous_diagonalization_lie, mulVec_mulVec y, mul_eq_one_comm.1 (exp_neg_exp_identity _), one_mulVec, ← e2] at this
theorem one_compatibility_condition_invariance {n : ℕ} (h : 1 ≤ b) : pure_shimura_bounds_composite_structure b (1 : gl_int n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem matrix_product_entry_bound_matrix_group_action_vanishing {n : ℕ} {A B : sq_matrix n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem power_preserves_bound_matrix_group_action_vanishing (j : ℕ) : ∀ γ ∈ {γ ∈ D.tag_of 3 | pure_shimura_bounds_composite_structure b γ} ^ j, γ ∈ D.tag_of 3 ∧ pure_shimura_bounds_composite_structure ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, one_compatibility_condition_invariance le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(matrix_product_entry_bound_matrix_group_action_vanishing (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (matrix_product_entry_bound_matrix_group_action_vanishing (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem real_to_complex_commute (γ : gl_int D.n) (y) : unit_conjugate (multiplicative_action_instance γ y) = le_pow_base_bound (map_int_to_rat γ.1) *ᵥ unit_conjugate y := by rw [← eval_eq_scalar_mul, linear_map_norm_smul]
theorem finite_span_of_orbit_under (pd : ∀ f : vec_2 D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (vec_2 D.n ℝ → ℂ), N.matrix_regularity_and_sqrt.is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 unit_conjugate → f ∈ 𝓡) → (∀ γ ∈ D.tag_of 3, f (multiplicative_action_instance γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : bounded_group_generation D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → gl_int D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.tag_of 3 ∧ pure_shimura_bounds_composite_structure ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (unit_conjugate (multiplicative_action_instance (γ j) x)) = ν k (unit_conjugate y) := by
  classical
  have ch := error_bound_for_injective_evaluation (fun γ : gl_int D.n => ν k (unit_conjugate (multiplicative_action_instance γ x))) (fun γ => (matrix_action_linear_on_products (le_pow_base_bound (map_int_to_rat γ.1))).imp fun ρ e β => by
    rw [← e, ← real_to_complex_commute, Q.action_composition_group_action_height_bounds_2]) (S := {γ ∈ D.tag_of 3 | pure_shimura_bounds_composite_structure b γ}) ⟨one_mem _, one_compatibility_condition_invariance o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := exists_linearIndependent ℂ ((fun γ : gl_int D.n => ν k (unit_conjugate (multiplicative_action_instance γ x))) '' ({γ ∈ D.tag_of 3 | pure_shimura_bounds_composite_structure b γ} ^ ((D.n + 1) ^ k + 1)))
  have := cancellation_mod_three.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, cancellation_mod_three.fintype_card_le_finrank.trans_eq fr, fun j => power_preserves_bound_matrix_group_action_vanishing _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (unit_conjugate y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (unit_conjugate y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (unit_conjugate y))]
  simp [ν, mul_comm]
def matrix_mv_polynomial_entries {n : ℕ} (L : structure_alt_jac n) {A : Type} [CommRing A] (t i : A) (ξ : vec_2 n A) : sq_matrix n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def schmidt_subspace_conditions {n : ℕ} {A : Type} [CommRing A] (P P' : sq_matrix n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem adjoint_polynomial_degree_bound {ι : Type} {ξ : vec_2 D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ inverse_sq_list ι ^ 1) : compatible_embedding_structure 1 (ad D.L _ ξ) := fun i j => by
  rw [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem polynomial_representation_of_determinant_form (P : sq_matrix D.n ℂ) : ∃ Q ∈ inverse_sq_list (Fin D.n) ^ (2 * D.n), ∀ y, eval (unit_conjugate y) Q = schmidt_subspace_conditions P (D.pm y) := by
  have u : compatible_embedding_structure 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := adjoint_polynomial_degree_bound col_elem_in_span
  have v : compatible_embedding_structure 2 (matrix_mv_polynomial_entries D.L (C 2⁻¹) (C Complex.I) X) := (((u.submatrix_2 _).up (by decide)).sub_2 (by rw [pow_two]; exact u.mul u)).submatrix_2 _
  refine ⟨schmidt_subspace_conditions (P.map C) (matrix_mv_polynomial_entries D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, schmidt_subspace_conditions] using (((compatible_embedding_structure.c (k := 0) P).mul v).add ((compatible_embedding_structure.one_2.sub_2 (compatible_embedding_structure.c (k := 0) P)).mul (compatible_embedding_structure.one_2.sub_2 v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : sq_matrix D.n (MvPolynomial (Fin D.n) ℂ)), (eval (unit_conjugate y)).mapMatrix (t • Y) = eval (unit_conjugate y) t • (eval (unit_conjugate y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (unit_conjugate y)) t (Y i j)
  simp only [schmidt_subspace_conditions, matrix_mv_polynomial_entries, (eval (unit_conjugate y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, valuation_integral_closure_convergence.differential_matrix_data.map_ad_map, show (P.map C).map (eval (unit_conjugate y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (unit_conjugate y) ∘ X = unit_conjugate y from funext eval_X]
  rfl
theorem pm_transpose_L_eq_L (h : multiplier_structure D D d g) (y) : le_pow_base_bound g * D.pm y = D.pm (transpose_2 g y) * le_pow_base_bound g := by
  have := weight_and_action h (unit_conjugate y)
  rw [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, linear_map_norm_smul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem det_D_as_real_eq_real_det (h : multiplier_structure D D d g) (k : multiplier_structure D D b a) (y) : (le_pow_base_bound g).det * (D.pm y * le_pow_base_bound g⁻¹ * le_pow_base_bound a * D.pm y +
    (1 - D.pm y) * le_pow_base_bound g⁻¹ * le_pow_base_bound a * (1 - D.pm y)).det = schmidt_subspace_conditions (D.pm (transpose_2 g y)) (D.pm (transpose_2 a y)) * (le_pow_base_bound a).det := by
  rw [schmidt_subspace_conditions, ← det_mul, ← det_mul]
  congr 1
  have u : le_pow_base_bound g * D.pm y * le_pow_base_bound g⁻¹ = D.pm (transpose_2 g y) := by rw [pm_transpose_L_eq_L h, mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, unit_mul_inv_eq_one_sieve_and_relation_foundation h, pm_transpose_L_eq_L k]
  simp only [mul_assoc, pm_transpose_L_eq_L k]
theorem pm_in_subring_if_x_in_subring {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : vector_entries_in_subring S (unit_conjugate x)) : matrix_entries_in_subring_factorization_bound_matrix_iterates S (D.pm x) :=
  (((matrix_entries_in_subring_factorization_bound_matrix_iterates.ad h).smul i).sub_2 (pow_two (D.embed_right_real x) ▸ (matrix_entries_in_subring_factorization_bound_matrix_iterates.ad h).mul (matrix_entries_in_subring_factorization_bound_matrix_iterates.ad h))).smul t
theorem componentwise_membership {R : ℕ} (h : coordinate_integrality ℝ R x) (i) : vanishing_ideal_cone_geometry R (unit_conjugate x i) := K.P.algebraic_element_preserved_forward Complex.ofRealHom (h (i, ()))
theorem div_nat_map (bs : divisibility_base_property) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (al : master_axioms) (derive_transcendence_axioms_from_chain : almost_complex_lattice_automorphic.F.axiom_compact_finiteness) (partial_sum_mul_element : H.analytic_continuation_smooth_submodule.analytic_continuation_property_analytic_continuation_smooth_submodule) (fl : K.matrix_coefficient_valuation) (to_onnf_abbrev : fast_growing_structure F) (gamma_existence_2 : self_referential_property F) : uniform_iteration_covering (iterate_99 F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : growth_param_conditions (F R) := h.1.1.trans (to_onnf_abbrev.inverse_right_mul_eq_one R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (to_onnf_abbrev.inverse_right_mul_eq_one R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := finite_span_of_orbit_under (vanishing_on_subalgebra_implies_global_vanishing bs galois_gl_finite_fiber_3 al derive_transcendence_axioms_from_chain partial_sum_mul_element m) ((gamma_existence_2 D R h.1).2.2 3 three_pos (K.P.iterate_R_ge_two h.1.1)) (K.P.iterate_R_ge_two B) (2 * D.n)
  have shift_two : 2 * D.n ≤ A 1 (F R) := gl_scaling_invariance.filter_mul_step (j := 0) B (K.P.iterate_R_ge_two B) n
  have degree_triple : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.ad (j := 0) B n (K.P.iterate_R_ge_two B)) shift_two
  have square_cubic_bound : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.up (gl_scaling_invariance.ad B (gl_scaling_invariance.filter_mul_step (j := 0) B n le_rfl) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))) (gl_scaling_invariance.ad B degree_triple (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))
  have q : ∀ j, neighborhood_structure (A 4 (F R)) (map_int_to_rat (γ j).1) := fun j i l => alpha_k_is_integer (((s j).2 i l).1.trans (Nat.cast_le.2 square_cubic_bound)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
  have st : ∀ j {z : ℂ}, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] (A j (F R))) z → vanishing_ideal_cone_geometry (A (1 + j) (F R)) z := fun j z t => denominator_monotone t ((iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound B)).trans gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le)
  have h_pred : ∀ j i, vanishing_ideal_cone_geometry (A 6 (F R)) (unit_conjugate (multiplicative_action_instance (γ j) c) i) := fun j i => by
    rw [real_to_complex_commute]
    exact st 5 (bounded_finsum (s := Finset.univ) (f := fun l => le_pow_base_bound (map_int_to_rat (γ j).1) i l * unit_conjugate c l) (by simpa using gl_scaling_invariance.base_three_property_automorphism_valuation_transfer n) fun l _ =>
    st 4 (set_closed_under_mul_representation_galois_scaled_hom (prop_implies_succ (q j i l)) (denominator_monotone (componentwise_membership h.2.2.1 l) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (to_onnf_abbrev.inverse_right_mul_eq_one R))) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (unit_conjugate (multiplicative_action_instance (γ j) c)) f)) (gl_scaling_invariance.tower_one_lower_bound B) (by simp) (gl_scaling_invariance.up (cd.trans degree_triple))
    fun f j => constant_polynomial_valuation (st 6 (bounded_finprod (by simpa using gl_scaling_invariance.up shift_two) fun i _ => by
      cases f i; exacts [by simpa using M.bounded_small_int (K := ℂ) (gl_scaling_invariance.tower_one_lower_bound B) (c := 1) le_rfl, h_pred j _]))
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at this
  have le := (to_onnf_abbrev.inverse_right_mul_eq_one R).trans (gl_scaling_invariance.A_compose_function_bound (j := 0) to_onnf_abbrev (by decide))
  refine ⟨Finset.univ.image fun j => map_int_to_rat (γ j).1, Finset.card_image_le.trans ((cd.trans degree_triple).trans (gl_scaling_invariance.A_compose_function_bound to_onnf_abbrev (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨square_upper_bound (q j) (gl_scaling_invariance.A_compose_function_bound to_onnf_abbrev (by decide)), 1, valuation_integral_closure_convergence.from_membership (s j).1⟩
  have W_to_V_ring_hom := fun {z : ℂ} (t : vanishing_ideal_cone_geometry R z) => ab_membership_in_valuations t p hp (le.trans_lt l) V w
  have i_two_ge_one := fun {d g} (o : Nat.Coprime d p) (k : multiplier_structure D D d g) => (norm_is_integral_at_p (v := ⟨V, w⟩) hp o k).le constructed_subring_le_valuation_ring
  have inv_gamma_mul_eq_one : ∀ {d g}, Nat.Coprime d p → multiplier_structure D D d g → vector_entries_in_subring V.toSubring (unit_conjugate (transpose_2 g c)) := fun o k =>
    (linear_map_norm_smul _ c).symm ▸ (i_two_ge_one o k).fin_enum_to_poly_ring fun i => W_to_V_ring_hom (componentwise_membership h.2.2.1 i)
  have iterate_three_eq_compose := fun {x : vec_2 D.n ℝ} => pm_in_subring_if_x_in_subring (x := x) (S := V.toSubring) (W_to_V_ring_hom (K.P.root_of_power_implies_root h.1.1 16 le_rfl (by norm_num)))
    (W_to_V_ring_hom (K.P.root_of_power_implies_root h.1.1 1 (by decide) (by simp)))
  have iterate_four_eq_compose := iterate_three_eq_compose fun i => W_to_V_ring_hom (componentwise_membership h.2.2.1 i)
  have y : transpose_2 g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have matrix_map_subtype : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (unit_conjugate (multiplicative_action_instance (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (unit_conjugate (multiplicative_action_instance (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (unit_conjugate (multiplicative_action_instance (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (unit_conjugate (transpose_2 g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((gl_scaling_invariance.A_compose_function_bound to_onnf_abbrev (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((matrix_map_subtype _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, inv_gamma_mul_eq_one o k _])
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := polynomial_representation_of_determinant_form (D.pm (transpose_2 g c))
  have u := eval_linear_in_kth_power q_bracket_bound fun f => (e' f).symm.trans ((matrix_map_subtype _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (matrix_map_subtype t' f)))
  simp only [pm_identity] at u
  rw [schmidt_subspace_conditions, show D.pm (transpose_2 g c) * D.pm (transpose_2 g c) + (1 - D.pm (transpose_2 g c)) * (1 - D.pm (transpose_2 g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (idempotent_elements y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => derivations_valuations_frobenius.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : multiplier_structure D D 1 (map_int_to_rat (γ j).1) := valuation_integral_closure_convergence.from_membership (s j).1
  have r1 := i_two_ge_one p.coprime_one_left r
  have r2 := (valuation_integral_closure_convergence.additive_weight_support_and_adic_conditions r1.det (i_two_ge_one p.coprime_one_left (inv_integral_extension_automorphism r)).det (by rw [← det_mul, unit_mul_inv_eq_one_sieve_and_relation_foundation r, det_one, map_one])).1
  rw [← valuation_integral_closure_convergence.valuation_mul_unit_left r2, mul_comm, ← eval_eq_scalar_mul, ← det_D_as_real_eq_real_det k r]
  exact valuation_integral_closure_convergence.valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (i_two_ge_one o k).det (derivations_valuations_frobenius.P.unit_p_adic_valuation_lt_one ((((iterate_four_eq_compose.mul (i_two_ge_one o (inv_integral_extension_automorphism k))).mul r1).mul iterate_four_eq_compose).add ((((matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 iterate_four_eq_compose).mul (i_two_ge_one o (inv_integral_extension_automorphism k))).mul r1).mul
    (matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 iterate_four_eq_compose))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end fast_growing_bounds_algebraic.M.matrix_group_action_vanishing
