import Proofs.matrix_group_vanishing
import Proofs.cubic_idempotent_det

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L fast_growing_bounds_algebraic.M.matrix_group_action_vanishing
open fast_growing_bounds_algebraic (vanishing_ideal_cone_geometry fast_growing_structure iterate_99)
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {p d d' R j : ℕ} {v : transcendental_witness p} {g a : sq_matrix D.n ℚ} {F : ℕ → ℕ}

theorem property_transfer_3 (nat_literal_bound : fast_growing_bounds_algebraic.M.basis_diagonalization F) (h : fast_growing_bounds_algebraic.M.dc_condition D c 𝔱 R) : ∃ (E E' : sq_matrix D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ (∀ i j, vanishing_ideal_cone_geometry (F R) (E i j)) ∧
    (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ adjoin_matrix D.L (unit_conjugate c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : transcendental_witness p) δ, weight_decomposition_data v c 𝔱 δ → ∃ l : _ → ℂ, le_pow_base_bound δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨e, al, k⟩ := nat_literal_bound D c 𝔱 R h
  have b := h.2.1
  clear h
  let E : sq_matrix D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : sq_matrix D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ adjoin_matrix D.L (unit_conjugate c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • unit_conjugate c) (Submodule.smul_mem _ _ (lie_algebra_galois_descent.2 fun φ =>
      toR_mem_span_toR.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [ad_smul_linear_bilinear_symplectic_bounds, ← adjoin_matrix] at h
    have u := congrArg (· *ᵥ e i) (tuple_x b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w w_of_EE_identity w_of_WEx_identity using wt
  refine ⟨E, _, w, i, fun i j => al j i, w_of_EE_identity, dg _ _ w_of_WEx_identity, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  choose l h' using fun i => (k i).2 _ (weight_and_action h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (linear_map_norm_smul δ _).symm.trans (congrArg unit_conjugate ((coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [ad_smul_linear_bilinear_symplectic_bounds]; exact w_of_WEx_identity i) (h' i)⟩
theorem transfer_condition_factorization_bound_matrix_iterates (ch : N.arc_relation_property) (m : c ∈ D.X) (hp : p.Prime) (hj : multiplier_structure D D d' a) (h : multiplier_structure D D d g) (r : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (D.pm c))
    (i : vector_entries_in_subring (algebraic_conditions v) (Complex.I • unit_conjugate c)) (submonoid_element_is_nonsingular : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound a)) (t_is_divisible_by_p : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound g⁻¹))
    (o : v.V.valuation (D.pm c * le_pow_base_bound g⁻¹ * le_pow_base_bound a * D.pm c + (1 - D.pm c) * le_pow_base_bound g⁻¹ * le_pow_base_bound a * (1 - D.pm c)).det = 1) :
    vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c (a⁻¹ * g)) := by
  obtain ⟨b, -, e, -⟩ := to_transfer_data ch m (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism hj) h)
  rw [Matrix.mul_inv_rev, hom_inverse_involutive hj, mul_integral_extension_automorphism_4, ← mul_assoc] at e
  exact solve hp ((r.mul t_is_divisible_by_p).mul submonoid_element_is_nonsingular) (((matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 r).mul t_is_divisible_by_p).mul submonoid_element_is_nonsingular) r i b e o.not_lt
open MvPolynomial in
theorem total_degree_bound_of_evaluated_polynomial {k : ℕ} (t : ℂ) (q a : sq_matrix D.n ℂ) (Ξ : Matrix (Fin D.n) (Fin k) ℂ) :
    (boolean_formula D.L (C t) (q.map C) (a.map C) (Ξ.map C *ᵥ X) : MvPolynomial (Fin k) ℂ).totalDegree ≤ 2 * D.n := by
  have u : compatible_embedding_structure 1 (ad D.L _ (-(Ξ.map C *ᵥ X : _ → MvPolynomial (Fin k) ℂ))) := adjoint_polynomial_degree_bound fun i => neg_mem
    (show ∑ l, C (Ξ i l) * X l ∈ _ from sum_mem fun l _ => by rw [C_mul']; exact Submodule.smul_mem _ _ (col_elem_in_span l))
  have z := fun q : sq_matrix D.n ℂ => compatible_embedding_structure.c (ι := Fin k) (k := 0) q
  have := ((((z q).mul ((compatible_embedding_structure.one_2.add u.up).add ((u.mul u).submatrix_2 t))).mul (z a)).mul (z q)).add
    (((compatible_embedding_structure.one_2.sub_2 (z q)).mul (z a)).mul (compatible_embedding_structure.one_2.sub_2 (z q))).up
  rw [← pow_two] at this
  simpa only [boolean_formula, zero_add, add_zero, Fintype.card_fin] using norm_le_total_norm this.det
def spectral_gap_data (F : ℕ → ℕ) (R j : ℕ) {l m : Type} (M : Matrix l m ℂ) : Prop := ∀ a b, vanishing_ideal_cone_geometry (F^[j] R) (M a b)
section
variable (to_onnf_abbrev : fast_growing_structure F) (B : fast_growing_bounds_algebraic.growth_param_conditions R) {l m n : Type} {M M' : Matrix l m ℂ}
include to_onnf_abbrev
theorem iterated_ack5_le_ack6 {j' : ℕ} (h : j ≤ j' := by omega) : F^[j] R ≤ F^[j'] R := Function.monotone_iterate_of_id_le to_onnf_abbrev.inverse_right_mul_eq_one h R
theorem spectral_gap_data.up (h : spectral_gap_data F R j M) {j' : ℕ} (e : j ≤ j' := by omega) : spectral_gap_data F R j' M := fun a b => (h a b).up (iterated_ack5_le_ack6 to_onnf_abbrev e)
include B
theorem f_preserves_bound (j : ℕ) : 65536 ≤ F^[j] R := le_trans B (iterated_ack5_le_ack6 (j := 0) to_onnf_abbrev)
theorem spectral_gap_data.add (h : spectral_gap_data F R j M) (k : spectral_gap_data F R j M') : spectral_gap_data F R (j + 1) (M + M') := fun a b =>
  (fast_growing_bounds_algebraic.M.sum_k_n_le_F_R (f_preserves_bound to_onnf_abbrev B j) (h a b) (k a b)).up (to_onnf_abbrev.A_j_le_F.trans_eq (Function.iterate_succ_apply' F j R).symm)
theorem spectral_gap_data.sub_2 (h : spectral_gap_data F R j M) (k : spectral_gap_data F R j M') : spectral_gap_data F R (j + 1) (M - M') := fun a b =>
  (to_onnf_abbrev.bounded_sub_F (h a b) (k a b) (f_preserves_bound to_onnf_abbrev B j)).up (Function.iterate_succ_apply' F j R).ge
variable [Fintype m] [DecidableEq m] (cd : Fintype.card m ≤ R)
omit [Fintype m] in
theorem spectral_gap_data.one_2 : spectral_gap_data F R j (1 : Matrix m m ℂ) := fun a b => by
  rw [one_apply]; split_ifs
  exacts [by simpa using fast_growing_bounds_algebraic.M.bounded_small_int (K := ℂ) (f_preserves_bound to_onnf_abbrev B j) (c := 1) le_rfl, by simpa using fast_growing_bounds_algebraic.M.bounded_small_int (K := ℂ) (f_preserves_bound to_onnf_abbrev B j) (c := 0) zero_le_one]
include cd
theorem spectral_gap_data.mul {N : Matrix m n ℂ} (h : spectral_gap_data F R j M) (k : spectral_gap_data F R j N) : spectral_gap_data F R (j + 1) (M * N) := fun a b =>
  (to_onnf_abbrev.bounded_mat_mul h k (cd.trans (iterated_ack5_le_ack6 (j := 0) to_onnf_abbrev)) (f_preserves_bound to_onnf_abbrev B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem spectral_gap_data.action_preserves_membership {E E' : Matrix m m ℂ} (h : spectral_gap_data F R j E) (e : E' * E = 1) : spectral_gap_data F R (j + 1) E' := fun a b =>
  (to_onnf_abbrev.matrix_inv h e (cd.trans (iterated_ack5_le_ack6 (j := 0) to_onnf_abbrev)) (f_preserves_bound to_onnf_abbrev B j) a b).up (Function.iterate_succ_apply' F j R).ge
theorem spectral_gap_data.det {E : Matrix m m ℂ} (h : spectral_gap_data F R j E) : vanishing_ideal_cone_geometry (F^[j + 1] R) E.det :=
  (to_onnf_abbrev.bounded_det_F h (cd.trans (iterated_ack5_le_ack6 (j := 0) to_onnf_abbrev)) (f_preserves_bound to_onnf_abbrev B j)).up (Function.iterate_succ_apply' F j R).ge
end
theorem evaluated_polynomial_bounded (to_onnf_abbrev : fast_growing_structure F) (B : fast_growing_bounds_algebraic.growth_param_conditions R) (n : D.n ≤ R) {q a : sq_matrix D.n ℂ} (h : spectral_gap_data F R 3 q) (k : spectral_gap_data F R 2 a) (t : ℂ) :
    vanishing_ideal_cone_geometry (F^[8] R) (boolean_formula D.L t q a 0) := by
  have cd : Fintype.card (Fin D.n) ≤ R := by simpa using n
  have r := (spectral_gap_data.one_2 to_onnf_abbrev B).sub_2 to_onnf_abbrev B h
  simpa [boolean_formula, ad_zero_simultaneous_diagonalization_lie] using (((((h.up to_onnf_abbrev).mul to_onnf_abbrev B cd (k.up to_onnf_abbrev)).mul to_onnf_abbrev B cd (h.up to_onnf_abbrev)).add to_onnf_abbrev B
    ((r.mul to_onnf_abbrev B cd (k.up to_onnf_abbrev)).mul to_onnf_abbrev B cd (r.up to_onnf_abbrev))).det to_onnf_abbrev B cd :)
open MvPolynomial IsLocalRing in
theorem main_result_factorization_bound_matrix_iterates (ch : N.arc_relation_property) (t1 : p_adic_multiplicativity_property_valuation_frobenius_approximation) (to_onnf_abbrev : fast_growing_structure F) (tor : fast_growing_bounds_algebraic.M.existence_x F) (nat_literal_bound : fast_growing_bounds_algebraic.M.basis_diagonalization F) (ce : fast_growing_bounds_algebraic.M.uniform_iteration_covering F) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime F) :
    fast_growing_bounds_algebraic.M.finite_covering_property_approximate_eigen_valuation (iterate_99 F) := fun D c 𝔱 M R z ⟨M0, block_matrix_type, transfer_relation_at_N⟩ => by
  classical
  have b := z.2.1
  have m : c ∈ D.X := b.1.1
  have e_base_sequence := z.1.1
  have nR : D.n ≤ R := z.1.2.1.1
  have cn : Fintype.card (Fin D.n) ≤ R := by simpa using nR
  obtain ⟨E, E', w, i, e_poly, w_of_EE_identity, e, hδ⟩ := property_transfer_3 nat_literal_bound z
  replace e_poly : spectral_gap_data F R 1 E := e_poly
  have h_matrix_inv := e_poly.action_preserves_membership to_onnf_abbrev e_base_sequence cn i
  obtain ⟨k, ε, determinant_nat_abs, f⟩ := bounded_factorial_instance i w_of_EE_identity e m
  have qq : spectral_gap_data F R 3 (D.pm c) := f ▸ spectral_gap_data.mul to_onnf_abbrev e_base_sequence (by simpa using (determinant_nat_abs.trans ((Nat.div_le_self _ 2).trans (rank_le_width _))).trans nR)
    (fun _ _ => e_poly.up to_onnf_abbrev (j' := 2) (by decide) _ _) fun _ _ => h_matrix_inv _ _
  obtain ⟨s₀, s1, s2, cancellation_mod_three⟩ := ce D c 𝔱 R z
  let J := {x // x ∈ s₀}
  let a : J → {α // ∃ d, multiplier_structure D D d α} := fun j => ⟨j.1, (s2 _ j.2).2⟩
  have semiconj_map : ∀ j, spectral_gap_data F R 1 (le_pow_base_bound (a j).1) := fun j x y => fast_growing_bounds_algebraic.M.prop_implies_succ ((s2 _ j.2).1 x y)
  have renaming_inv_apply := fun j => (semiconj_map j).action_preserves_membership to_onnf_abbrev e_base_sequence cn (norm_of_unit_mul_inv_eq_one (a j).2.choose_spec)
  have block_extract_lower_right : ∀ {S : Subring ℂ}, matrix_entries_in_subring_factorization_bound_matrix_iterates S E → matrix_entries_in_subring_factorization_bound_matrix_iterates S E' → matrix_entries_in_subring_factorization_bound_matrix_iterates S (E.submatrix id ε) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates S (E'.submatrix ε id) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => boolean_formula D.L (C 2⁻¹) ((D.pm c).map C) ((le_pow_base_bound (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = boolean_formula D.L 2⁻¹ (D.pm c) (le_pow_base_bound (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [det_expression_ring_hom]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (P := fun p v => ∀ j P, fast_growing_bounds_algebraic.M.cartan_matrix_condition (F^[j] R) P → j ≤ 99 → P p v)
    (fun p hp t V l l' s j P h k => fast_growing_bounds_algebraic.M.monotone_up_bounded_integer_matrix_constructions h (to_onnf_abbrev.max_bound_bounded_arithmetic_instances_3_2 j k) p hp t V l l' s) (fun p v hp U δ ty => ?_) le_rfl
  have T := U 1 _ (tor D c 𝔱 M R z M0 transfer_relation_at_N) (by decide)
  have U' := U 1 _ (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift cancellation_mod_three) (by decide)
  have tower_one_lower_bound : M + Fintype.card J * (Finset.univ.sup fun j => (Q j).totalDegree) < p := by
    have germ_valuation_axioms : fast_growing_bounds_algebraic.growth_param_conditions (F R) := f_preserves_bound to_onnf_abbrev e_base_sequence 1
    exact U 2 _ (fast_growing_bounds_algebraic.M.monotone_up_bounded_integer_matrix_constructions (fast_growing_bounds_algebraic.M.prime_predicate_bounded _) ((fast_growing_bounds_algebraic.gl_scaling_invariance.ad germ_valuation_axioms (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (transfer_relation_at_N.trans (to_onnf_abbrev.inverse_right_mul_eq_one R))) (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step germ_valuation_axioms (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by simpa [J] using s1))
      ((Finset.sup_le fun j _ => total_degree_bound_of_evaluated_polynomial _ _ _ _).trans (fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step (j := 0) germ_valuation_axioms (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two germ_valuation_axioms) (nR.trans (to_onnf_abbrev.inverse_right_mul_eq_one R)))))).trans to_onnf_abbrev.A_j_le_F)) (by decide)
  have matrix_int_to_zmod : ∀ {x : ℂ}, vanishing_ideal_cone_geometry (F^[2] R) x → x ∈ algebraic_conditions v := fun h => U 3 _ (fast_growing_bounds_algebraic.M.monotone_up_bounded_integer_matrix_constructions (derive_transcendence_axioms_from_chain.single_coeff_in_valuation_ring h (f_preserves_bound to_onnf_abbrev e_base_sequence 2))
    (max_le (iterated_ack5_le_ack6 to_onnf_abbrev) (Function.iterate_succ_apply' F 2 R).ge)) (by decide)
  have exp_quadratic_approx : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) E := fun x y => matrix_int_to_zmod (e_poly.up to_onnf_abbrev (by decide) x y)
  have h_exp_approx : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) E' := fun x y => matrix_int_to_zmod (h_matrix_inv x y)
  have basis_matrices : vector_entries_in_subring (algebraic_conditions v) (Complex.I • unit_conjugate c) := fun x => matrix_int_to_zmod ((to_onnf_abbrev.bounded_mul_F (fast_growing_bounds_algebraic.K.P.root_of_power_implies_root e_base_sequence 1 (by decide) (by simp)) (componentwise_membership z.2.2.1 x) e_base_sequence).up
    (iterated_ack5_le_ack6 (j := 1) to_onnf_abbrev))
  have r2 : (2 : ℂ)⁻¹ ∈ algebraic_conditions v := matrix_int_to_zmod (fast_growing_bounds_algebraic.K.P.root_of_power_implies_root (f_preserves_bound to_onnf_abbrev e_base_sequence 2) 16 le_rfl (by norm_num))
  have submonoid_element_is_nonsingular : ∀ j, (matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound (a j).1) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound (a j).1⁻¹)) ∧ v.V.valuation (boolean_formula D.L 2⁻¹ (D.pm c) (le_pow_base_bound (a j).1⁻¹) 0) = 1 := fun j =>
    ⟨⟨fun x y => matrix_int_to_zmod ((semiconj_map j).up to_onnf_abbrev (by decide) x y), fun x y => matrix_int_to_zmod (renaming_inv_apply j x y)⟩,
      U 8 _ (fast_growing_bounds_algebraic.M.finite_index_valuation_eq_one (evaluated_polynomial_bounded to_onnf_abbrev e_base_sequence nR qq (renaming_inv_apply j) _) (to_transfer_data ch m (a j).2.choose_spec).2.2.2) (by decide)⟩
  obtain ⟨eval_sum_poly_result, g_bound, integrality_conditions_main⟩ := block_extract_lower_right exp_quadratic_approx h_exp_approx
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, iterate_f_bound⟩ := conj i w_of_EE_identity e hp (exp_quadratic_approx.le constructed_subring_le_valuation_ring) (h_exp_approx.le constructed_subring_le_valuation_ring) hk fl ul
  have := Nat.le_of_dvd M0 block_matrix_type
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, norm_one_is_unit one_pos, norm_one_is_unit one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 hk
    exact iff_integral_extension_automorphism.2 ⟨hp.pos, h1, h2, h3, coprime_power_reduction hp hk c1, coprime_power_reduction hp (inv_integral_extension_automorphism hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, eqv_of_dvd block_matrix_type t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := weighted_trace (v := v) hp
  have cm : ∀ {x}, x ∈ algebraic_conditions v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, constructed_subring_le_valuation_ring h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    bilinear_form_subring_membership (cm r2) (fun _ _ => cm (integrality_conditions_main _ _)) (fun _ _ => cm ((submonoid_element_is_nonsingular j).1.2 _ _)) (matrix_entries_in_subring_factorization_bound_matrix_iterates.fin_enum_to_poly_ring (fun _ _ => cm (eval_sum_poly_result _ _)) fun x => ⟨X x, map_X ..⟩)
  have period_domain_implies_product_expansion : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (boolean_formula D.L 2⁻¹ (D.pm c) (le_pow_base_bound (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, residue_zero_iff_valuation_lt_one_etale_ring_hom, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := floor_log_theta_inverse_over_f (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (period_domain_implies_product_expansion j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (submonoid_element_is_nonsingular j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → sq_matrix D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, multiplier_structure D D d (a' o)) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound (a' o)) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, norm_one_is_unit one_pos⟩, norm_is_integral_at_p hp p.coprime_one_left (norm_one_is_unit one_pos), norm_is_integral_at_p hp p.coprime_one_left (inv_integral_extension_automorphism (norm_one_is_unit one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, inv_integral_extension_automorphism h⟩, (submonoid_element_is_nonsingular j).1.2, (hom_inverse_involutive h).symm ▸ (submonoid_element_is_nonsingular j).1.1⟩
  let u := fun {ξ} (x : vector_entries_in_subring (algebraic_conditions v) ξ) y => (⟨_, constructed_subring_le_valuation_ring (g_bound.fin_enum_to_poly_ring x y)⟩ : v.V)
  let local_chart_structure_nonvanishing_interpolation := fun β (z : Option J × _) => β ∈ complex_matrix_G.theta_submodule D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ multiplier_structure D D d η ∧ multiplier_structure D D d η' ∧ β * η = η' * δ ∧
    ∃ x : vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ complex_matrix_G.theta_submodule D p M δ, ∃ z ∈ Z, local_chart_structure_nonvanishing_interpolation β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have power_p_minus_one_in_closure := fun {ξ} (x : vector_entries_in_subring (algebraic_conditions v) ξ) => total_scale (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := g_bound.fin_enum_to_poly_ring x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, residue_zero_iff_valuation_lt_one_etale_ring_hom]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (submatrix_2 t' v.lt)
    by_cases x : vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c (1 * η'))
    · exact ⟨_, (power_p_minus_one_in_closure x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ : ∃ j, vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c ((a j).1⁻¹ * η')) := by
      obtain ⟨b, u, y⟩ := U' d η' o h'
      exact ⟨⟨b, u⟩, transfer_condition_factorization_bound_matrix_iterates ch m hp (s2 b u).2.choose_spec h' integrality_conditions_main basis_matrices (submonoid_element_is_nonsingular ⟨b, u⟩).1.1 (norm_is_integral_at_p hp o (inv_integral_extension_automorphism h')) y⟩
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (power_p_minus_one_in_closure y).2 j ((period_domain_implies_product_expansion j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ evaluated_family_in_kernel c ((a j).1⁻¹ * η') = _ from (to_transfer_data ch m (mul_integral_extension_automorphism_3 r h')).1] at n
    exact (one_mul η').symm ▸ identity_lift_in_equivalence_class ch m hp h' r integrality_conditions_main basis_matrices r2 (submonoid_element_is_nonsingular j).1.2 y n
  have B : ∀ β β' z, local_chart_structure_nonvanishing_interpolation β z → local_chart_structure_nonvanishing_interpolation β' z → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, single_dot_prod⟩ := ha z.1
    choose t t1 t2 using fun n => low_valuation_element_divisible_by_p hp (sub_mem (g_bound.fin_enum_to_poly_ring x' n) (g_bound.fin_enum_to_poly_ring x n)) ((residue_zero_iff_valuation_lt_one_etale_ring_hom (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := joint_condition_transfer ch m (mul_integral_extension_automorphism_3 r g) (mul_integral_extension_automorphism_3 r g') hk (constructed_subring_le_valuation_ring r2) iterate_f_bound (by
      rw [Matrix.mul_inv_rev, mul_integral_extension_automorphism_4]; exact ((norm_is_integral_at_p hp o (inv_integral_extension_automorphism g)).mul single_dot_prod).le constructed_subring_le_valuation_ring) (mul_integral_extension_automorphism_4 .. ▸ (r1.mul (norm_is_integral_at_p hp o' g')).le constructed_subring_le_valuation_ring)
      (fun n => constructed_subring_le_valuation_ring (x n)) (fun n => constructed_subring_le_valuation_ring (x' n)) (by
        rw [neg_add_eq_sub, ← (to_transfer_data ch m (mul_integral_extension_automorphism_3 r g)).1, ← (to_transfer_data ch m (mul_integral_extension_automorphism_3 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.fin_enum_to_poly_ring ((eval_sum_poly_result.le constructed_subring_le_valuation_ring).fin_enum_to_poly_ring t1))
    have := (((norm_is_integral_at_p hp o h).le constructed_subring_le_valuation_ring).mul this).mul ((norm_is_integral_at_p hp o' (inv_integral_extension_automorphism h')).le constructed_subring_le_valuation_ring)
    rwa [← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), left_inv_2 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, right_inv_2 h, one_mul, mul_assoc, mul_assoc,
      right_inv_2 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, local_chart_structure_nonvanishing_interpolation β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (integer_matrix_one.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos determinant_nat_abs)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, lift_to_set_member hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (equiv_trans_inner_product_convergence r.1.2.1 (equiv_symm_inner_product_convergence hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
