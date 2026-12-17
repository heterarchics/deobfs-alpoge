import Proofs.prime_predicate_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)

theorem cubic_element_pair_property {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.peirce_condition H k ∧ L.peirce_condition H k' := by
  obtain ⟨a, b⟩ := to_module_map h r
  obtain ⟨a', b'⟩ := to_module_map (conjugation_preserves_cubic e h) (swap_flag r)
  rw [conjugation_equivariance_simultaneous_diagonalization_lie_2 e] at a a'
  rw [conjugation_equivariance_simultaneous_diagonalization_lie_3 e] at b b'
  generalize hq : p_plus H = q at *
  generalize hr : p_minus H = s at *
  simp only [L.peirce_condition, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def boolean_formula {n : ℕ} (L : structure_alt_jac n) {A : Type} [CommRing A] (t : A) (q a : sq_matrix n A) (ξ : vec_2 n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem det_expression_ring_hom {n : ℕ} (L : structure_alt_jac n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (boolean_formula L t q a ξ) = boolean_formula L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : sq_matrix n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [boolean_formula, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, ad_negation_simultaneous_diagonalization_lie, map_neg]
  simp only [RingHom.mapMatrix_apply, map_ad_map]
theorem ad_quadratic_subring_membership {n : ℕ} {L : structure_alt_jac n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : vector_entries_in_subring S ξ) :
    matrix_entries_in_subring_factorization_bound_matrix_iterates S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((matrix_entries_in_subring_factorization_bound_matrix_iterates.ad x).mul (.ad x)).smul h)

variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {p d d' d'' : ℕ} {v : transcendental_witness p} {g g' δ : sq_matrix D.n ℚ} {ξ index_map_2 : vec_2 D.n ℂ}
variable (c) in
def evaluated_family_in_kernel (g : sq_matrix D.n ℚ) : vec_2 D.n ℂ := D.co c (transpose_2 g c)
theorem tuple_x (m : c ∈ D.X) : triple_nesting_nilpotent D.L (unit_conjugate c) := real_vector_in_range (connectedComponentIn_subset _ _ m)
theorem dot_product_bounded_by_one (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : adjoin_matrix D.L (unit_conjugate c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, pm_via_exponential, h_times_p_plus_identity (tuple_x m), ← pm_via_exponential, h]
theorem uniform_ball (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((eventual_algebraicity_holds D).2.2 c m).2.1 ξ h
theorem e2_product_one (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, ad_negation_simultaneous_diagonalization_lie]; exact truncated_expansion_inverse (uniform_ball m h)
theorem e2_additive_on_fixed_points (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ index_map_2 = index_map_2) : D.e2 (ξ + index_map_2) = D.e2 ξ * D.e2 index_map_2 := by
  have k := congrArg (· *ᵥ index_map_2) (adjugate_mul_smul_Leibniz (L := D.L) (unit_conjugate c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, dot_product_bounded_by_one m h, dot_product_bounded_by_one m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ index_map_2) (tuple_x m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ index_map_2 = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) ξ index_map_2
  rw [z, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at s
  have a := uniform_ball (ξ := ξ + index_map_2) m (by rw [mulVec_add, h, h'])
  have b := uniform_ball (ξ := ξ - index_map_2) m (by rw [mulVec_sub, h, h'])
  have a1 := uniform_ball m h
  have bound_iterated := uniform_ball m h'
  rw [ad_additive_adjoint_structure_constants] at a
  rw [ad_subtractive_simultaneous_diagonalization_lie] at b
  rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, ad_additive_adjoint_structure_constants]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ index_map_2 = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * bound_iterated + 4 * A * s + 2 * s * A
  exact truncated_expansion_additive s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem to_transfer_data (ch : N.arc_relation_property) (m : c ∈ D.X) (h : multiplier_structure D D d g) : D.pm c *ᵥ evaluated_family_in_kernel c g = evaluated_family_in_kernel c g ∧
    (L.peirce_condition (adjoin_matrix D.L (unit_conjugate c)) (le_pow_base_bound g⁻¹ * D.e2 (evaluated_family_in_kernel c g)) ∧ L.peirce_condition (adjoin_matrix D.L (unit_conjugate c)) (D.e2 (-evaluated_family_in_kernel c g) * le_pow_base_bound g)) ∧
    (D.pm c * le_pow_base_bound g⁻¹) *ᵥ evaluated_family_in_kernel c g = (D.pm c * le_pow_base_bound g⁻¹) *ᵥ (Complex.I • unit_conjugate c) ∧ boolean_formula D.L 2⁻¹ (D.pm c) (le_pow_base_bound g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (transpose_2 g c) (h.2.1.2 c m)
  change D.pm c *ᵥ evaluated_family_in_kernel c g = evaluated_family_in_kernel c g at a
  rw [via_exponential, linear_map_norm_smul] at b
  rw [pm_via_exponential D (transpose_2 g c), linear_map_norm_smul, (weight_and_action h).adjoin_matrix (unit_mul_inv_eq_one_sieve_and_relation_foundation h), conjugation_equivariance_simultaneous_diagonalization_lie_2 (norm_of_unit_mul_inv_eq_one h), ← pm_via_exponential] at e
  have u := (weight_and_action (inv_integral_extension_automorphism h)).up (norm_of_unit_mul_inv_eq_one h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, norm_of_unit_mul_inv_eq_one h, one_mulVec] at u
  have i : le_pow_base_bound g⁻¹ * D.e2 (evaluated_family_in_kernel c g) * (D.e2 (-evaluated_family_in_kernel c g) * le_pow_base_bound g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), e2_product_one m a, one_mul, norm_of_unit_mul_inv_eq_one h]
  have r := u.rel (tuple_x m)
  rw [show adjoin_matrix D.L ((le_pow_base_bound g⁻¹ * D.e2 (D.co c (transpose_2 g c))) *ᵥ unit_conjugate c) = _ from ((weight_and_action (inv_integral_extension_automorphism h)).mul (nilpotent_adjugate_in_group (uniform_ball m a))).adjoin_matrix i _] at r
  have k := cubic_element_pair_property (tuple_x m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ unit_conjugate c) k.1.1
    have w := dot_product_bounded_by_one m a
    rw [adjoin_matrix, smul_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie] at w
    have w' : ad D.L ℂ (evaluated_family_in_kernel c g) *ᵥ unit_conjugate c = Complex.I • evaluated_family_in_kernel c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ unit_conjugate c = 0 := by simp [pm_via_exponential, p_plus, adjoin_matrix, smul_mulVec, add_mulVec, ← mulVec_mulVec, ad_self_zero]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      ad_self_zero, smul_zero, add_zero, zero_mulVec, mulVec_add, ← pm_via_exponential] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((le_pow_base_bound g).det * ·) z
    simp only [boolean_formula, neg_zero, ad_zero_simultaneous_diagonalization_lie, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(unit_mul_inv_eq_one_sieve_and_relation_foundation h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : sq_matrix D.n ℂ} (t : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) T) (y : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) Y) (r : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) q) (h : vector_entries_in_subring (algebraic_conditions v) index_map_2)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ index_map_2) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : vector_entries_in_subring (algebraic_conditions v) ξ := by
  have i := (t.mul r).add (y.mul (matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 r))
  have u := (r_le_f_r (constructed_subring_le_valuation_ring i.det)).eq_of_not_lt n
  refine i.unique_solution_bound (unit_valuation_element_has_inverse_in_subring hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.fin_enum_to_poly_ring h
theorem identity_lift_in_equivalence_class (ch : N.arc_relation_property) (m : c ∈ D.X) (hp : p.Prime) (h : multiplier_structure D D d g) (h' : multiplier_structure D D d' g') (r : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (D.pm c))
    (i : vector_entries_in_subring (algebraic_conditions v) (Complex.I • unit_conjugate c)) (t : 2⁻¹ ∈ algebraic_conditions v) (a : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound g')) (x : vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c (g' * g)))
    (n : ¬ v.V.valuation (boolean_formula D.L 2⁻¹ (D.pm c) (le_pow_base_bound g') (evaluated_family_in_kernel c (g' * g))) < 1) : vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c g) := by
  obtain ⟨b, -, e, -⟩ := to_transfer_data ch m h
  have k := (to_transfer_data ch m (mul_integral_extension_automorphism_3 h' h)).2.1.2.1
  refine solve hp ((r.mul (ad_quadratic_subring_membership t fun i => neg_mem (x i))).mul a) ((matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 r).mul a) r i b ?_ n
  rw [← pm_via_exponential, mul_integral_extension_automorphism_4] at k
  have : D.pm c * D.e2 (-evaluated_family_in_kernel c (g' * g)) * le_pow_base_bound g' = D.pm c * D.e2 (-evaluated_family_in_kernel c (g' * g)) * le_pow_base_bound g' * le_pow_base_bound g * (D.pm c * le_pow_base_bound g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * le_pow_base_bound g⁻¹ - D.pm c * D.e2 (-evaluated_family_in_kernel c (g' * g)) * le_pow_base_bound g' * unit_mul_inv_eq_one_sieve_and_relation_foundation h
  change (D.pm c * D.e2 (-evaluated_family_in_kernel c (g' * g)) * le_pow_base_bound g') *ᵥ _ = (D.pm c * D.e2 (-evaluated_family_in_kernel c (g' * g)) * le_pow_base_bound g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem joint_condition_transfer (ch : N.arc_relation_property) (m : c ∈ D.X) {S : Subring ℂ} (h : multiplier_structure D D d g) (h' : multiplier_structure D D d' g') (u : multiplier_structure D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, matrix_entries_in_subring_factorization_bound_matrix_iterates S k → L.peirce_condition (adjoin_matrix D.L (unit_conjugate c)) k → matrix_entries_in_subring_factorization_bound_matrix_iterates S (le_pow_base_bound δ⁻¹ * k * le_pow_base_bound δ)) (a : matrix_entries_in_subring_factorization_bound_matrix_iterates S (le_pow_base_bound g⁻¹)) (a' : matrix_entries_in_subring_factorization_bound_matrix_iterates S (le_pow_base_bound g'))
    (x : vector_entries_in_subring S (evaluated_family_in_kernel c g)) (x' : vector_entries_in_subring S (evaluated_family_in_kernel c g')) (z : vector_entries_in_subring S (le_pow_base_bound δ⁻¹ *ᵥ (-evaluated_family_in_kernel c g + evaluated_family_in_kernel c g'))) : matrix_entries_in_subring_factorization_bound_matrix_iterates S (le_pow_base_bound (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := to_transfer_data ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := to_transfer_data ch m h'
  have := ((k _ (a.mul (ad_quadratic_subring_membership t x)) e).mul (ad_quadratic_subring_membership (L := D.L) t z)).mul (k _ ((ad_quadratic_subring_membership t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (le_pow_base_bound δ⁻¹ *ᵥ (-evaluated_family_in_kernel c g + evaluated_family_in_kernel c g')) = le_pow_base_bound δ⁻¹ * (D.e2 (-evaluated_family_in_kernel c g) * D.e2 (evaluated_family_in_kernel c g')) * le_pow_base_bound δ := by
    rw [← e2_additive_on_fixed_points m (by rw [mulVec_neg, b]) b', data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, (weight_and_action (inv_integral_extension_automorphism u)).ad_linear_expansion (norm_of_unit_mul_inv_eq_one u)]
    simp only [mul_add, add_mul, mul_one, norm_of_unit_mul_inv_eq_one u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (le_pow_base_bound δ), unit_mul_inv_eq_one_sieve_and_relation_foundation u, one_mul]
  change matrix_entries_in_subring_factorization_bound_matrix_iterates S (le_pow_base_bound δ⁻¹ * (le_pow_base_bound g⁻¹ * D.e2 _) * le_pow_base_bound δ * D.e2 _ * (le_pow_base_bound δ⁻¹ * (D.e2 (-evaluated_family_in_kernel c g') * le_pow_base_bound g') * le_pow_base_bound δ)) at this
  have l : ∀ {A B : sq_matrix D.n ℂ}, A * B = 1 → ∀ X : sq_matrix D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, mul_integral_extension_automorphism_4, mul_assoc, l (unit_mul_inv_eq_one_sieve_and_relation_foundation u), l (e2_product_one m b), l (e2_product_one m b')] using this

theorem split (nat_literal_bound : basis_diagonalization) (b : growth_param_conditions D c 𝔱) : ∃ (E E' : sq_matrix D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring E ∧
    matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ adjoin_matrix D.L (unit_conjugate c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : transcendental_witness p) δ, weight_decomposition_data v c 𝔱 δ → ∃ l : _ → ℂ, le_pow_base_bound δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := nat_literal_bound D c 𝔱 b
  let E : sq_matrix D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : sq_matrix D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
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
  refine ⟨E, _, w, i, q, fun a j => q.unique_solution_bound (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (algebraic_closure_Q_in_C.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, w_of_EE_identity, dg _ _ w_of_WEx_identity, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2 : matrix_entries_in_subring_factorization_bound_matrix_iterates _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (weight_and_action h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (linear_map_norm_smul δ _).symm.trans (congrArg unit_conjugate ((coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [ad_smul_linear_bilinear_symplectic_bounds]; exact w_of_WEx_identity i) (h' i)⟩
section
variable {E E' : sq_matrix D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (w_of_EE_identity : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : adjoin_matrix D.L (unit_conjugate c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i w_of_EE_identity e
theorem bounded_factorial_instance (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ good_dim D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [pm_via_exponential, e, conjugation_equivariance_simultaneous_diagonalization_lie_2 i, p_plus, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases w_of_EE_identity s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.compatible_tau_lie ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  have r : (D.pm c).rank ≤ good_dim D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => lie_algebra_galois_descent.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (slice_finrank_eq_dim (n c m))).trans
      ((maximizer_dominates (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : sq_matrix D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E) (a' : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E') (h : multiplier_structure D D d δ) {l : _ → ℂ}
    (f : le_pow_base_bound δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) • le_pow_base_bound δ) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) • le_pow_base_bound δ⁻¹) ∧
      ∀ k, matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring k → L.peirce_condition H k → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound δ⁻¹ * k * le_pow_base_bound δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    mem_of_valuation_le_one_2 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : le_pow_base_bound δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (norm_of_unit_mul_inv_eq_one h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := w_of_EE_identity x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := w_of_EE_identity x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, conjugated_predicate_equivalence i (mul_eq_one_comm.1 i), L.peirce_condition, p_plus, p_minus, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show le_pow_base_bound δ⁻¹ * k * le_pow_base_bound δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases w_of_EE_identity x with r | r | r <;> rcases w_of_EE_identity y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem bilinear_form_subring_membership {n : ℕ} {L : structure_alt_jac n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : matrix_entries_in_subring_factorization_bound_matrix_iterates S q) (b : matrix_entries_in_subring_factorization_bound_matrix_iterates S a)
    (x : vector_entries_in_subring S ξ) : boolean_formula L t q a ξ ∈ S :=
  ((((r.mul (ad_quadratic_subring_membership h fun i => neg_mem (x i))).mul b).mul r).add (((matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 r).mul b).mul (matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 r))).det
theorem div_nat_map (ch : N.arc_relation_property) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → sq_matrix D.n ℚ} (ha : ∀ j, ∃ d, multiplier_structure D D d (a j))
    {t : J → ℚ} (h : multiplier_structure D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (D.pm c)) (i : vector_entries_in_subring (algebraic_conditions v) (Complex.I • unit_conjugate c)) (submonoid_element_is_nonsingular : ∀ j, matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound (a j)))
    (t_is_divisible_by_p : matrix_entries_in_subring_factorization_bound_matrix_iterates (algebraic_conditions v) (le_pow_base_bound g⁻¹)) : ∃ j, vector_entries_in_subring (algebraic_conditions v) (evaluated_family_in_kernel c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := det_linear_matrix_expansion (D.pm c * le_pow_base_bound g⁻¹) (D.pm c) ((1 - D.pm c) * le_pow_base_bound g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => submatrix_2 (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := to_transfer_data ch m (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism hj) h)
    rw [Matrix.mul_inv_rev, hom_inverse_involutive hj, mul_integral_extension_automorphism_4, ← mul_assoc] at e
    exact solve hp ((r.mul t_is_divisible_by_p).mul (submonoid_element_is_nonsingular j)) (((matrix_entries_in_subring_factorization_bound_matrix_iterates.one_2.sub_2 r).mul t_is_divisible_by_p).mul (submonoid_element_is_nonsingular j)) r i b e o⟩ :
      v.V.valuation (D.pm c * le_pow_base_bound g⁻¹ * le_pow_base_bound (a j) * D.pm c + (1 - D.pm c) * le_pow_base_bound g⁻¹ * le_pow_base_bound (a j) * (1 - D.pm c)).det < 1)
  have o := k (le_pow_base_bound g)
  rw [mul_assoc _ _ (le_pow_base_bound g), mul_assoc _ _ (le_pow_base_bound g), norm_of_unit_mul_inv_eq_one h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (idempotent_elements m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem instance_factorization_bound_matrix_iterates : main_hypothesis_chain_valuation_integral_closure_convergence := fun ch tor nat_literal_bound t1 D c 𝔱 M b M0 block_matrix_type => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, e_poly, h_matrix_inv, w_of_EE_identity, e, hδ⟩ := split nat_literal_bound b
  obtain ⟨k, ε, determinant_nat_abs, f⟩ := bounded_factorial_instance i w_of_EE_identity e m
  obtain ⟨J, _, a, Λ, matrix_map_subtype⟩ := diophantine_union fun (y : {α // ∃ d, multiplier_structure D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have block_extract_lower_right : ∀ {S : Subring ℂ}, matrix_entries_in_subring_factorization_bound_matrix_iterates S E → matrix_entries_in_subring_factorization_bound_matrix_iterates S E' → matrix_entries_in_subring_factorization_bound_matrix_iterates S (E.submatrix id ε) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates S (E'.submatrix ε id) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ matrix_entries_in_subring_factorization_bound_matrix_iterates.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => boolean_formula D.L (C 2⁻¹) ((D.pm c).map C) ((le_pow_base_bound (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = boolean_formula D.L 2⁻¹ (D.pm c) (le_pow_base_bound (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [det_expression_ring_hom]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have pm_identity : (2 : ℂ)⁻¹ ∈ algebraic_closure_Q_in_C := algebraic_closure_Q_in_C.inv_mem (natCast_mem _ 2)
  have mod_p_ring_hom : matrix_entries_in_subring_factorization_bound_matrix_iterates algebraic_closure_Q_in_C.toSubalgebra.toSubring (transpose_relation D.L ℂ) := fun _ _ => intCast_mem _ _
  have to_rat_alg_hom : vector_entries_in_subring algebraic_closure_Q_in_C.toSubalgebra.toSubring (Complex.I • unit_conjugate c) := mod_p_ring_hom.unique_solution_bound (algebraic_closure_Q_in_C.inv_mem mod_p_ring_hom.det) (inv_mul_cancel₀ (M_nonsingular D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), ad_trace_bilinear_form, ad_smul_linear_bilinear_symplectic_bounds, ← adjoin_matrix, e]
    refine sum_mem fun y _ => (matrix_entries_in_subring_factorization_bound_matrix_iterates.ad fun z => ?_).mul ((e_poly.mul fun s t => ?_).mul h_matrix_inv) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj (tor D c 𝔱 M b M0) (prime_predicate_bounded (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (isUnit'_conj (isUnit'_conj (isUnit'_conj (matrix_subring_membership_preserved e_poly) (matrix_subring_membership_preserved h_matrix_inv)) (isUnit'_conj (finite_index_pi fun x => single_coeff_in_valuation_ring (mem_algebraicClosure_iff.1 (to_rat_alg_hom x)))
      (isUnit'_conj (single_coeff_in_valuation_ring (mem_algebraicClosure_iff.1 pm_identity)) (matrix_subring_membership_preserved (rational_matrix_maps_to_subring Λ))))) (finite_index_pi fun j => isUnit'_conj (isUnit'_conj (matrix_subring_membership_preserved (rational_matrix_maps_to_subring (a j).1))
        (matrix_subring_membership_preserved (rational_matrix_maps_to_subring (a j).1⁻¹))) (algebraic_nonzero_unit_valuation (mem_algebraicClosure_iff.1 (bilinear_form_subring_membership pm_identity (block_extract_lower_right e_poly h_matrix_inv).2.2 (rational_matrix_maps_to_subring _) fun _ => zero_mem _))
          (to_transfer_data ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, tower_one_lower_bound⟩, ⟨⟨exp_quadratic_approx, h_exp_approx⟩, basis_matrices, r2, h_residue_bound⟩, submonoid_element_is_nonsingular⟩ δ ty => ?_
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
    obtain ⟨j, y⟩ := div_nat_map ch m hp (fun j => (a j).2) h' (fun f => (congrFun (matrix_map_subtype ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => constructed_subring_le_valuation_ring (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (h_residue_bound j f) (prod_mem fun _ _ => norm_is_integral_at_p hp o h' _ _))) integrality_conditions_main basis_matrices (fun j => (submonoid_element_is_nonsingular j).1.1) (norm_is_integral_at_p hp o (inv_integral_extension_automorphism h'))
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
