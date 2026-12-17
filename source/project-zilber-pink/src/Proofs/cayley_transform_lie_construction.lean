import Proofs.eigenbasis_weight_decomposition
import Proofs.automorphic_forms_approximation
import Proofs.distinguished_set_properties
import Proofs.adjoint_map_lie_properties
import Proofs.rational_span_characterization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.cayley_transform_lie_construction
open Matrix Set almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
variable {D : data_bundle_almost_complex_lattice_automorphic} {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {y : vec_2 D.n ℝ} {f : T.R} {j : ℕ}

theorem hom_identity_action (y : vec_2 D.n ℝ) : matrix_degree_bounded.transpose_2 (1 : sq_matrix D.n ℚ) y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem evaluation_of_section (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : D.smooth_decay_condition fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.cocycle_ray_open f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.theta_specialization M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem digit_weighted_with_piecewise_gamma (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem pr_maps_to_D_X (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem projection_smul_invariant (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem decomposition_via_projection_section (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (pr_maps_to_D_X o x)).1
theorem section_value_nonzero (m : T.main_structure_graded_algebra_evaluation_complex) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.derivative_injectivity x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : vec_2 D.n R}
variable (D) in
def permutation_coding_structure (x : vec_2 D.n R) : sq_matrix D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def saturation_set (R : Type) [Field R] : Set (vec_2 D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem cayley_invertible_neg (h : x ∈ saturation_set D R) : -x ∈ saturation_set D R := by
  rwa [saturation_set, mem_setOf, ad_negation_simultaneous_diagonalization_lie, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem cayley_inverse_commute (h : x ∈ saturation_set D R) {w : sq_matrix D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem cayley_transform_inverse_of_neg (h : x ∈ saturation_set D R) : permutation_coding_structure D x * permutation_coding_structure D (-x) = 1 := by
  rw [permutation_coding_structure, permutation_coding_structure, ad_negation_simultaneous_diagonalization_lie, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem inverse_implies_property {𝔱} (ρ : triangular_group_structure D 𝔱) (φ : R →+* ℂ) (h : x ∈ saturation_set D R) : L.parabolic_automorphism_structure D.L (permutation_coding_structure D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, permutation_coding_structure D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [permutation_coding_structure, (cayley_inverse_commute h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := fixed_weight_structure.jacobi_identity_triple (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [transcendence_degree.ad_L_mul_map_ring_hom] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, ad_subtractive_simultaneous_diagonalization_lie, mulVec_add, mulVec_sub, z, twisted_discriminant (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, permutation_coding_structure, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem cayley_rational_real_compat {x : vec_2 D.n ℚ} (h : int_to_rat_coe x ∈ saturation_set D ℝ) : x ∈ saturation_set D ℚ ∧ map_to_real_x (permutation_coding_structure D x) = permutation_coding_structure D (int_to_rat_coe x) := by
  have a : 1 - ad D.L ℝ (int_to_rat_coe x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, ad_real_commutes_with_coe]; rfl
  have b : 1 + ad D.L ℝ (int_to_rat_coe x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, ad_real_commutes_with_coe]; rfl
  have c : x ∈ saturation_set D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [permutation_coding_structure, permutation_coding_structure, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem continuous_ad_D_L_R : Continuous (ad D.L ℝ) := (transcendence_degree.ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
theorem cayley_transform_continuous_at_cayley_transform_exponential (y : vec_2 D.n ℝ) : ContinuousOn (fun x => permutation_coding_structure D x *ᵥ y) (saturation_set D ℝ) := by
  simp only [permutation_coding_structure, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub continuous_ad_D_L_R).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub continuous_ad_D_L_R).matrix_adjugate.matrix_mul (continuous_const.add continuous_ad_D_L_R)).matrix_mulVec
      continuous_const).continuousOn
theorem eigenvector_triviality : (0 : vec_2 D.n ℝ) ∈ connectedComponentIn (saturation_set D ℝ) 0 := mem_connectedComponentIn (by simp [saturation_set, ad_zero_simultaneous_diagonalization_lie])
theorem cayley_preserves_X {𝔱} (ρ : triangular_group_structure D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (saturation_set D ℝ) 0) : permutation_coding_structure D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (saturation_set D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((cayley_transform_continuous_at_cayley_transform_exponential y).mono s)).subset_connectedComponentIn
    (F := special_mu_set D.L) ⟨0, eigenvector_triviality, by simp [permutation_coding_structure, ad_zero_simultaneous_diagonalization_lie]⟩ (image_subset_iff.2 fun x b => parabolic_automorphism_structure.special_mu_set (inverse_implies_property ρ Complex.ofRealHom (s b)) (cayley_transform_inverse_of_neg (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem neg_in_cayley_component {x} (a : x ∈ connectedComponentIn (saturation_set D ℝ) 0) : -x ∈ connectedComponentIn (saturation_set D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := saturation_set D ℝ)
    ⟨0, eigenvector_triviality, neg_zero⟩ (image_subset_iff.2 fun _ b => cayley_invertible_neg (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem cayley_transform_decomposition_cayley_transform_lie_construction {𝔱} (ρ : triangular_group_structure D 𝔱) {x} (a : int_to_rat_coe x ∈ connectedComponentIn (saturation_set D ℝ) 0) : ∃ d, matrix_degree_bounded.multiplier_structure D D d (permutation_coding_structure D x) := by
  have s := connectedComponentIn_subset (saturation_set D ℝ) 0
  have h : ∀ x, int_to_rat_coe x ∈ connectedComponentIn (saturation_set D ℝ) 0 → D.Hom D (permutation_coding_structure D x) := fun x a =>
    ⟨inverse_implies_property ρ (Rat.castHom ℂ) (cayley_rational_real_compat (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (cayley_rational_real_compat (s a)).2).mpr (cayley_preserves_X ρ b a)⟩
  have i := cayley_transform_inverse_of_neg (cayley_rational_real_compat (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (permutation_coding_structure D x q.1 q.2).den * (permutation_coding_structure D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (neg_in_cayley_component a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (permutation_coding_structure D x q.1 q.2).den * (permutation_coding_structure D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem main_lie_theorem (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hc : Lie.main_structural_properties) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) : commutation_vanishing := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 block_matrix_type is => by
  have y0_in_domain_X := b.1.1
  have mt : D.minimal_sub_object D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.deriv_coefficient_vanishing
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [hom_identity_action, (o.sc _ y0_in_domain_X).1] at v
  obtain ⟨k, kappa_injective : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 block_matrix_type).1.model.ne _ y0_in_domain_X)
  have p := (projection_smul_invariant o (Units.mk0 _ (mul_ne_zero (section_value_nonzero m v) (pow_ne_zero (a + 1) kappa_injective)))⁻¹ _).trans (o.sc _ y0_in_domain_X).1
  refine ⟨_, p, fun i => ?_, fun d f relation_monotone_zero_level h => by_contra fun f_i_nonzero => ?_⟩
  · refine (congrArg (· ∈ algebraic_closure_Q_in_C) ?_).mp (prod_mem (t := Finset.univ) fun j _ => transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field a2 field_special_element_in_closure combined_symplectic_specialization_result C M0 block_matrix_type
      ⟨y0_in_domain_X, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := section_value_nonzero m v
    rw [digit_weighted_with_piecewise_gamma (m.integer_matrix_one i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have block_extract_lower_right := connectedComponentIn_subset (saturation_set D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (permutation_coding_structure D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (saturation_set D ℝ) 0 ∩ range int_to_rat_coe) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (cayley_transform_decomposition_cayley_transform_lie_construction ρ u)
    have c : Commute (ad D.L ℚ w) (matrix_degree_bounded.map_int_to_rat ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.exists_commute.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (cayley_inverse_commute (cayley_rational_real_compat (block_extract_lower_right u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := decomposition_via_projection_section o (g • x)
    rw [t, digit_weighted_with_piecewise_gamma relation_monotone_zero_level, o.eqv, p, q, show matrix_degree_bounded.transpose_2 (permutation_coding_structure D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (cayley_rational_real_compat (block_extract_lower_right u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (evaluation_of_section o relation_monotone_zero_level)).1).comp ((cayley_transform_continuous_at_cayley_transform_exponential _).mono block_extract_lower_right) fun u => cayley_preserves_X ρ y0_in_domain_X) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range int_to_rat_coe) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := saturation_set D ℝ)
      (isOpen_ne_fun ((continuous_const.sub continuous_ad_D_L_R).matrix_det.mul (continuous_const.add continuous_ad_D_L_R).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton f_i_nonzero)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := decomposition_via_projection_section o x
  obtain ⟨u, u1, double_submodule_via_product⟩ := h1.surjOn (pr_maps_to_D_X o x)
  show T.ev x f = 0
  rw [t, digit_weighted_with_piecewise_gamma relation_monotone_zero_level, ← double_submodule_via_product]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [ad_zero_simultaneous_diagonalization_lie, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end almost_complex_lattice_automorphic.derivations_valuations_frobenius.cayley_transform_lie_construction
