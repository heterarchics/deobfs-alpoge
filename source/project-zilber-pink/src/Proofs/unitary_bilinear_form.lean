import Proofs.descent_approximation
import Proofs.matrix_spectrum_eigenspace
import Proofs.cayley_diagonalization_lie
import Proofs.exp_conjugation_automorphism
import Proofs.equivariant_homomorphism
import Proofs.continuity_lie_algebra_maps
import Proofs.integral_unit_mod_three

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.problem_valid
open Matrix Complex almost_complex_lattice_automorphic.L
open NormedSpace (exp)
open W (height_growth_structure over_morphism_component_properties)
open matrix_determinant_diophantine_approximation (gl_n_over_l coercion_difference evaluation_norm_bound)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open scoped ComplexOrder

section
variable {n : ℕ} {L : structure_alt_jac n} {y : vec_2 n ℝ} {g : sq_matrix n ℝ}
theorem inverse_det_in_subring {R : Type} [CommRing R] {g g' : sq_matrix n R} (h : parabolic_automorphism_structure L g) (e : g * g' = 1) (u v : vec_2 n R) :
    (g *ᵥ u) ⬝ᵥ transpose_relation L R *ᵥ g *ᵥ v = u ⬝ᵥ transpose_relation L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.transpose_relation e]
abbrev cast_to_complex : sq_matrix n ℝ →+* sq_matrix n ℂ := ofRealHom.mapMatrix
theorem complex_lift_injective : Function.Injective (cast_to_complex (n := n)) := Matrix.map_injective ofReal_injective
theorem conjugate_transpose_of_real_matrix_matrix_spectrum_and_exponential_map (A : sq_matrix n ℝ) : (cast_to_complex A)ᴴ = cast_to_complex Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem star_of_real_matrix_is_self (A : sq_matrix n ℝ) : (cast_to_complex A).map (starRingEnd ℂ) = cast_to_complex A := Matrix.ext fun _ _ => conj_ofReal _
theorem star_mul_vec_commute (A : sq_matrix n ℂ) (v : vec_2 n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem ad_map_star (x : vec_2 n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem exp_action_on_X {x : vec_2 n ℂ} (h : star x = x) : ∃ a, x = unit_conjugate a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem exp_ad_commutes_with_embedding (a : vec_2 n ℝ) : cast_to_complex (exp (ad L ℝ a)) = exp (ad L ℂ (unit_conjugate a)) := by
  rw [ad_complex_lifts_real]; exact exp_commutes_with_ring_homomorphism ofRealHom continuous_ofReal _
theorem of_real_implies_complex (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (cast_to_complex g) := fun x => by
  have e : ∀ a, cast_to_complex g * ad L ℂ (unit_conjugate a) = ad L ℂ (cast_to_complex g *ᵥ unit_conjugate a) * cast_to_complex g := fun a => by
    rw [show cast_to_complex g *ᵥ unit_conjugate a = _ from (mat_vec_mul_commutes_real_embedding g a).symm, ad_complex_lifts_real, ad_complex_lifts_real]
    exact (map_mul cast_to_complex _ _).symm.trans ((congrArg cast_to_complex (h a)).trans (map_mul cast_to_complex _ _))
  have : x = unit_conjugate (fun i => (x i).re) + I • unit_conjugate fun i => (x i).im := funext fun i => by simp [unit_conjugate, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem conj_mul_star_mul_commute (h : parabolic_automorphism_structure L g) (a b : vec_2 n ℂ) : cast_to_complex g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (cast_to_complex g *ᵥ star a) *ᵥ cast_to_complex g *ᵥ star b := by
  rw [star_mul_vec_commute, ad_map_star, (of_real_implies_complex h).commutator_x]
theorem galois_action_involutive (e : g * g = 1) (v : vec_2 n ℂ) : cast_to_complex g *ᵥ star (cast_to_complex g *ᵥ star v) = v := by
  rw [star_mul_vec_commute, star_of_real_matrix_is_self, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem unitary_commutes_with_exp_fixed (h : parabolic_automorphism_structure L g) {w : vec_2 n ℂ} (e : cast_to_complex g *ᵥ star w = w) :
    cast_to_complex g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * cast_to_complex g := by
  rw [exp_commutes_with_ring_homomorphism _ continuous_conj, ad_map_star]
  exact intertwining_exp (by rw [of_real_implies_complex h, e])
variable (h : y ∈ special_mu_set L)
include h
theorem good_pair_c_positive : (cast_to_complex (neg_j_times_tau L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := q_selfadjoint_factorization (posDef_simultaneous_diagonalization_lie h) (T := 1) (by simp)
  rw [q, map_mul, ← conjugate_transpose_of_real_matrix_matrix_spectrum_and_exponential_map]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map cast_to_complex))
theorem shift_deriv {c : sq_matrix n ℂ} (a : parabolic_automorphism_structure L c) (d : cyclic_vector_property_cartan_subalgebra_spectral c) {ψ : ℂ → ℂ} (p : ∀ a ∈ set_indicator_representation c, ∀ b ∈ set_indicator_representation c, ψ (a * b) = ψ a + ψ b) (m : parabolic_automorphism_structure L g)
    (e : g * g = 1) (t : ∀ a ∈ set_indicator_representation c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ cast_to_complex g *ᵥ star v = b • cast_to_complex g *ᵥ star v) :
    ∃ Z, cast_to_complex g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := A_factorial_bound c ψ
  obtain ⟨Z, rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, ad_additive_adjoint_structure_constants])
    (fun u v => by rw [ad_additive_adjoint_structure_constants]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.commutator_x, ex, ev, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, ad_L_injective_char_zero h (mulVec_injective (funext fun v => ?_)), fun s v ev => exp_eigenvector_central_idempotent_decomposition (q s v ev)⟩
  rw [← galois_action_involutive e v, ← conj_mul_star_mul_commute m]
  refine d (fun v => cast_to_complex g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ cast_to_complex g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := t s hs
  rw [q _ _ ev, q _ _ (k_leq_R_bound v ev), bound_iterated, star_smul, mulVec_smul]
theorem real_form_of_complex_exponential {Z₀ : vec_2 n ℂ} (t : cast_to_complex (left_mult_conjugation L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ unit_conjugate y = unit_conjugate y) :
    ∃ x, exp (ad L ℂ Z₀) = cast_to_complex (exp (ad L ℝ x)) := by
  have m := left_mult_matrix_is_invertible h.1
  have H : ∀ Z, cast_to_complex (left_mult_conjugation L y) *ᵥ star Z = Z → star Z ⬝ᵥ cast_to_complex (neg_j_times_tau L y) *ᵥ Z = -(Z ⬝ᵥ transpose_relation L ℂ *ᵥ Z) := fun Z e => by
    rw [neg_j_times_tau, ← commutes_simultaneous_diagonalization_lie h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show cast_to_complex (left_mult_conjugation L y)ᵀ = (cast_to_complex (left_mult_conjugation L y))ᵀ from rfl, vecMul_transpose, e, complex_set_is_real_embedding]
    rfl
  obtain ⟨Z, ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩, basis_product⟩ := (posdef_bounded_closed_is_compact (good_pair_c_positive h) (-(Z₀ ⬝ᵥ transpose_relation L ℂ *ᵥ Z₀)).re (S := {Z | cast_to_complex (left_mult_conjugation L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ transpose_relation L ℂ *ᵥ Z = Z₀ ⬝ᵥ transpose_relation L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (matrix_exp_continuous.comp (ad_linear_map_simultaneous_diagonalization_lie L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (unit_conjugate y ⬝ᵥ transpose_relation L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ unit_conjugate y := ⟨_, rfl⟩
  have w_of_EE_identity : cast_to_complex (left_mult_conjugation L y) *ᵥ star w = w := by
    rw [hw, conj_mul_star_mul_commute m, integer_matrix_one, show star (unit_conjugate y) = unit_conjugate y from funext fun _ => conj_ofReal _,
      show cast_to_complex _ *ᵥ unit_conjugate y = _ from (mat_vec_mul_commutes_real_embedding _ y).symm, left_inverse_on_vector]
  have w_of_WEx_identity : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (exp_conjugation_formula Z).commutator_x, exp_eigenvector_central_idempotent_decomposition (a := 0) (by rw [ad_self_zero, zero_smul]), total_scale, f, Complex.exp_zero, one_smul]
  have := fixed_point_iff_commute_lift (ad L ℂ w) 0 1 ⟨⟨fun M => (unit_conjugate y ⬝ᵥ transpose_relation L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← ad_smul_linear_bilinear_symplectic_bounds]
    have i := exp_delta_mul_exp_neg_delta (ad L ℂ ((s : ℂ) • w))
    have a := exp_conjugation_formula (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (unit_conjugate y ⬝ᵥ transpose_relation L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (basis_product ⟨?_, ?_, (inverse_det_in_subring a i _ _).trans power_p_minus_one_in_closure⟩)
    · rw [star_mul_vec_commute, mulVec_mulVec, unitary_commutes_with_exp_fixed m (by rw [star_smul, mulVec_smul, w_of_EE_identity]; simp), ← mulVec_mulVec, integer_matrix_one]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← intertwining_exp (a Z), ← intertwining_exp (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [exp_conjugation_formula Z, mulVec_smul, w_of_WEx_identity]), mul_assoc, i, mul_one, total_scale]
  have w_is_grade_zero : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((good_pair_c_positive h).dotProduct_mulVec_pos o)).1
    change (unit_conjugate y ⬝ᵥ transpose_relation L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, ← ad_skew_orthogonality, ← hw] at this
    rw [H w w_of_EE_identity, neg_re, this] at p
    simp at p
  have four_vector_interleave : cast_to_complex (left_mult_conjugation L y) *ᵥ Z = Z := by
    have : cast_to_complex (ad L ℝ y) *ᵥ Z = 0 := by rw [show cast_to_complex _ = _ from (ad_complex_lifts_real y).symm, ad_antisymmetric_simultaneous_diagonalization_lie, ← hw, w_is_grade_zero, neg_zero]
    simp only [left_mult_conjugation, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := exp_action_on_X (x := Z) (by have := galois_action_involutive (left_mult_involution h.1) (star Z); rwa [star_star, four_vector_interleave, integer_matrix_one, eq_comm] at this)
  exact ⟨x, total_scale.symm.trans (exp_ad_commutes_with_embedding x).symm⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} (gp : gl_n_over_l) {x x' : vec_2 D.n ℝ} {g : sq_matrix D.n ℝ}
theorem scaled_y0 (h : x ∈ D.X) : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem quadratic_form_equals_bilinear (x v : vec_2 D.n ℝ) : evaluation_norm_bound D x v = -(v ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem quadratic_form_definite (h : x ∈ D.X) {v : vec_2 D.n ℝ} (l : evaluation_norm_bound D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((posDef_simultaneous_diagonalization_lie (scaled_y0 h)).dotProduct_mulVec_pos o).not_ge l
theorem positive_component_mul {g' : sq_matrix D.n ℝ} (a : uniformly_expressible_family D g) (b : uniformly_expressible_family D g') : uniformly_expressible_family D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, parabolic_automorphism_structure.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem exp_conjugation_fixes_x (h : x ∈ D.X) {v : vec_2 D.n ℝ} (p : v ∈ D.pp x) : left_mult_conjugation D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, intertwining_exp (((ad_y_in_range (scaled_y0 h) w).mono_order (scaled_y0 h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, left_inverse_on_vector]
include gp
theorem exp_ad_x_in_positive_component (h : x ∈ D.X) : uniformly_expressible_family D (left_mult_conjugation D.L x) := ⟨⟨isUnit_det_of_right_inverse (left_mult_involution (scaled_y0 h).1), left_mult_matrix_is_invertible (scaled_y0 h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [exp_conjugation_fixes_x h p, ← ad_negation_simultaneous_diagonalization_lie]; exact exp_ad_preserves_set _ h⟩
theorem span_implies (h : x ∈ D.X) (h' : x' ∈ D.X) (e : left_mult_conjugation D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, unit_factor_two ((u _ (exp_ad_x_in_positive_component gp h) e left_inverse_on_vector).symm.trans (ad_y_in_range (scaled_y0 h) w)), ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    evaluation_norm_bound D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_additive_adjoint_structure_constants, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [quadratic_form_equals_bilinear, exp_conjugation_fixes_x h (Submodule.smul_mem _ _ p), ← inverse_det_in_subring (exp_conjugation_formula ((2⁻¹ : ℝ) • v)) (exp_delta_mul_exp_neg_delta _), ← e, mulVec_mulVec x, exp_delta_mul_exp_neg_delta,
    one_mulVec, dot_product_symmetry]
theorem inst_mem_setOf (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ transpose_relation D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := inverse_det_in_subring (exp_conjugation_formula (L := D.L) v) (exp_delta_mul_exp_neg_delta _)
  have matrix_right_inverse := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := exp_ad_preserves_set v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have matrix_left_inverse := k m m
  have unit_shift_lemma := inverse_det_in_subring (left_mult_matrix_is_invertible (scaled_y0 h).1) (left_mult_involution (scaled_y0 h).1) m m
  rw [← e] at matrix_left_inverse
  rw [quadratic_form_equals_bilinear] at q
  have := span_implies gp h hm (sub_eq_zero.1 (quadratic_form_definite h (by
    simp only [quadratic_form_equals_bilinear, mulVec_sub, sub_dotProduct, dotProduct_sub, trace_norm_weight (scaled_y0 h)] at l ⊢
    linarith [dot_product_symmetry (L := D.L) x x', dot_product_symmetry (L := D.L) m (left_mult_conjugation D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem p_adic_norm_formula {P : Set (sq_matrix D.n ℝ)} (cl : IsClosed P) (matrix_conjugate : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : uniformly_expressible_family D g) (inverse_map_roundtrip : uniformly_expressible_family D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', uniformly_expressible_family D c ∧ c * c' = 1 ∧ (c ∈ height_growth_structure D → g ∈ height_growth_structure D) ∧
      c * (left_mult_conjugation D.L D.y₀ * c' * left_mult_conjugation D.L D.y₀) = left_mult_conjugation D.L D.y₀ * c' * left_mult_conjugation D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, eta2_over_eta3_cubed, -, analytic_zeta_polynomial_dependence_result⟩ := gp D
  obtain ⟨analytic_zeta_polynomial_dependence_result, -, integer_null_vector_existence_result, -⟩ := analytic_zeta_polynomial_dependence_result _ h
  obtain ⟨v, -, q, -⟩ := integer_null_vector_existence_result _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have kappa_injective : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, exp_delta_mul_exp_neg_delta, one_mul]
  have matrix_right_inverse : uniformly_expressible_family D k := hk ▸ positive_component_mul (ad_negation_simultaneous_diagonalization_lie (L := D.L) v ▸ exp_ad_preserves_data_structure D _) a
  have matrix_left_inverse : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec]
  let l : sq_matrix D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ transpose_relation D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have int_to_rat_coe : Continuous (coercion_difference D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (annihilator_is_zero (posDef_simultaneous_diagonalization_lie D.mem) (l g) (S := {u | evaluation_norm_bound D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image int_to_rat_coe.continuousOn
  obtain ⟨R', hR'⟩ := (analytic_zeta_polynomial_dependence_result R).bddAbove_image (f := fun u => coercion_difference D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (int_to_rat_coe.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have h_in_closure_2 : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, cancellation_mod_three⟩, basis_product⟩ := ((analytic_zeta_polynomial_dependence_result R').of_isClosed_subset (t := {s | s ∈ height_growth_structure D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le h_in_closure_2 continuous_const))) fun s ⟨s1, _, cancellation_mod_three⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((eta2_over_eta3_cubed s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at cancellation_mod_three
      rw [← mulVec_mulVec D.y₀ s, matrix_left_inverse, ← q] at cancellation_mod_three
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, cancellation_mod_three, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, kappa_injective.symm ▸ m, kappa_injective.symm ▸ le_rfl⟩ h_in_closure_2.continuousOn
  obtain ⟨r1, r2, -⟩ := eta2_over_eta3_cubed s s1
  have c1 := positive_component_mul r1 matrix_right_inverse
  have c2 := positive_component_mul (positive_component_mul inverse_map_roundtrip (exp_ad_preserves_data_structure D v)) (eta2_over_eta3_cubed _ r2).1
  have abs_le_one_cases : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, kappa_injective, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, abs_le_one_cases, fun o => ?_, ?_⟩
  · rw [← kappa_injective, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (eta2_over_eta3_cubed _ (g2 v)).2.2 _ ((eta2_over_eta3_cubed _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => fixed_point_iff_commute_lift _ _ _ l fun t => by
    rw [smul_neg, ← ad_smul_linear_bilinear_symplectic_bounds]
    have p := matrix_conjugate _ s2 _ _ (exp_delta_mul_exp_neg_delta (ad D.L ℝ (t • w)))
    rw [← ad_negation_simultaneous_diagonalization_lie, mul_assoc, mul_assoc, intertwining_exp (matrix_right_inverse.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => basis_product ⟨(eta2_over_eta3_cubed _ ((eta2_over_eta3_cubed _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) cancellation_mod_three.trans
  clear * - cr c1 c2 abs_le_one_cases gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := exp_ad_x_in_positive_component gp h
  have t2 := left_mult_involution D.mem.1
  have main_result_step_three := mul_eq_one_comm.1 abs_le_one_cases
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ transpose_relation D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := inverse_det_in_subring c1.1.2 abs_le_one_cases (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := ad_skew_orthogonality (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', abs_le_one_cases, one_mulVec, dot_product_symmetry (c' *ᵥ _)] at e1
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, mulVec_add (transpose_relation _ _), dotProduct_add, ad_skew_orthogonality w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have integer_matrix_one : left_mult_conjugation D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [left_mult_conjugation, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have total_scale := inst_mem_setOf gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ evaluation_norm_bound D D.y₀ (c *ᵥ D.y₀ - left_mult_conjugation D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (posDef_simultaneous_diagonalization_lie D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at integer_matrix_one
    rwa [quadratic_form_equals_bilinear, mulVec_sub (left_mult_conjugation _ _), trace_norm_weight D.mem, sub_eq_sub_iff_add_eq_add.2 integer_matrix_one, neg_nonneg] at e)
  have power_p_minus_one_in_closure := congrArg (left_mult_conjugation D.L) total_scale
  rw [parabolic_automorphism_structure.left_mult_conjugation c1.1.2 abs_le_one_cases, parabolic_automorphism_structure.left_mult_conjugation t1.1.2 t2, parabolic_automorphism_structure.left_mult_conjugation c2.1.2 main_result_step_three] at power_p_minus_one_in_closure
  linear_combination (norm := noncomm_ring) power_p_minus_one_in_closure * left_mult_conjugation D.L D.y₀ + left_mult_conjugation D.L D.y₀ * c' * left_mult_conjugation D.L D.y₀ * c * t2

theorem torsion_subgroup_trivial (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (sq_matrix D.n ℝ)} (cl : IsClosed P)
    (matrix_conjugate : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ set_indicator_representation (cast_to_complex c), ∃ u ∈ T, ↑u = a) (a : uniformly_expressible_family D g)
    (inverse_map_roundtrip : uniformly_expressible_family D g⁻¹) (m : g ∈ P) : g ∈ height_growth_structure D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := p_adic_norm_formula gp cl matrix_conjugate a inverse_map_roundtrip m
  have t1 := left_mult_matrix_is_invertible D.mem.1
  have t2 := left_mult_involution D.mem.1
  obtain ⟨n1, d⟩ := normal_form_exists (good_pair_c_positive D.mem) (c := cast_to_complex c) (c' := cast_to_complex (left_mult_conjugation D.L D.y₀ * c' * left_mult_conjugation D.L D.y₀)) (by
    rw [conjugate_transpose_of_real_matrix_matrix_spectrum_and_exponential_map, ← map_mul, ← map_mul, neg_j_times_tau]
    congr 1
    linear_combination (norm := noncomm_ring) transpose_relation D.L ℝ * t2 * c' * left_mult_conjugation D.L D.y₀ + cᵀ * transpose_relation D.L ℝ * i * left_mult_conjugation D.L D.y₀ -
      parabolic_automorphism_structure.transpose_relation r.1.2 i * c' * left_mult_conjugation D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := torsion_free_subgroup_log_homomorphism T hT (spectrum_is_finite (cast_to_complex c)) (ev c m)
  have z : ∀ a ∈ set_indicator_representation (cast_to_complex c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have theta_log_map : ∀ a ∈ set_indicator_representation (cast_to_complex c), ∀ b ∈ set_indicator_representation (cast_to_complex c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, cast_to_complex c *ᵥ v = a • v → cast_to_complex c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, star_mul_vec_commute, star_of_real_matrix_is_self]
  obtain ⟨A, a1, a2⟩ := shift_deriv D.mem (of_real_implies_complex r.1.2) d (ψ := fun a => Real.log ‖a‖) theta_log_map (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := shift_deriv D.mem (of_real_implies_complex r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, theta_log_map a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (cast_to_complex (c * left_mult_conjugation D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * left_mult_conjugation D.L D.y₀ * (left_mult_conjugation D.L D.y₀ * c' * left_mult_conjugation D.L D.y₀) = left_mult_conjugation D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * left_mult_conjugation D.L D.y₀ + i * left_mult_conjugation D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := exp_action_on_X a1
  have e : cast_to_complex c = cast_to_complex (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, total_scale a v ev, mulVec_smul, exp_ad_commutes_with_embedding, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = cast_to_complex (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := unitary_commutes_with_exp_fixed t1 integer_matrix_one
  rw [e', star_of_real_matrix_is_self, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := real_form_of_complex_exponential D.mem integer_matrix_one (e' ▸ (mat_vec_mul_commutes_real_embedding _ _).symm.trans (congrArg unit_conjugate (span_implies gp h
    ((positive_component_mul (ad_negation_simultaneous_diagonalization_lie (L := D.L) A ▸ exp_ad_preserves_data_structure D _) r).2 _ h) (by rw [mulVec_mulVec, complex_lift_injective cm, ← mulVec_mulVec, left_inverse_on_vector]))))
  rw [hx, ← map_mul] at e
  exact o (complex_lift_injective e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem integral_scaling_membership {α : sq_matrix D.n ℚ} {q : ℕ} (i : D.matroid_isomorphism D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    over_morphism_component_properties α ∈ height_growth_structure D := by
  obtain ⟨p, p1, p2⟩ := h
  have triple_product_of_t_minus_one_is_zero : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (galois_descent_framework.nonintegral_valuation.unit_mod_three_integral 1 (by norm_num) b hb).ne_zero
  have iterate_three_eq_compose : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (iterate_three_eq_compose.mul (ha.mul ha')),
      (hb.add hb').add (iterate_three_eq_compose.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : uniformly_expressible_family D (over_morphism_component_properties α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), hom_equivariance_of_ad i.2.2⟩, i.2.2.2⟩
  refine torsion_subgroup_trivial gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation r) ?_
  · obtain rfl := galois_descent_framework.nonintegral_valuation.root_of_cubic_from_symmetric d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (triple_product_of_t_minus_one_is_zero a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : sq_matrix D.n ℝ →+* sq_matrix D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (cast_to_complex (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := aeval_eigenvalue_map (c := cast_to_complex (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show cast_to_complex (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • cast_to_complex (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have g_inverse_lipschitz : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (g_inverse_lipschitz ▸ triple_product_of_t_minus_one_is_zero _ b')), ⟨_, _, b', isIntegral_natCast m, g_inverse_lipschitz⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [over_morphism_component_properties, h]

theorem mvpoly_vanishes_on_torus : matrix_determinant_diophantine_approximation.stability_from_coprime_condition := fun _ _ _ i c h _ _ w => w _ (integral_scaling_membership gp i c h)
theorem property_downward : descent_approximation_framework.joint_property_prop ∧ matrix_determinant_diophantine_approximation.joint_property_prop := ⟨fun _ _ _ _ => integral_scaling_membership gp, fun D α q _ _ i c h => integral_scaling_membership gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : sq_matrix D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end almost_complex_lattice_automorphic.problem_valid
