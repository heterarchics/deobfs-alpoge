import Mathlib
import Proofs.adic_embedding_rigidity
import Proofs.lie_adjoint_bilinear_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix

section
variable {n : ℕ} (L : structure_alt_jac n) {R : Type} [Field R] [CharZero R]

theorem ad_neg (x : vec_2 n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ad_leibniz_product (y a b : vec_2 n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [ad_of_ad_mul_vec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem ad_y_squared_bracket_identity (y : vec_2 n R) (p q : vec_2 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => ad_leibniz_product L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, ad_neg, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem ad_y_preserves_bracket (y : vec_2 n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : vec_2 n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => ad_leibniz_product L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, ad_neg, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have h_g3_fixed : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, ad_neg,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := h_g3_fixed.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have reduction_coordinate_height_dichotomy : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [reduction_coordinate_height_dichotomy] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem proj_mult_preserves_product (y : vec_2 n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : vec_2 n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have coefficient_true_branch : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => ad_leibniz_product L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have boolean_component_weight : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have cons_le_sum_pairs : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have unit_l_adic_element : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [coefficient_true_branch]; simp only [u0, u1]; module
  have trace_sequence : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [coefficient_true_branch]; simp only [v0, v1]; module
  have k := ad_y_preserves_bracket L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : vec_2 n R) = 0 := by simp [ad]
  have block_matrix_product_first_entry : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, cons_le_sum_pairs, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have h_upper_unipotent_apply : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, cons_le_sum_pairs, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, cons_le_sum_pairs, Matrix.mulVec_zero, zero_add, hu1, ad_neg,
      Matrix.neg_mulVec]
  have h_block_one : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := ad_y_squared_bracket_identity L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have commutator_in_r : ∀ a b c e : vec_2 n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : vec_2 n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, commutator_in_r, ad_neg, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← commutator_in_r, ← hu, ← boolean_component_weight]
  rw [unit_l_adic_element, trace_sequence, hbs, coefficient_true_branch, L1]
  simp only [Matrix.mulVec_add]
  rw [block_matrix_product_first_entry, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one]
  module
end

theorem commutator_product_trace_zero {n : ℕ} (X U is_bounded_element_bounded_integer_matrix_constructions ad_invariant_set : sq_matrix n ℂ) (h_x_le_u : X * U = U * X) (h_idempotent_eq : X * is_bounded_element_bounded_integer_matrix_constructions = is_bounded_element_bounded_integer_matrix_constructions * X) (u_le_u_sq : U * ad_invariant_set = ad_invariant_set * U) :
    ((X * ad_invariant_set - ad_invariant_set * X) * (U * is_bounded_element_bounded_integer_matrix_constructions - is_bounded_element_bounded_integer_matrix_constructions * U)).trace = 0 := by
  have e1 : (X * ad_invariant_set * is_bounded_element_bounded_integer_matrix_constructions * U).trace = (X * ad_invariant_set * U * is_bounded_element_bounded_integer_matrix_constructions).trace := by
    rw [Matrix.trace_mul_comm (X * ad_invariant_set * is_bounded_element_bounded_integer_matrix_constructions) U]
    rw [show U * (X * ad_invariant_set * is_bounded_element_bounded_integer_matrix_constructions) = X * ad_invariant_set * U * is_bounded_element_bounded_integer_matrix_constructions by
      rw [← mul_assoc, ← mul_assoc, ← h_x_le_u, mul_assoc X U ad_invariant_set, u_le_u_sq, ← mul_assoc]]
  have e2 : (ad_invariant_set * X * is_bounded_element_bounded_integer_matrix_constructions * U).trace = (ad_invariant_set * X * U * is_bounded_element_bounded_integer_matrix_constructions).trace := by
    rw [Matrix.trace_mul_comm (ad_invariant_set * X * is_bounded_element_bounded_integer_matrix_constructions) U]
    rw [show U * (ad_invariant_set * X * is_bounded_element_bounded_integer_matrix_constructions) = ad_invariant_set * X * U * is_bounded_element_bounded_integer_matrix_constructions by
      rw [← mul_assoc, ← mul_assoc, u_le_u_sq, mul_assoc ad_invariant_set U X, ← h_x_le_u, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ)

theorem ad_complex_extension (x : vec_2 D.n ℝ) : ad D.L ℂ (unit_conjugate x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, unit_conjugate, Matrix.sum_apply]

theorem ad_range_complex_extension : transpose_relation D.L ℂ = (transpose_relation D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [transpose_relation]

theorem ad_y_cubed_neg_self_complex (hy : y ∈ D.X) : ad D.L ℂ (unit_conjugate y) ^ 3 = -ad D.L ℂ (unit_conjugate y) := by
  obtain ⟨h3, -⟩ : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  rw [ad_complex_extension, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def proj_one_plus_two_ad_sq : sq_matrix D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (unit_conjugate y) ^ 2

def conjugate_map_def (x : vec_2 D.n ℂ) : vec_2 D.n ℂ := -(proj_one_plus_two_ad_sq D y *ᵥ star x)

theorem proj_real_complexification : proj_one_plus_two_ad_sq D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold proj_one_plus_two_ad_sq
  rw [ad_complex_extension]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem star_commutes_real_matrix_mult (M : sq_matrix D.n ℝ) (x : vec_2 D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem star_commutes_with_adjoint_vector_product (x z : vec_2 D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, ad_apply_eq_sum, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem proj_expanded_form (x : vec_2 D.n ℂ) :
    proj_one_plus_two_ad_sq D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (unit_conjugate y) *ᵥ (ad D.L ℂ (unit_conjugate y) *ᵥ x)) := by
  unfold proj_one_plus_two_ad_sq
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem ad_y_triple_apply_neg (hy : y ∈ D.X) (x : vec_2 D.n ℂ) :
    ad D.L ℂ (unit_conjugate y) *ᵥ (ad D.L ℂ (unit_conjugate y) *ᵥ (ad D.L ℂ (unit_conjugate y) *ᵥ x)) = -(ad D.L ℂ (unit_conjugate y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (unit_conjugate y) * ad D.L ℂ (unit_conjugate y) * ad D.L ℂ (unit_conjugate y) = ad D.L ℂ (unit_conjugate y) ^ 3 by rw [pow_succ, pow_two],
    ad_y_cubed_neg_self_complex D y hy, Matrix.neg_mulVec]

theorem involution_sq_is_identity (hy : y ∈ D.X) (x : vec_2 D.n ℂ) : proj_one_plus_two_ad_sq D y *ᵥ (proj_one_plus_two_ad_sq D y *ᵥ x) = x := by
  rw [proj_expanded_form D y x, proj_expanded_form, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    ad_y_triple_apply_neg D y hy (ad D.L ℂ (unit_conjugate y) *ᵥ x)]
  module

theorem involution2_sq_is_identity (hy : y ∈ D.X) (x : vec_2 D.n ℂ) : conjugate_map_def D y (conjugate_map_def D y x) = x := by
  unfold conjugate_map_def
  rw [star_neg, proj_real_complexification, star_commutes_real_matrix_mult, star_star, ← proj_real_complexification, Matrix.mulVec_neg, neg_neg, involution_sq_is_identity D y hy]

theorem involution2_mul_compatibility (hy : y ∈ D.X) (x z : vec_2 D.n ℂ) :
    conjugate_map_def D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (conjugate_map_def D y z) *ᵥ conjugate_map_def D y x := by
  unfold conjugate_map_def
  rw [star_commutes_with_adjoint_vector_product]
  unfold proj_one_plus_two_ad_sq
  rw [proj_mult_preserves_product D.L (unit_conjugate y) (ad_y_cubed_neg_self_complex D y hy), ad_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms]

theorem real_dot_product_decomposition (P : sq_matrix D.n ℝ) (x : vec_2 D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem involution2_nonvanishing (hy : y ∈ D.X) (x : vec_2 D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ transpose_relation D.L ℂ *ᵥ conjugate_map_def D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  set P := -(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ transpose_relation D.L ℂ *ᵥ conjugate_map_def D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold conjugate_map_def
    rw [proj_real_complexification, ad_range_complex_extension, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
  rw [real_dot_product_decomposition, Complex.zero_re] at hasFDeriv_re_of_hasDerivAt
  have q : ∀ v : vec_2 D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases boolean_component_weight : v = 0
    · simp [boolean_component_weight]
    · have := hpd.dotProduct_mulVec_pos boolean_component_weight
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem real_complexification_commutes (x : vec_2 D.n ℝ) : ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate x = unit_conjugate (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [unit_conjugate, Matrix.mulVec, dotProduct, ad_apply_eq_sum]

theorem real_embedding_preserves_subspace (V : nat_le_mul_class D.n) : ∀ x ∈ real_span_lie V, unit_conjugate x ∈ cons_bit V := by
  intro x hx
  unfold real_span_lie at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, boolean_component_weight, rfl⟩ := hw; exact Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩
  | zero => rw [show unit_conjugate (0 : vec_2 D.n ℝ) = 0 by ext; simp [unit_conjugate]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show unit_conjugate (a + b) = unit_conjugate a + unit_conjugate b by ext; simp [unit_conjugate]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show unit_conjugate (r • a) = (r : ℂ) • unit_conjugate a by ext; simp [unit_conjugate]]; exact Submodule.smul_mem _ _ ha

theorem involution2_preserves_complexified_subspace (hy : y ∈ D.X) (V : nat_le_mul_class D.n) (hV : ∀ x ∈ real_span_lie V, ad D.L ℝ y *ᵥ x ∈ real_span_lie V) :
    ∀ w ∈ cons_bit V, conjugate_map_def D y w ∈ cons_bit V := by
  have hA : ∀ w ∈ cons_bit V, ad D.L ℂ (unit_conjugate y) *ᵥ w ∈ cons_bit V := by
    intro w hw
    unfold cons_bit at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, boolean_component_weight, rfl⟩ := hw
      rw [real_complexification_commutes]
      exact real_embedding_preserves_subspace D V _ (hV _ (Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ cons_bit V, star w ∈ cons_bit V := by
    intro w hw
    unfold cons_bit at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, boolean_component_weight, rfl⟩ := hw
      rw [show star (unit_conjugate (int_to_rat_coe v)) = unit_conjugate (int_to_rat_coe v) by ext; simp [unit_conjugate, int_to_rat_coe, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold conjugate_map_def
  rw [proj_expanded_form]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem subspace_bounded_by_products (V : nat_le_mul_class D.n) (hp : V ≤ D.shift_deriv V) :
    cons_bit V ≤ Submodule.span ℂ {z | ∃ b ∈ cons_bit V, ∃ b' ∈ cons_bit V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, boolean_component_weight, rfl⟩
  have h := hp boolean_component_weight
  clear boolean_component_weight
  unfold data_bundle_almost_complex_lattice_automorphic.shift_deriv at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (ad_commutes_with_rational_embedding D.L x x').symm⟩
  | zero =>
    show unit_conjugate (int_to_rat_coe (0 : vec_2 D.n ℚ)) ∈ _
    rw [show unit_conjugate (int_to_rat_coe (0 : vec_2 D.n ℚ)) = 0 by ext; simp [unit_conjugate, int_to_rat_coe]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show unit_conjugate (int_to_rat_coe (a + b)) ∈ _
    rw [show unit_conjugate (int_to_rat_coe (a + b)) = unit_conjugate (int_to_rat_coe a) + unit_conjugate (int_to_rat_coe b) by ext; simp [unit_conjugate, int_to_rat_coe]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show unit_conjugate (int_to_rat_coe (q • a)) ∈ _
    rw [show unit_conjugate (int_to_rat_coe (q • a)) = (q : ℂ) • unit_conjugate (int_to_rat_coe a) by ext; simp [unit_conjugate, int_to_rat_coe]]; exact Submodule.smul_mem _ _ ha
end

theorem invariant_ideal_minimality : minimality_property := by
  intro D y hy V hsub hst h_trace_hyp _ I hI fiber_product_construction hab
  have z0 : ad D.L ℂ (0 : vec_2 D.n ℂ) = 0 := by simp [ad]
  have open_subset_ball := involution2_preserves_complexified_subspace D y hy V hst
  have h_fiber_product_2 : ∀ c ∈ cons_bit V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => fiber_product_construction c hc b hb
  have ad_orthogonality : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ transpose_relation D.L ℂ *ᵥ conjugate_map_def D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact involution2_nonvanishing D y hy x hx h
  have comm : ∀ a b : vec_2 D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [ad_of_ad_mul_vec, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ conjugate_map_def D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ conjugate_map_def D y a ∈ I := by
      rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms]
      exact I.neg_mem (h_fiber_product_2 _ (open_subset_ball a (hI ha)) a ha)
    have h_intro_var_56 : conjugate_map_def D y (ad D.L ℂ a *ᵥ conjugate_map_def D y a) = ad D.L ℂ a *ᵥ conjugate_map_def D y a := by
      rw [involution2_mul_compatibility D y hy, involution2_sq_is_identity D y hy]
    apply pos
    rw [h_intro_var_56, bilinear_form_ad_joint, ad_orthogonality _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ cons_bit V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := h_fiber_product_2 b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ conjugate_map_def D y u = 0 := by
      apply pos
      rw [involution2_mul_compatibility D y hy a (conjugate_map_def D y u), involution2_sq_is_identity D y hy u, bilinear_form_trace_identity_lie_adjoint_and_bilinear_forms, ad_of_ad_mul_vec, ad_of_ad_mul_vec]
      exact commutator_product_trace_zero _ _ _ _ (comm _ _ (ad_orthogonality a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← bilinear_form_ad_joint, hu', hW]
    simp
  have cancellation_mod_three : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ cons_bit V, ad D.L ℂ b' *ᵥ conjugate_map_def D y a = 0 := by
      intro b' hb'
      have h1 : conjugate_map_def D y (ad D.L ℂ b' *ᵥ conjugate_map_def D y a) = 0 := by
        rw [involution2_mul_compatibility D y hy, involution2_sq_is_identity D y hy, ad_antisymmetry_lie_adjoint_and_bilinear_forms, s2 a ha _ (open_subset_ball b' hb'), neg_zero]
      have := congrArg (conjugate_map_def D y) h1
      rwa [involution2_sq_is_identity D y hy, show conjugate_map_def D y 0 = 0 by simp [conjugate_map_def]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ cons_bit V, ∃ b' ∈ cons_bit V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ transpose_relation D.L ℂ *ᵥ conjugate_map_def D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← bilinear_form_ad_joint, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu boolean_component_weight => rw [add_dotProduct, hu, boolean_component_weight, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (subspace_bounded_by_products D V h_trace_hyp (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (cancellation_mod_three a ha)

theorem dirichlet_series_approximation_from_span_and_decomposition (hz : h_span_condition) (he : h_decomposition_exists) : domain_structural_conditions := combined_hypotheses_implies_result hz he invariant_ideal_minimality

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
