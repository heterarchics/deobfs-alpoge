import Mathlib
import Proofs.holomorphic_domain_equivalence
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Metric

theorem ad_anticommutator_identity {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have hj : ∀ i j a b, (∑ l, ((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) -
      ∑ l, ((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R) = ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i j a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M a b : ℤ) : R)) (L.jac i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have e1 : ∀ l, (∑ i, x i * ((L.c i a l : ℤ) : R)) * (∑ j, y j * ((L.c j l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ l, (∑ j, y j * ((L.c j a l : ℤ) : R)) * (∑ i, x i * ((L.c i l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun l i => ∑ j, x i * y j * _), Finset.sum_comm (f := fun l i => ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)))]
  rw [← Finset.sum_sub_distrib]
  have g_inverse_lipschitz : ∀ i, (∑ l, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R))) -
      ∑ l, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) =
      ∑ j, x i * y j * ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hj]
  simp only [g_inverse_lipschitz]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ k, ∑ j, ∑ i, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R))
      = ∑ k, ∑ i, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring

section section_name_16
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

theorem eigenvector_i_plus_eigenvalue (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) = I • ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_neg, mulVec_smul, mulVec_add, h3,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem eigenvector_neg_i_projection (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) = -I • (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, mulVec_smul, h3,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem projection_recovers_i_eigenvector (v : Fin n → ℂ) (h : A *ᵥ v = I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-v j) * I_sq

theorem projection_recovers_neg_i_eigenvector (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : ((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply]
  linear_combination (-v j) * I_sq

theorem projection_kills_kernel (v : Fin n → ℂ) (h : A *ᵥ v = 0) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  simp [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h]

theorem projection_kills_neg_i_eigenspace (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.zero_apply]
  ring

end section_name_16

section section_name_106
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem ad_commutes_with_complexification (y : vec_2 D.n ℝ) : ad D.L ℂ (unit_conjugate y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext a b
  simp [ad, Matrix.sum_apply, unit_conjugate]

theorem cubed_operator_cubed_is_neg_self {y : vec_2 D.n ℝ} (hy : y ∈ special_mu_set D.L) : D.embed_right_real y ^ 3 = -D.embed_right_real y := by
  have h : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := hy.1
  show ad D.L ℂ (unit_conjugate y) ^ 3 = -ad D.L ℂ (unit_conjugate y)
  rw [ad_commutes_with_complexification, ← map_pow, h, map_neg]

theorem ad_is_linear_in_vector {n : ℕ} (L : structure_alt_jac n) (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_self_product_zero {n : ℕ} (L : structure_alt_jac n) (x : Fin n → ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.zero_apply]
  have e : ∑ j, (∑ i, x i * ((L.c i k j : ℤ) : ℂ)) * x j = ∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS : (∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ)) = -∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  linear_combination hS / 2

theorem pm_is_idempotent_on_range {y : vec_2 D.n ℝ} (hy : y ∈ special_mu_set D.L) (v : vec_2 D.n ℂ) :
    D.pm y *ᵥ (D.pm y *ᵥ v) = D.pm y *ᵥ v :=
  projection_recovers_neg_i_eigenvector (D.embed_right_real y) _ (eigenvector_neg_i_projection (D.embed_right_real y) (cubed_operator_cubed_is_neg_self D hy) v)

theorem pm_y0_co_y0_identity {x : vec_2 D.n ℝ} (hx : x ∈ special_mu_set D.L) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := by
  have i0 := pm_is_idempotent_on_range D D.mem
  have fintype_index := pm_is_idempotent_on_range D hx
  set Q_nonneg_diagonal := D.pm D.y₀ with h_log_height_nonneg_2
  set restricted_subring_mem := D.pm x with hQx
  set T := restricted_subring_mem * Q_nonneg_diagonal + (1 - restricted_subring_mem) * (1 - Q_nonneg_diagonal) with hT
  set c := unit_conjugate D.y₀
  set u := T⁻¹ *ᵥ (restricted_subring_mem *ᵥ c) with hu
  suffices hu' : Q_nonneg_diagonal *ᵥ u = u by
    show Q_nonneg_diagonal *ᵥ (I • u) = I • u
    rw [mulVec_smul, hu']
  by_cases h_poly_ideal : IsUnit T.det
  · have h_mem_filter : T *ᵥ u = restricted_subring_mem *ᵥ c := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ h_poly_ideal, one_mulVec]
    set a := Q_nonneg_diagonal *ᵥ u with ha
    set w := u - a with hw
    have h_vec_eq : restricted_subring_mem *ᵥ a + (w - restricted_subring_mem *ᵥ w) = restricted_subring_mem *ᵥ c := by
      rw [← h_mem_filter, hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    have hQa : restricted_subring_mem *ᵥ a = restricted_subring_mem *ᵥ c := by
      have := congrArg (restricted_subring_mem *ᵥ ·) h_vec_eq
      simp only [mulVec_add, mulVec_sub, fintype_index] at this
      simpa using this
    have h1 : w - restricted_subring_mem *ᵥ w = 0 := by
      have := h_vec_eq; rw [hQa] at this; simpa using this
    have h_lies_over_3 : Q_nonneg_diagonal *ᵥ w = 0 := by rw [hw, mulVec_sub, ha, i0, sub_self]
    have height_bound_witness : T *ᵥ w = 0 := by
      rw [hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, h_lies_over_3,
        mulVec_zero, zero_add, sub_zero, h1]
    have hw0 : w = 0 := by
      have := congrArg (T⁻¹ *ᵥ ·) height_bound_witness
      simpa [mulVec_mulVec, nonsing_inv_mul _ h_poly_ideal] using this
    exact (sub_eq_zero.1 hw0).symm
  · rw [hu, nonsing_inv_apply_not_isUnit _ h_poly_ideal, zero_mulVec, mulVec_zero]

theorem operator_y0_eigenvalue_neg_i {x : vec_2 D.n ℝ} (hx : x ∈ special_mu_set D.L) :
    D.embed_right_real D.y₀ *ᵥ D.co D.y₀ x = -I • D.co D.y₀ x := by
  have h := eigenvector_neg_i_projection (D.embed_right_real D.y₀) (cubed_operator_cubed_is_neg_self D D.mem) (D.co D.y₀ x)
  have hc := pm_y0_co_y0_identity D hx
  change D.embed_right_real D.y₀ *ᵥ (D.pm D.y₀ *ᵥ D.co D.y₀ x) = -I • (D.pm D.y₀ *ᵥ D.co D.y₀ x) at h
  rwa [hc] at h

theorem conjugation_idempotent {x : vec_2 D.n ℝ} (hx : x ∈ special_mu_set D.L) :
    D.filter_add_step D.y₀ * D.e2 (D.co D.y₀ x) * D.filter_add_step D.y₀ = D.filter_add_step D.y₀ := by
  set A := D.embed_right_real D.y₀ with hA
  set Z := D.co D.y₀ x
  set P := D.filter_add_step D.y₀ with hP
  have coeff_map_3 := cubed_operator_cubed_is_neg_self D D.mem
  have h_free_eval : A *ᵥ Z = -I • Z := operator_y0_eigenvalue_neg_i D hx
  have hcomm : A * ad D.L ℂ Z = -I • ad D.L ℂ Z + ad D.L ℂ Z * A := by
    have hj := ad_anticommutator_identity D.L ℂ (unit_conjugate D.y₀) Z
    change ad D.L ℂ (A *ᵥ Z) = A * ad D.L ℂ Z - ad D.L ℂ Z * A at hj
    rw [h_free_eval, ad_is_linear_in_vector] at hj
    rw [hj]; abel
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := P *ᵥ v with hu
  have lex_value_group : A *ᵥ u = I • u := eigenvector_i_plus_eigenvalue A coeff_map_3 v
  have surj_witness_2 : P *ᵥ u = u := projection_recovers_i_eigenvector A u lex_value_group
  set t := ad D.L ℂ Z *ᵥ u with ht
  have h_extra_24 : A *ᵥ t = 0 := by
    rw [ht, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, lex_value_group, mulVec_smul]
    simp
  have h_bound_61 : P *ᵥ t = 0 := projection_kills_kernel A t h_extra_24
  set s := ad D.L ℂ Z *ᵥ t with hs
  have hAs : A *ᵥ s = -I • s := by
    rw [hs, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_extra_24, mulVec_zero, add_zero]
  have hPs : P *ᵥ s = 0 := projection_kills_neg_i_eigenspace A s hAs
  have hE : D.e2 Z *ᵥ u = u + t + (2 : ℂ)⁻¹ • s := by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    rfl
  rw [hE, mulVec_add, mulVec_add, mulVec_smul, surj_witness_2, h_bound_61, hPs, smul_zero, add_zero, add_zero]

theorem equals_one : proj_second_component D D.y₀ = 1 := by
  have h0 : D.pm D.y₀ *ᵥ unit_conjugate D.y₀ = 0 := by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_self_product_zero, mulVec_zero,
      smul_zero, sub_zero]
  have hc : D.co D.y₀ D.y₀ = 0 := by
    simp only [data_bundle_almost_complex_lattice_automorphic.co, h0, mulVec_zero, smul_zero]
  simp only [matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component, hc, star_zero, neg_zero, data_bundle_almost_complex_lattice_automorphic.e2]
  simp [ad]

theorem eval_eq_one_on_L {x : vec_2 D.n ℝ} (hx : x ∈ special_mu_set D.L) : D.twisted_determinant (proj_second_component D D.y₀) x = 1 := by
  simp only [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, equals_one, Matrix.mul_one, conjugation_idempotent D hx, add_sub_cancel, det_one]

theorem v_at_y0_eq_one : inner_product_of_Z_up D D.y₀ = 1 := by
  simp only [matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, eval_eq_one_on_L D D.mem, norm_one]

theorem w_eq_v_on_L {x : vec_2 D.n ℝ} (hx : x ∈ special_mu_set D.L) : t_pow_r_eq D x D.y₀ = inner_product_of_Z_up D x := by
  simp only [t_pow_r_eq, v_at_y0_eq_one, eval_eq_one_on_L D hx, norm_one, one_pow, div_one, mul_one]

end section_name_106

section section_scope_22
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem X_subset_L_matrix_determinant_diophantine_approximation {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx

theorem y0_in_X_matrix_determinant_diophantine_approximation : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem group_element_property_matrix_determinant_diophantine_approximation {g : sq_matrix D.n ℝ} (hg : g ∈ height_growth_structure D) : uniformly_expressible_family D g :=
  connectedComponentIn_subset {g : sq_matrix D.n ℝ | uniformly_expressible_family D g} 1 hg

theorem v_positive_on_X (ackermann_growth : ackermann_growth_bounds_3) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : 0 < inner_product_of_Z_up D x := by
  obtain ⟨c, -, h⟩ := ackermann_growth D.n
  have := (h D le_rfl x hx D.y₀ (y0_in_X_matrix_determinant_diophantine_approximation D)).1
  rwa [w_eq_v_on_L D (X_subset_L_matrix_determinant_diophantine_approximation D hx)] at this

theorem w_invariant_under_group (k_div_r_nonneg : domain_regular_axiom) (ackermann_growth : ackermann_growth_bounds_3) {g : sq_matrix D.n ℝ} (hg : uniformly_expressible_family D g) {x y : vec_2 D.n ℝ} (hx : x ∈ D.X)
    (hy : y ∈ D.X) : t_pow_r_eq D (g *ᵥ x) (g *ᵥ y) = t_pow_r_eq D x y := by
  have e1 := ((k_div_r_nonneg D y hy).2.2.1 x hx).2.2.2 g hg
  have e2 := ((k_div_r_nonneg D x hx).2.2.1 x hx).2.2.2 g hg
  have finrank_dual_sum := ((k_div_r_nonneg D y hy).2.2.1 y hy).2.2.2 g hg
  have g_inverse_lipschitz := (k_div_r_nonneg D x hx).2.1
  have final_cond := (k_div_r_nonneg D y hy).2.1
  have eventually_property_c_at_top := (k_div_r_nonneg D (g *ᵥ x) (hg.2 x hx)).2.1
  have h_bounded_projection := (k_div_r_nonneg D (g *ᵥ y) (hg.2 y hy)).2.1
  rw [eventually_property_c_at_top, g_inverse_lipschitz] at e2
  rw [h_bounded_projection, final_cond] at finrank_dual_sum
  have shift_two := congrArg (‖·‖) e2
  have degree_bound_lower := congrArg (‖·‖) finrank_dual_sum
  have n1 := congrArg (‖·‖) e1
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at n1 shift_two degree_bound_lower
  have H_satisfies_conditions := v_positive_on_X D ackermann_growth hx
  have gy := v_positive_on_X D ackermann_growth hy
  have v_nonneg_on_x := (v_positive_on_X D ackermann_growth (hg.2 x hx)).le
  have v_positive_le := (v_positive_on_X D ackermann_growth (hg.2 y hy)).le
  rw [abs_of_nonneg v_nonneg_on_x, abs_of_pos H_satisfies_conditions] at shift_two
  rw [abs_of_nonneg v_positive_le, abs_of_pos gy] at degree_bound_lower
  set a := ‖real_part_of_2i_mu D g x‖
  set b := ‖real_part_of_2i_mu D g y‖
  have ha : a ≠ 0 := by rintro h; rw [h] at shift_two; simp at shift_two; linarith
  have hb : b ≠ 0 := by rintro h; rw [h] at degree_bound_lower; simp at degree_bound_lower; linarith
  simp only [t_pow_r_eq]
  rw [← shift_two, ← degree_bound_lower, ← n1]
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
  rw [show inner_product_of_Z_up D (g *ᵥ x) * a * a * (inner_product_of_Z_up D (g *ᵥ y) * b * b) = inner_product_of_Z_up D (g *ᵥ x) * inner_product_of_Z_up D (g *ᵥ y) * (a * b) ^ 2 by ring,
    show (‖D.twisted_determinant (proj_second_component D (g *ᵥ y)) (g *ᵥ x)‖ * a * b) ^ 2 = ‖D.twisted_determinant (proj_second_component D (g *ᵥ y)) (g *ᵥ x)‖ ^ 2 * (a * b) ^ 2 by ring,
    mul_div_mul_right _ _ hab]

theorem one_plus_t_pow_bound_matrix_determinant_diophantine_approximation_2 (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  have : (1 + t) ^ m ≤ 1 + (2 ^ m - 1) * t := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num); linarith
      calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
          rw [pow_succ]; nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1))]
  linarith

end section_scope_22

section h_section_49
variable (D : data_bundle_almost_complex_lattice_automorphic)

def group_norm_def (g : bracket_structure D.n) : ℝ := coercion_difference D D.y₀ (of g *ᵥ D.y₀)

theorem group_norm_continuous : Continuous (group_norm_def D) := by
  have boolean_component_weight : Continuous fun g : bracket_structure D.n => (of g *ᵥ D.y₀ - D.y₀) :=
    ((continuous_id (X := bracket_structure D.n)).matrix_mulVec continuous_const).sub continuous_const
  exact boolean_component_weight.dotProduct (continuous_const.matrix_mulVec boolean_component_weight)

theorem nonneg_on_L {y : vec_2 D.n ℝ} (hy : y ∈ special_mu_set D.L) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D y v := by
  have h : (D.real_quadratic_operator y).PosDef := hy.2
  have := h.posSemidef.dotProduct_mulVec_nonneg v
  simpa [evaluation_norm_bound] using this

noncomputable def choose_exponent (ackermann_growth : ackermann_growth_bounds_3) : ℕ := Classical.choose (ackermann_growth D.n)

theorem choose_exponent_positive (ackermann_growth : ackermann_growth_bounds_3) : 0 < choose_exponent D ackermann_growth := (Classical.choose_spec (ackermann_growth D.n)).1

theorem w_strictly_positive_on_X (ackermann_growth : ackermann_growth_bounds_3) {x y : vec_2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < t_pow_r_eq D x y :=
  ((Classical.choose_spec (ackermann_growth D.n)).2 D le_rfl x hx y hy).1

theorem w_times_bound_le_one (ackermann_growth : ackermann_growth_bounds_3) {x y : vec_2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    t_pow_r_eq D x y * (1 + coercion_difference D y x / choose_exponent D ackermann_growth) ≤ 1 :=
  ((Classical.choose_spec (ackermann_growth D.n)).2 D le_rfl x hx y hy).2.1

theorem distance_times_power_bound (ackermann_growth : ackermann_growth_bounds_3) {x y : vec_2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ choose_exponent D ackermann_growth :=
  ((Classical.choose_spec (ackermann_growth D.n)).2 D le_rfl x hx y hy).2.2.1

theorem dist_triangle_power_bound (ackermann_growth : ackermann_growth_bounds_3) {x y : vec_2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : vec_2 D.n ℝ) :
    evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ choose_exponent D ackermann_growth * evaluation_norm_bound D y v :=
  ((Classical.choose_spec (ackermann_growth D.n)).2 D le_rfl x hx y hy).2.2.2.1 v

theorem measure_tail_bound_with_floor {ν : Measure (bracket_structure D.n)} (hH : haar_measure_properties D ν) (k_div_r_nonneg : domain_regular_axiom) (all_evals_vanish : gl_n_over_l) (ackermann_growth : ackermann_growth_bounds_3) (n_param_2 : packing_bound)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | group_norm_def D g ≤ s} ≤ (⌊(2 * √s / √(r / (choose_exponent D ackermann_growth * 2 ^ choose_exponent D ackermann_growth *
      (1 + √s) ^ choose_exponent D ackermann_growth)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | group_norm_def D g ≤ r} := by
  set c := choose_exponent D ackermann_growth with h_c_def_4
  have hc : 0 < c := choose_exponent_positive D ackermann_growth
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_det_eq_11
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.real_quadratic_operator D.y₀).PosDef := D.mem.2
  have hy0 := y0_in_X_matrix_determinant_diophantine_approximation D
  have hnq := nonneg_on_L D D.mem
  have h_eval_norm_symm : ∀ v, evaluation_norm_bound D D.y₀ (-v) = evaluation_norm_bound D D.y₀ v := by intro v; simp [evaluation_norm_bound, Matrix.mulVec_neg]
  let O : Set (vec_2 D.n ℝ) := {x | (∃ h ∈ height_growth_structure D, x = h *ᵥ D.y₀) ∧ evaluation_norm_bound D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (vec_2 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ evaluation_norm_bound D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := n_param_2 D.n ((δ ^ 2)⁻¹ • D.real_quadratic_operator D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v boolean_component_weight
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 boolean_component_weight
      refine ⟨?_, ?_⟩
      · have h1 : evaluation_norm_bound D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have kernel_nonzero : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem kernel_nonzero hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have box_extension_bound : ∀ x ∈ O, ∃ x' ∈ F, evaluation_norm_bound D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [evaluation_norm_bound] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' kernel_nonzero
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) kernel_nonzero
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_eval_norm_symm, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' kernel_nonzero
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_f_prop : ∀ x' ∈ F, ∃ h ∈ height_growth_structure D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_maps_to_set hhx using h_f_prop
  have hsub : {g : bracket_structure D.n | group_norm_def D g ≤ s} ⊆ (height_growth_structure D : Set (bracket_structure D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : bracket_structure D.n | group_norm_def D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_g_dominates : g ∈ (height_growth_structure D : Set (bracket_structure D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_x_def
      have h_x_ne_zero : x ∈ O := ⟨⟨of g, h_g_dominates, rfl⟩, hg⟩
      obtain ⟨x', x_prime_expansion, hlt⟩ := box_extension_bound x h_x_ne_zero
      refine Set.mem_iUnion₂.2 ⟨x', x_prime_expansion, ?_⟩
      set h := hh x' with h_sum_eq_6
      have h_in_height_growth : h ∈ height_growth_structure D := h_maps_to_set x' x_prime_expansion
      have x_prime_exists : x' = h *ᵥ D.y₀ := hhx x' x_prime_expansion
      have h_det_diophantine := group_element_property_matrix_determinant_diophantine_approximation D h_in_height_growth
      have h_inverse_in_structure : h⁻¹ ∈ height_growth_structure D := ((all_evals_vanish D).2.2.1 h h_in_height_growth).2.1
      have h_det_property := group_element_property_matrix_determinant_diophantine_approximation D h_inverse_in_structure
      have x_eq_phi_zero : x ∈ D.X := (group_element_property_matrix_determinant_diophantine_approximation D h_g_dominates).2 D.y₀ hy0
      have hpX : x' ∈ D.X := x_prime_exists ▸ h_det_diophantine.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_det_property.2 x x_eq_phi_zero
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [x_prime_exists, mulVec_mulVec, nonsing_inv_mul _ h_det_diophantine.1.1, one_mulVec]
      show coercion_difference D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have alg_hom_result : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [alg_hom_result]
      have ha : coercion_difference D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := dist_triangle_power_bound D ackermann_growth hpX hy0 (x - x')
        have hs' : coercion_difference D D.y₀ x' ≤ s := (hF.1 x_prime_expansion).2
        calc coercion_difference D x' x = evaluation_norm_bound D x' (x - x') := rfl
          _ ≤ (1 + √(coercion_difference D D.y₀ x')) ^ c * evaluation_norm_bound D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have contrapositive_vanishing_witt_vector : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have height_of_finite_family_nonneg : 0 ≤ coercion_difference D x' x := nonneg_on_L D (X_subset_L_matrix_determinant_diophantine_approximation D hpX) _
      have main_hypothesis_bundle_instance : coercion_difference D x' x ≤ r / (c * 2 ^ c) := ha.trans contrapositive_vanishing_witt_vector.le
      have norm_inv_two_complex_le_one : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have val_eq_one_3 : coercion_difference D x' x ≤ 1 := main_hypothesis_bundle_instance.trans ((div_le_one (by linarith)).2 (hr1.trans norm_inv_two_complex_le_one))
      have hb1 := w_times_bound_le_one D ackermann_growth hix hy0
      rw [← hip, w_invariant_under_group D k_div_r_nonneg ackermann_growth h_det_property x_eq_phi_zero hpX] at hb1
      rw [hip] at hb1
      have hb2 := distance_times_power_bound D ackermann_growth x_eq_phi_zero hpX
      have corollary_Q := w_strictly_positive_on_X D ackermann_growth x_eq_phi_zero hpX
      have hle : 1 + coercion_difference D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + coercion_difference D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) corollary_Q
      have hbe := one_plus_t_pow_bound_matrix_determinant_diophantine_approximation_2 c height_of_finite_family_nonneg val_eq_one_3
      have c_lt_two_pow : (2 : ℝ) ^ c * coercion_difference D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * coercion_difference D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : coercion_difference D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_g_dominates
  have hqm : Measurable (group_norm_def D) := (group_norm_continuous D).measurable
  have hU : ∀ x' ∈ F, ν {g : bracket_structure D.n | group_norm_def D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | group_norm_def D g ≤ r} := by
    intro x' hx'
    have hinv := ((all_evals_vanish D).2.2.1 _ (h_maps_to_set x' hx')).2.1
    have hm : @Measure.map (bracket_structure D.n) (bracket_structure D.n) _ _ (fun g : bracket_structure D.n => ((hh x')⁻¹ * of g : sq_matrix D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (bracket_structure D.n) (bracket_structure D.n) _ _ fun g : bracket_structure D.n => ((hh x')⁻¹ * of g : sq_matrix D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := bracket_structure D.n))).measurable
    have b_le_approximation : MeasurableSet {g : bracket_structure D.n | group_norm_def D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : bracket_structure D.n | group_norm_def D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (bracket_structure D.n) (bracket_structure D.n) _ _ (fun g : bracket_structure D.n => ((hh x')⁻¹ * of g : sq_matrix D.n ℝ)) ν)
          {g | group_norm_def D g ≤ r} := (Measure.map_apply hL b_le_approximation).symm
      _ = ν {g | group_norm_def D g ≤ r} := by rw [hm]
  have h_min_spec : ν (height_growth_structure D : Set (bracket_structure D.n))ᶜ = 0 := hH.1
  calc ν {g | group_norm_def D g ≤ s}
      ≤ ν ((height_growth_structure D : Set (bracket_structure D.n))ᶜ ∪ ⋃ x' ∈ F, {g : bracket_structure D.n | group_norm_def D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (height_growth_structure D : Set (bracket_structure D.n))ᶜ + ν (⋃ x' ∈ F, {g : bracket_structure D.n | group_norm_def D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : bracket_structure D.n | group_norm_def D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq h_min_spec) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | group_norm_def D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | group_norm_def D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

end h_section_49

section section_name_37
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem polynomial_continuous_on_fin {n : ℕ} (L : structure_alt_jac n) : Continuous fun Z : Fin n → ℂ => ad L ℂ Z := by
  unfold ad
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem is_measurable_matrix_determinant_diophantine_approximation : Measurable (inner_product_of_Z_up D) := by
  set P0 := D.filter_add_step D.y₀
  set Q_nonneg_diagonal := D.pm D.y₀
  have hA : Continuous fun y : vec_2 D.n ℝ => D.embed_right_real y :=
    (polynomial_continuous_on_fin D.L).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have pm_intertwining : Continuous fun y : vec_2 D.n ℝ => D.pm y := by
    show Continuous fun y : vec_2 D.n ℝ => (2 : ℂ)⁻¹ • (I • D.embed_right_real y - D.embed_right_real y ^ 2)
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (((continuous_const (y := I)).smul hA).sub (hA.pow 2))
  have hT : Continuous fun y : vec_2 D.n ℝ => D.pm y * Q_nonneg_diagonal + (1 - D.pm y) * (1 - Q_nonneg_diagonal) :=
    (pm_intertwining.mul continuous_const).add ((continuous_const.sub pm_intertwining).mul continuous_const)
  have boolean_component_weight : Continuous fun y : vec_2 D.n ℝ => D.pm y *ᵥ unit_conjugate D.y₀ := pm_intertwining.matrix_mulVec continuous_const
  have differentiability_of_matrix_determinant : Measurable fun y : vec_2 D.n ℝ => I * ((D.pm y * Q_nonneg_diagonal + (1 - D.pm y) * (1 - Q_nonneg_diagonal)).det)⁻¹ :=
    measurable_const.mul (hT.matrix_det.measurable.inv)
  have hadj : Continuous fun y : vec_2 D.n ℝ => (D.pm y * Q_nonneg_diagonal + (1 - D.pm y) * (1 - Q_nonneg_diagonal)).adjugate *ᵥ (D.pm y *ᵥ unit_conjugate D.y₀) :=
    hT.matrix_adjugate.matrix_mulVec boolean_component_weight
  have co_intertwining : Measurable fun y : vec_2 D.n ℝ => D.co D.y₀ y := by
    have e : (fun y : vec_2 D.n ℝ => D.co D.y₀ y) = fun y => fun i =>
        (I * ((D.pm y * Q_nonneg_diagonal + (1 - D.pm y) * (1 - Q_nonneg_diagonal)).det)⁻¹) *
          ((D.pm y * Q_nonneg_diagonal + (1 - D.pm y) * (1 - Q_nonneg_diagonal)).adjugate *ᵥ (D.pm y *ᵥ unit_conjugate D.y₀)) i := by
      funext y i
      simp only [data_bundle_almost_complex_lattice_automorphic.co, Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [e]
    exact measurable_pi_iff.2 fun i => differentiability_of_matrix_determinant.mul ((continuous_apply i).comp hadj).measurable
  have e2_intertwining : Continuous fun Z : vec_2 D.n ℂ => D.e2 Z := by
    unfold data_bundle_almost_complex_lattice_automorphic.e2
    exact (continuous_const.add (polynomial_continuous_on_fin D.L)).add
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul ((polynomial_continuous_on_fin D.L).pow 2))
  have hH : Continuous fun Z : vec_2 D.n ℂ =>
      ‖(P0 * D.e2 (-star Z) * D.e2 Z * P0 + (1 - P0)).det‖ :=
    continuous_norm.comp (((((continuous_const.mul (e2_intertwining.comp (continuous_star.neg))).mul e2_intertwining).mul
      continuous_const).add continuous_const).matrix_det)
  exact hH.measurable.comp co_intertwining

end section_name_37

section section_scope_25

theorem binomial_coefficient_power_bound_matrix_determinant_diophantine_approximation (N m : ℕ) (hm : m ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial * u ^ m ≤ (1 + u) ^ N := by
  have h1 : (N.choose m : ℝ) * u ^ m ≤ (1 + u) ^ N := by
    rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (N - i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    simpa [mul_comm] using this
  exact (mul_le_mul_of_nonneg_right (Nat.pow_le_choose m N) (by positivity)).trans h1

theorem exists_constant_polynomial_growth_bound (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, fun k hk X hX => ?_⟩
  set N := k / 2
  have mem_adjoin_inverse_eval : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_k_le_d : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := binomial_coefficient_power_bound_matrix_determinant_diophantine_approximation N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have exponential_inverse_for_level_two : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_cast_left : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have exponential_inverse_for_level_two : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have v_le_bound_expr : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_pair_elim : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have diag_conjugator_low_eigenvalue : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_log_height_nonneg_3 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

end section_scope_25

section term_wmqmyy
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem exists_A_P_measure_polynomial_bound {ν : Measure (bracket_structure D.n)} (hH : haar_measure_properties D ν) (k_div_r_nonneg : domain_regular_axiom) (all_evals_vanish : gl_n_over_l) (ackermann_growth : ackermann_growth_bounds_3) (n_param_2 : packing_bound) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | group_norm_def D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | group_norm_def D g ≤ 1 / k} := by
  set c := choose_exponent D ackermann_growth
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast choose_exponent_positive D ackermann_growth
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, fun k hk s hs => ?_⟩
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_k_le_d
  refine (measure_tail_bound_with_floor D hH k_div_r_nonneg all_evals_vanish ackermann_growth n_param_2 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have log_approx_bound_2 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have homomorphism_lift_via_surjection : 0 ≤ k * s := by positivity
  have z_sq_bound : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have jac_det_field : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end term_wmqmyy

section section_scope_4
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem pos_and_bounded_on_set (ackermann_growth : ackermann_growth_bounds_3) {g : bracket_structure D.n} (hg : g ∈ (height_growth_structure D : Set (bracket_structure D.n))) :
    0 < inner_product_of_Z_up D (of g *ᵥ D.y₀) ∧ inner_product_of_Z_up D (of g *ᵥ D.y₀) * (1 + group_norm_def D g / choose_exponent D ackermann_growth) ≤ 1 ∧
      1 ≤ inner_product_of_Z_up D (of g *ᵥ D.y₀) * (1 + group_norm_def D g) ^ choose_exponent D ackermann_growth ∧ 0 ≤ group_norm_def D g := by
  have hy0 := y0_in_X_matrix_determinant_diophantine_approximation D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (group_element_property_matrix_determinant_diophantine_approximation D hg).2 D.y₀ hy0
  have hr := w_eq_v_on_L D (X_subset_L_matrix_determinant_diophantine_approximation D hx)
  refine ⟨?_, ?_, ?_, nonneg_on_L D D.mem _⟩
  · rw [← hr]; exact w_strictly_positive_on_X D ackermann_growth hx hy0
  · rw [← hr]; exact w_times_bound_le_one D ackermann_growth hx hy0
  · rw [← hr]; exact distance_times_power_bound D ackermann_growth hx hy0

theorem sqrt_pow_le_pow_half {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : √(a ^ k) ≤ a ^ (k / 2) := by
  have : a ^ k ≤ (a ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc √(a ^ k) ≤ √((a ^ (k / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = a ^ (k / 2) := Real.sqrt_sq (by positivity)

theorem ae_mem_distinguished_set {ν : Measure (bracket_structure D.n)} (hH : haar_measure_properties D ν) : ∀ᵐ g ∂ν, g ∈ (height_growth_structure D : Set (bracket_structure D.n)) :=
  ae_iff.2 hH.1

theorem integral_sqrt_bound {ν : Measure (bracket_structure D.n)} (hH : haar_measure_properties D ν) (ackermann_growth : ackermann_growth_bounds_3) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (size_bound_6 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | group_norm_def D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | group_norm_def D g ≤ 1 / k})
    (v_le_bound_expr : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (choose_exponent D ackermann_growth * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * group_norm_def D g}, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | group_norm_def D g ≤ 1 / k} := by
  set c := choose_exponent D ackermann_growth
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast choose_exponent_positive D ackermann_growth
  have from_membership : 1 ≤ k := by omega
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_delta_bound_3 : 0 < ρ := by positivity
  have hqm : Measurable (group_norm_def D) := (group_norm_continuous D).measurable
  set S : ℕ → Set (bracket_structure D.n) := fun j => {g | ρ * 2 ^ j ≤ group_norm_def D g ∧ group_norm_def D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | group_norm_def D g ≤ 1 / k}
  have hsub : {g : bracket_structure D.n | R ≤ k * group_norm_def D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_rho_le_q : ρ ≤ group_norm_def D g := by
      rw [hρ, div_le_iff₀ transition_matrix_existence, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (group_norm_def D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, group_norm_def D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_delta_bound_3] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_rho_le_q
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := ae_mem_distinguished_set D hH
  have log_height_bound_2 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_log_height_nonneg_3 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have factorization_eq_2 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have local_smoothness : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem local_smoothness, ae_restrict_of_ae hG] with g h_bound_instance h_g_dominates
      obtain ⟨h0, h1, -, zero_character_bounded_denominator⟩ := pos_and_bounded_on_set D ackermann_growth h_g_dominates
      refine ENNReal.ofReal_le_ofReal ?_
      have integral_valued_implies_bounded_denominator : 1 ≤ 1 + group_norm_def D g / c := le_add_of_nonneg_right (by positivity)
      have padic_val_bound : inner_product_of_Z_up D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : inner_product_of_Z_up D (of g *ᵥ D.y₀) ≤ (1 + group_norm_def D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ≤ inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ (k / 2) := sqrt_pow_le_pow_half h0.le padic_val_bound k
        _ ≤ ((1 + group_norm_def D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + group_norm_def D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_bound_instance.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | group_norm_def D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact size_bound_6 k from_membership _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have entropy_subadditive_bound : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [entropy_subadditive_bound]
          have hk' := v_le_bound_expr k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, factorization_eq_2]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_geom_sum : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * group_norm_def D g}, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum log_height_bound_2
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_geom_sum]

end section_scope_4

theorem instance_matrix_determinant_diophantine_approximation_2 : main_implication_chain_4_matrix_determinant_diophantine_approximation := by
  intro k_div_r_nonneg all_evals_vanish ackermann_growth n_param_2 D ν hH
  obtain ⟨A, hA, P, size_bound_6⟩ := exists_A_P_measure_polynomial_bound D hH k_div_r_nonneg all_evals_vanish ackermann_growth n_param_2
  obtain ⟨A₁, hA₁, v_le_bound_expr⟩ := exists_constant_polynomial_growth_bound (choose_exponent D ackermann_growth) P (choose_exponent_positive D ackermann_growth)
  set c := choose_exponent D ackermann_growth with h_c_def_4
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast choose_exponent_positive D ackermann_growth
  set E := Real.exp c with hE
  have h_e_eq_zero : 0 < E := Real.exp_pos _
  refine ⟨(1 + 2 * (A * A₁)) * E, fun ε hε => ⟨2 * (A * A₁) * E / ε + 1, 4 * (P + 1) + 2, fun k hk => ?_⟩⟩
  dsimp only
  have from_membership : 1 ≤ k := by omega
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  set m := ν {g | group_norm_def D g ≤ 1 / k} with h_m_def_2
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := ae_mem_distinguished_set D hH
  have hqm : Measurable (group_norm_def D) := (group_norm_continuous D).measurable
  have hcont : Continuous fun g : bracket_structure D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := bracket_structure D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : bracket_structure D.n => inner_product_of_Z_up D (of g *ᵥ D.y₀) := (is_measurable_matrix_determinant_diophantine_approximation D).comp hcont.measurable
  have h_wm_formula : Measurable fun g : bracket_structure D.n => inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have P_holds_for_algebra_map : Measurable fun g : bracket_structure D.n => √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) := h_wm_formula.sqrt
  have h_div_le_2 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have existence_special_eigenvector : ∀ᵐ g ∂ν, 0 ≤ inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ∧
      inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ≤ √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∧ √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (group_norm_def D g ≤ 1 / k → E⁻¹ ≤ inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, zero_character_bounded_denominator⟩ := pos_and_bounded_on_set D ackermann_growth hg
    set a := inner_product_of_Z_up D (of g *ᵥ D.y₀)
    have imaginary_part_inequality : a ≤ 1 := by
      have : 1 ≤ 1 + group_norm_def D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le imaginary_part_inequality
    have h_pow_nonneg_8 : 0 ≤ a ^ k := by positivity
    refine ⟨h_pow_nonneg_8, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_pow_nonneg_8).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + group_norm_def D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + group_norm_def D g) ^ c)]
      have hb2 : ((1 + group_norm_def D g) ^ c) ^ k ≤ E := by
        calc ((1 + group_norm_def D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + group_norm_def D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + group_norm_def D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : bracket_structure D.n | 1 ≤ k * group_norm_def D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have b_le_approximation : MeasurableSet {g : bracket_structure D.n | group_norm_def D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_decomp_3 := integral_sqrt_bound D hH ackermann_growth hA hA₁ size_bound_6 v_le_bound_expr hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have construction_bound : ∫⁻ g in {g : bracket_structure D.n | 1 ≤ k * group_norm_def D g}ᶜ, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : bracket_structure D.n | 1 ≤ k * group_norm_def D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (existence_special_eigenvector.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : bracket_structure D.n | 1 ≤ k * group_norm_def D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * group_norm_def D g < 1 := not_le.1 hg
          show group_norm_def D g ≤ 1 / k
          rw [le_div_iff₀ transition_matrix_existence]; linarith [mul_comm (group_norm_def D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_decomp_3 construction_bound
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_derivation_in_i : ∫⁻ g, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : bracket_structure D.n => √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨P_holds_for_algebra_map.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_derivation_in_i⟩
  have h_integral_bound : ∫⁻ g, ENNReal.ofReal (inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (existence_special_eigenvector.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have energy_measure_lower_bound : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : bracket_structure D.n | group_norm_def D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : bracket_structure D.n | group_norm_def D g ≤ 1 / k}, ENNReal.ofReal (inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem b_le_approximation, ae_restrict_of_ae existence_special_eigenvector] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (existence_special_eigenvector.mono fun g h => h.1) h_wm_formula.aestronglyMeasurable
  have h_bilinear_bound_2 : ∫ g, √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) P_holds_for_algebra_map.aestronglyMeasurable
  have h_lt_2 := h_integral_bound.trans_lt h_derivation_in_i
  have h_m_le_n_2 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have id_decomposition : E⁻¹ * m.toReal ≤ ∫ g, inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_lt_2.ne energy_measure_lower_bound
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) id_decomposition, ?_, ?_⟩
  · rw [h_bilinear_bound_2]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
  · set R := 2 * (A * A₁) * E / ε + 1 with r_def
    have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (A * A₁) * E / ε := by positivity
                           linarith
    have r_nonneg : 0 < R := by linarith
    have ht := integral_sqrt_bound D hH ackermann_growth hA hA₁ size_bound_6 v_le_bound_expr hk hR1
    have hT : MeasurableSet {g : bracket_structure D.n | R ≤ k * group_norm_def D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_one_le_t_pow_2 : ∫ g in {g : bracket_structure D.n | R ≤ k * group_norm_def D g}, √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : bracket_structure D.n | R ≤ k * group_norm_def D g}, ENNReal.ofReal √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) P_holds_for_algebra_map.aestronglyMeasurable
    show ∫ g in {g : bracket_structure D.n | R ≤ k * group_norm_def D g}, √(inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_one_le_t_pow_2]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have mul_le_trans_bound : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ r_nonneg, r_def]
      have : ε * E⁻¹ * (2 * (A * A₁) * E / ε + 1) = 2 * (A * A₁) + ε * E⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε * E⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, inner_product_of_Z_up D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
