import Mathlib
import Proofs.abelian_scheme_isogeny

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix

section section_name_48
variable {m : ℕ}

def q_mul_is_integer (q : ℕ) (a : ℚ) : Prop := ∃ z : ℤ, (q : ℚ) * a = z

theorem den_dvd_implies_q_mul_integer {q : ℕ} {a : ℚ} (h : a.den ∣ q) : q_mul_is_integer q a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ) * a.num, ?_⟩
  have h1 : a * (a.den : ℚ) = a.num := Rat.mul_den_eq_num a
  rw [hk]; push_cast
  calc ((a.den : ℚ) * k) * a = k * (a * a.den) := by ring
    _ = k * a.num := by rw [h1]

theorem q_mul_integer_implies_den_dvd {q : ℕ} {a : ℚ} (hq : 0 < q) (h : q_mul_is_integer q a) : a.den ∣ q := by
  obtain ⟨z, hz⟩ := h
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have ha : a = (z : ℚ) / (q : ℚ) := by
    rw [eq_div_iff hq', mul_comm]; exact hz
  have h2 := Rat.den_dvd z (q : ℤ)
  rw [Rat.divInt_eq_div] at h2
  push_cast at h2
  rw [← ha] at h2
  exact_mod_cast h2

theorem q_mul_integer_add {q : ℕ} {a b : ℚ} (ha : q_mul_is_integer q a) (hb : q_mul_is_integer q b) : q_mul_is_integer q (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem q_mul_integer_sub {q : ℕ} {a b : ℚ} (ha : q_mul_is_integer q a) (hb : q_mul_is_integer q b) : q_mul_is_integer q (a - b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by push_cast; rw [mul_sub, hx, hy]⟩

theorem q_mul_integer_neg {q : ℕ} {a : ℚ} (ha : q_mul_is_integer q a) : q_mul_is_integer q (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem q_mul_integer_mul {p r : ℕ} {a b : ℚ} (ha : q_mul_is_integer p a) (hb : q_mul_is_integer r b) : q_mul_is_integer (p * r) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by push_cast; rw [← hx, ← hy]; ring⟩

theorem q_mul_integer_dvd {p r : ℕ} {a : ℚ} (h : p ∣ r) (ha : q_mul_is_integer p a) : q_mul_is_integer r a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, hx⟩ := ha
  exact ⟨(k : ℤ) * x, by push_cast; rw [← hx]; ring⟩

theorem q_mul_integer_finsum {q : ℕ} (f : Fin m → ℚ) (h : ∀ i, q_mul_is_integer q (f i)) : q_mul_is_integer q (∑ i, f i) :=
  Finset.sum_induction f (q_mul_is_integer q) (fun _ _ => q_mul_integer_add) ⟨0, by simp⟩ (fun i _ => h i)

theorem matrix_vec_mul_integrality {p r : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ)
    (hA : ∀ i j, q_mul_is_integer p (A i j)) (boolean_component_weight : ∀ i, q_mul_is_integer r (v i)) (i : Fin m) : q_mul_is_integer (p * r) ((A *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact q_mul_integer_finsum _ fun j => q_mul_integer_mul (hA i j) (boolean_component_weight j)

theorem vec_mul_matrix_integrality {p r : ℕ} (v : Fin m → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (boolean_component_weight : ∀ i, q_mul_is_integer r (v i)) (hA : ∀ i j, q_mul_is_integer p (A i j)) (j : Fin m) : q_mul_is_integer (r * p) ((v ᵥ* A) j) := by
  simp only [Matrix.vecMul, dotProduct]
  exact q_mul_integer_finsum _ fun i => q_mul_integer_mul (boolean_component_weight i) (hA i j)

def bilinear_form_of_matrix (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ℚ := u ⬝ᵥ (ψ *ᵥ v)

theorem bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u v : Fin m → ℚ) :
    bilinear_form_of_matrix ψ u v = - bilinear_form_of_matrix ψ v u := by
  unfold bilinear_form_of_matrix
  rw [dotProduct_mulVec u, dotProduct_comm, ← mulVec_transpose, hψ, neg_mulVec, dotProduct_neg]

theorem bilinear_form_skew_diag_zero {ψ : Matrix (Fin m) (Fin m) ℚ} (hψ : ψᵀ = -ψ) (u : Fin m → ℚ) : bilinear_form_of_matrix ψ u u = 0 := by
  have := bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ u u; linarith

theorem bilinear_form_adjoint_property {ψ e : Matrix (Fin m) (Fin m) ℚ} (h : eᵀ * ψ = ψ * e) (u v : Fin m → ℚ) :
    bilinear_form_of_matrix ψ (e *ᵥ u) v = bilinear_form_of_matrix ψ u (e *ᵥ v) := by
  unfold bilinear_form_of_matrix
  have h1 : (e *ᵥ u) ⬝ᵥ (ψ *ᵥ v) = u ⬝ᵥ (eᵀ *ᵥ (ψ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
  rw [h1, mulVec_mulVec, h, ← mulVec_mulVec]

theorem bilinear_form_linear_in_second_arg (ψ : Matrix (Fin m) (Fin m) ℚ) (u v w : Fin m → ℚ) (a b : ℚ) :
    bilinear_form_of_matrix ψ u (a • v - b • w) = a * bilinear_form_of_matrix ψ u v - b * bilinear_form_of_matrix ψ u w := by
  simp [bilinear_form_of_matrix, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

theorem bilinear_form_zero_first_arg (ψ : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : bilinear_form_of_matrix ψ 0 v = 0 := by
  simp [bilinear_form_of_matrix]

theorem bilinear_form_sum_expansion (ψ : Matrix (Fin m) (Fin m) ℚ) (u v : Fin m → ℚ) : ∑ i, (u ᵥ* ψ) i * v i = bilinear_form_of_matrix ψ u v := by
  unfold bilinear_form_of_matrix; rw [dotProduct_mulVec]; rfl

def antisym_matrix_from_vec_mul (ψ : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  vecMulVec y (x ᵥ* ψ) - vecMulVec x (y ᵥ* ψ)

theorem vec_mul_vec_smul_identity (u w v : Fin m → ℚ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vec_mul_vec_dot_identity (w u t : Fin m → ℚ) : w ᵥ* vecMulVec u t = (w ⬝ᵥ u) • t := by
  funext j
  simp only [Matrix.vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem antisym_matrix_action_on_vector (ψ : Matrix (Fin m) (Fin m) ℚ) (x y v : Fin m → ℚ) :
    antisym_matrix_from_vec_mul ψ x y *ᵥ v = bilinear_form_of_matrix ψ x v • y - bilinear_form_of_matrix ψ y v • x := by
  unfold antisym_matrix_from_vec_mul bilinear_form_of_matrix
  rw [sub_mulVec, vec_mul_vec_smul_identity, vec_mul_vec_smul_identity, ← dotProduct_mulVec, ← dotProduct_mulVec]

theorem matrix_eq_of_same_action {A B : Matrix (Fin m) (Fin m) ℚ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem rank_strictly_less_if_image_not_contained (A B : Matrix (Fin m) (Fin m) ℚ) (hBA : ∀ v, ∃ w, B *ᵥ v = A *ᵥ w) (x : Fin m → ℚ)
    (hx : ∃ w, x = A *ᵥ w) (hxB : ∀ w, x ≠ B *ᵥ w) : B.rank < A.rank := by
  unfold Matrix.rank
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, x, ?_, ?_⟩
  · intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨w, hw⟩ := hBA v
    exact LinearMap.mem_range.2 ⟨w, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hw]⟩
  · obtain ⟨w, rfl⟩ := hx
    exact LinearMap.mem_range.2 ⟨w, Matrix.mulVecLin_apply _ _⟩
  · intro hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    exact hxB w (by rw [← hw, Matrix.mulVecLin_apply])

theorem bezout_coefficient_existence (v : Fin m → ℤ) (i0 : Fin m) (h0 : v i0 ≠ 0) :
    ∃ d : ℤ, ∃ a : Fin m → ℤ, d ≠ 0 ∧ (∀ i, d ∣ v i) ∧ ∑ i, a i * v i = d := by
  haveI := IsPrincipalIdealRing.principal (Ideal.span (Set.range v))
  obtain ⟨d, hd⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range v))
  have hmem : d ∈ Ideal.span (Set.range v) := by rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have h_forall_k_j : ∀ i, d ∣ v i := fun i => by
    have h3 : v i ∈ Ideal.span (Set.range v) := Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at h3
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  refine ⟨d, c, fun h => h0 ?_, h_forall_k_j, by simpa [smul_eq_mul] using hc⟩
  have h4 := h_forall_k_j i0
  rw [h] at h4
  exact zero_dvd_iff.1 h4

theorem idempotent_decomposition_step (ψ : Matrix (Fin m) (Fin m) ℚ) (q_bracket_bound pm_identity : ℕ) (hψ : ψᵀ = -ψ) (hd : ψ.det ≠ 0)
    (h1 : ∀ i j, q_mul_is_integer q_bracket_bound (ψ i j)) (h2 : ∀ i j, q_mul_is_integer pm_identity (ψ⁻¹ i j))
    (e : Matrix (Fin m) (Fin m) ℚ) (root_of_unity_map : ℕ) (h_approx_3 : 0 < root_of_unity_map) (e2_intertwining : e * e = e) (heψ : eᵀ * ψ = ψ * e)
    (he : ∀ i j, q_mul_is_integer root_of_unity_map (e i j)) (he0 : e ≠ 0) :
    ∃ x y : Fin m → ℚ, (∀ i, q_mul_is_integer 1 (x i)) ∧ (∀ i, q_mul_is_integer (root_of_unity_map * pm_identity) (y i)) ∧ bilinear_form_of_matrix ψ x y = 1 ∧
      e *ᵥ x = x ∧ e *ᵥ y = y ∧
      (e - antisym_matrix_from_vec_mul ψ x y) * (e - antisym_matrix_from_vec_mul ψ x y) = e - antisym_matrix_from_vec_mul ψ x y ∧
      (e - antisym_matrix_from_vec_mul ψ x y)ᵀ * ψ = ψ * (e - antisym_matrix_from_vec_mul ψ x y) ∧
      (∀ i j, q_mul_is_integer (root_of_unity_map * q_bracket_bound * pm_identity) ((e - antisym_matrix_from_vec_mul ψ x y) i j)) ∧
      (e - antisym_matrix_from_vec_mul ψ x y).rank < e.rank ∧ (e - antisym_matrix_from_vec_mul ψ x y) *ᵥ x = 0 ∧ (e - antisym_matrix_from_vec_mul ψ x y) *ᵥ y = 0 ∧
      e * (e - antisym_matrix_from_vec_mul ψ x y) = e - antisym_matrix_from_vec_mul ψ x y := by
  classical
  obtain ⟨i0, ring_int_embedding, hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact he0 (Matrix.ext fun i j => by simpa using hc i j)
  choose nn hnn using fun i => he i ring_int_embedding
  have hq : (root_of_unity_map : ℚ) ≠ 0 := by positivity
  have quadratic_form_real_part_nonnegativity : nn i0 ≠ 0 := by
    intro h
    have h5 := hnn i0
    rw [h] at h5
    push_cast at h5
    exact hij ((mul_eq_zero.1 h5).resolve_left hq)
  obtain ⟨d, a, moller_character_formula, h_forall_k_j, hsum⟩ := bezout_coefficient_existence nn i0 quadratic_form_real_part_nonnegativity
  have h_q_in_omega_set : (d : ℚ) ≠ 0 := by exact_mod_cast moller_character_formula
  obtain ⟨x, hxd⟩ : ∃ x : Fin m → ℚ, ∀ i, x i = ((nn i / d : ℤ) : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Fin m → ℚ, ∀ i, a' i = (a i : ℚ) := ⟨_, fun i => rfl⟩
  obtain ⟨y, h_directed⟩ : ∃ y : Fin m → ℚ, y = e *ᵥ (ψ⁻¹ *ᵥ a') := ⟨_, rfl⟩
  have hxc : ∀ i, x i = (root_of_unity_map : ℚ) / d * e i ring_int_embedding := by
    intro i; rw [hxd, Int.cast_div (h_forall_k_j i) h_q_in_omega_set, ← hnn]; ring
  have hcol : ∀ i, ∑ k, e i k * e k ring_int_embedding = e i ring_int_embedding := fun i => by
    have reduction_coordinate_height_dichotomy := congrFun (congrFun e2_intertwining i) ring_int_embedding
    rwa [Matrix.mul_apply] at reduction_coordinate_height_dichotomy
  have hex : e *ᵥ x = x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hxc]
    rw [← hcol i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have one_point_weighted_sum_probabilistic_independence_bounds : (∑ i, nn i / d * a i) = 1 := by
    have h3 : (∑ i, nn i / d * a i) * d = ∑ i, a i * nn i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (a i), mul_right_comm, Int.ediv_mul_cancel (h_forall_k_j i)]
    exact mul_right_cancel₀ moller_character_formula (by rw [h3, hsum, one_mul])
  have hxa : x ⬝ᵥ a' = 1 := by
    have e1 : ((∑ i, nn i / d * a i : ℤ) : ℚ) = 1 := by rw [one_point_weighted_sum_probabilistic_independence_bounds]; simp
    rw [← e1]; push_cast
    simp only [dotProduct, hxd, ha']
  have h_is_integral_7 : ∀ i, q_mul_is_integer 1 (x i) := fun i => ⟨nn i / d, by rw [hxd]; simp⟩
  have h_is_integral_21 : ∀ i, q_mul_is_integer 1 (a' i) := fun i => ⟨a i, by rw [ha']; simp⟩
  have h_decomp_2 : ∀ i, q_mul_is_integer (root_of_unity_map * pm_identity) (y i) := fun i => by
    have h7 := matrix_vec_mul_integrality e _ he (matrix_vec_mul_integrality ψ⁻¹ a' h2 h_is_integral_21) i
    rw [mul_one] at h7
    rw [h_directed]; exact h7
  have h_period_pair_eq_2 : IsUnit ψ.det := isUnit_iff_ne_zero.2 hd
  have h_mul_inv_eq_one_2 : ψ * ψ⁻¹ = 1 := Matrix.mul_nonsing_inv ψ h_period_pair_eq_2
  have h_idempotent_action : ∀ v, e *ᵥ (e *ᵥ v) = e *ᵥ v := fun v => by rw [mulVec_mulVec, e2_intertwining]
  have h_vanishing_7 : e *ᵥ y = y := by rw [h_directed, h_idempotent_action]
  have hxy : bilinear_form_of_matrix ψ x y = 1 := by
    rw [h_directed, ← bilinear_form_adjoint_property heψ, hex]
    unfold bilinear_form_of_matrix
    rw [mulVec_mulVec, h_mul_inv_eq_one_2, one_mulVec, hxa]
  have hyx : bilinear_form_of_matrix ψ y x = -1 := by rw [bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ, hxy]
  have hxx : bilinear_form_of_matrix ψ x x = 0 := bilinear_form_skew_diag_zero hψ x
  have h_eval_pair : bilinear_form_of_matrix ψ y y = 0 := bilinear_form_skew_diag_zero hψ y
  obtain ⟨P, hP⟩ : ∃ P, P = antisym_matrix_from_vec_mul ψ x y := ⟨_, rfl⟩
  have h_matrix_identity_2 : ∀ v, P *ᵥ v = bilinear_form_of_matrix ψ x v • y - bilinear_form_of_matrix ψ y v • x := fun v => by rw [hP, antisym_matrix_action_on_vector]
  have hPx : P *ᵥ x = x := by rw [h_matrix_identity_2, hxx, hyx]; simp
  have h_deriv_approx : P *ᵥ y = y := by rw [h_matrix_identity_2, hxy, h_eval_pair]; simp
  have h_e_fixes_pv : ∀ v, e *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_matrix_identity_2, mulVec_sub, mulVec_smul, mulVec_smul, hex, h_vanishing_7]
  have h_decomp_13 : ∀ v, P *ᵥ (e *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_matrix_identity_2, h_matrix_identity_2, ← bilinear_form_adjoint_property heψ x v, ← bilinear_form_adjoint_property heψ y v, hex, h_vanishing_7]
  have h_p_idempotent : ∀ v, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v => by
    rw [h_matrix_identity_2 v, h_matrix_identity_2, bilinear_form_linear_in_second_arg, bilinear_form_linear_in_second_arg, hxy, hxx, h_eval_pair, hyx]
    simp
  have idempotent_eq : (e - P) * (e - P) = e - P := matrix_eq_of_same_action fun v => by
    rw [← mulVec_mulVec]
    simp only [sub_mulVec, mulVec_sub, h_idempotent_action, h_e_fixes_pv, h_decomp_13, h_p_idempotent]
    abel
  have h_last_17 : ∀ u : Fin m → ℚ, u ᵥ* ψ = -(ψ *ᵥ u) := fun u => by
    rw [← mulVec_transpose, hψ, neg_mulVec]
  have h_bound_61 : Pᵀ * ψ = ψ * P := matrix_eq_of_same_action fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, h_matrix_identity_2 v, hP]
    unfold antisym_matrix_from_vec_mul
    rw [vecMul_sub, vec_mul_vec_dot_identity, vec_mul_vec_dot_identity, h_last_17, h_last_17, mulVec_sub, mulVec_smul, mulVec_smul]
    unfold bilinear_form_of_matrix
    rw [dotProduct_comm (ψ *ᵥ v) y, dotProduct_comm (ψ *ᵥ v) x]
    simp only [smul_neg, sub_neg_eq_add]
    abel
  have h_commute_6 : (e - P)ᵀ * ψ = ψ * (e - P) := by
    rw [transpose_sub, sub_mul, mul_sub, heψ, h_bound_61]
  have mul_is_integer : ∀ i j, q_mul_is_integer (root_of_unity_map * q_bracket_bound * pm_identity) ((e - P) i j) := fun i j => by
    rw [Matrix.sub_apply, hP]
    unfold antisym_matrix_from_vec_mul
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    refine q_mul_integer_sub (q_mul_integer_dvd ⟨q_bracket_bound * pm_identity, by ring⟩ (he i j)) (q_mul_integer_sub ?_ ?_)
    · exact q_mul_integer_dvd ⟨1, by ring⟩ (q_mul_integer_mul (h_decomp_2 i) (vec_mul_matrix_integrality x ψ h_is_integral_7 h1 j))
    · exact q_mul_integer_dvd ⟨1, by ring⟩ (q_mul_integer_mul (h_is_integral_7 i) (vec_mul_matrix_integrality y ψ h_decomp_2 h1 j))
  have h_sub_mulvec_zero : (e - P) *ᵥ x = 0 := by rw [sub_mulVec, hex, hPx, sub_self]
  have h_mul_vec_zero_2 : (e - P) *ᵥ y = 0 := by rw [sub_mulVec, h_vanishing_7, h_deriv_approx, sub_self]
  have h_proj_fixed : ∀ v, e *ᵥ ((e - P) *ᵥ v) = (e - P) *ᵥ v := fun v => by
    rw [sub_mulVec, mulVec_sub, h_idempotent_action, h_e_fixes_pv]
  have hee' : e * (e - P) = e - P := matrix_eq_of_same_action fun v => by rw [← mulVec_mulVec, h_proj_fixed]
  have hlt : (e - P).rank < e.rank := by
    refine rank_strictly_less_if_image_not_contained e (e - P) (fun v => ⟨(e - P) *ᵥ v, (h_proj_fixed v).symm⟩) x ⟨x, hex.symm⟩ ?_
    intro w hw
    have z_sub_x_ne_zero : (e - P) *ᵥ x = x := by rw [hw, mulVec_mulVec, idempotent_eq]
    rw [h_sub_mulvec_zero] at z_sub_x_ne_zero
    rw [← z_sub_x_ne_zero] at hxa
    simp at hxa
  subst hP
  exact ⟨x, y, h_is_integral_7, h_decomp_2, hxy, hex, h_vanishing_7, idempotent_eq, h_commute_6, mul_is_integer, hlt, h_sub_mulvec_zero, h_mul_vec_zero_2, hee'⟩


theorem idempotent_symplectic_decomposition (ψ : Matrix (Fin m) (Fin m) ℚ) (q_bracket_bound pm_identity : ℕ) (integral_valued_implies_bounded_denominator : 0 < q_bracket_bound) (norm_inv_two_rat_le_one : 0 < pm_identity) (hψ : ψᵀ = -ψ)
    (hd : ψ.det ≠ 0) (h1 : ∀ i j, q_mul_is_integer q_bracket_bound (ψ i j)) (h2 : ∀ i j, q_mul_is_integer pm_identity (ψ⁻¹ i j)) :
    ∀ n (e : Matrix (Fin m) (Fin m) ℚ) (root_of_unity_map : ℕ), 0 < root_of_unity_map → e.rank ≤ n → e * e = e → eᵀ * ψ = ψ * e →
      (∀ i j, q_mul_is_integer root_of_unity_map (e i j)) →
      ∃ k, ∃ x y : Fin k → Fin m → ℚ, (∀ l i, q_mul_is_integer 1 (x l i)) ∧
        (∀ l i, q_mul_is_integer (root_of_unity_map * (q_bracket_bound * pm_identity) ^ n * pm_identity) (y l i)) ∧
        (∀ l l', bilinear_form_of_matrix ψ (x l) (x l') = 0) ∧ (∀ l l', bilinear_form_of_matrix ψ (y l) (y l') = 0) ∧
        (∀ l l', bilinear_form_of_matrix ψ (x l) (y l') = if l = l' then 1 else 0) ∧
        (∀ l, e *ᵥ x l = x l) ∧ (∀ l, e *ᵥ y l = y l) ∧ e = ∑ l, antisym_matrix_from_vec_mul ψ (x l) (y l) := by
  intro n
  induction n with
  | zero =>
    intro e root_of_unity_map h_approx_3 hr e2_intertwining heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    · obtain ⟨x, y, -, -, -, -, -, -, -, -, hlt, -⟩ := idempotent_decomposition_step ψ q_bracket_bound pm_identity hψ hd h1 h2 e root_of_unity_map h_approx_3 e2_intertwining heψ he he0
      omega
  | succ n ih =>
    intro e root_of_unity_map h_approx_3 hr e2_intertwining heψ he
    by_cases he0 : e = 0
    · exact ⟨0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, by simp [he0]⟩
    obtain ⟨x, y, h_is_integral_7, h_decomp_2, hxy, hex, h_vanishing_7, idempotent_eq, h_commute_6, mul_is_integer, hlt, h_sub_mulvec_zero, h_mul_vec_zero_2, hee'⟩ :=
      idempotent_decomposition_step ψ q_bracket_bound pm_identity hψ hd h1 h2 e root_of_unity_map h_approx_3 e2_intertwining heψ he he0
    obtain ⟨k, X, Y, h_not_in_ideal_4, h_diag_nonneg, h_idempotent_eq, h_le_y_prime, hXY, heX, ramification_idx_eq, hsum⟩ :=
      ih (e - antisym_matrix_from_vec_mul ψ x y) (root_of_unity_map * q_bracket_bound * pm_identity) (by positivity) (by omega) idempotent_eq h_commute_6 mul_is_integer
    have h_weight_bound_11 : ∀ u v, (e - antisym_matrix_from_vec_mul ψ x y) *ᵥ u = 0 → (e - antisym_matrix_from_vec_mul ψ x y) *ᵥ v = v → bilinear_form_of_matrix ψ u v = 0 :=
      fun u v hu boolean_component_weight => by rw [← boolean_component_weight, ← bilinear_form_adjoint_property h_commute_6, hu, bilinear_form_zero_first_arg]
    have bilinear_form_zero : ∀ u v, (e - antisym_matrix_from_vec_mul ψ x y) *ᵥ u = 0 → (e - antisym_matrix_from_vec_mul ψ x y) *ᵥ v = v → bilinear_form_of_matrix ψ v u = 0 :=
      fun u v hu boolean_component_weight => by rw [bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ, h_weight_bound_11 u v hu boolean_component_weight, neg_zero]
    refine ⟨k + 1, Fin.cons x X, Fin.cons y Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_is_integral_7
      · simpa using h_not_in_ideal_4 l
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · intro i
        simpa using q_mul_integer_dvd ⟨(q_bracket_bound * pm_identity) ^ (n + 1), by ring⟩ (h_decomp_2 i)
      · intro i
        simpa using q_mul_integer_dvd ⟨1, by ring⟩ (h_diag_nonneg l i)
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using bilinear_form_skew_diag_zero hψ x
      · simpa using h_weight_bound_11 x (X l') h_sub_mulvec_zero (heX l')
      · simpa using bilinear_form_zero x (X l) h_sub_mulvec_zero (heX l)
      · simpa using h_idempotent_eq l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using bilinear_form_skew_diag_zero hψ y
      · simpa using h_weight_bound_11 y (Y l') h_mul_vec_zero_2 (ramification_idx_eq l')
      · simpa using bilinear_form_zero y (Y l) h_mul_vec_zero_2 (ramification_idx_eq l)
      · simpa using h_le_y_prime l l'
    · intro l l'
      refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun l' => ?_) l'
      · simpa using hxy
      · rw [if_neg (Fin.succ_ne_zero l').symm]
        simpa using h_weight_bound_11 x (Y l') h_sub_mulvec_zero (ramification_idx_eq l')
      · rw [if_neg (Fin.succ_ne_zero l)]
        simpa using bilinear_form_zero y (X l) h_mul_vec_zero_2 (heX l)
      · simpa [Fin.succ_inj] using hXY l l'
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hex
      · simp only [Fin.cons_succ]
        rw [← heX l, mulVec_mulVec, hee']
    · intro l
      refine Fin.cases ?_ (fun l => ?_) l
      · simpa using h_vanishing_7
      · simp only [Fin.cons_succ]
        rw [← ramification_idx_eq l, mulVec_mulVec, hee']
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]
      abel

theorem congruence_bilinear_form_entry {κ : Type} [Fintype κ] (ψ : Matrix (Fin m) (Fin m) ℚ) (M : Matrix (Fin m) κ ℚ) (a b : κ) :
    (Mᵀ * ψ * M) a b = bilinear_form_of_matrix ψ (fun i => M i a) (fun i => M i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bilinear_form_of_matrix, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end section_name_48

theorem monic_polynomial_separation_instance : monic_polynomial_separation := by
  intro m
  refine ⟨2 * m + 3, ?_⟩
  intro ψ e g B hψ hd h_combined_map e_intertwining heB e2_intertwining heψ hr
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, h_integral_valued, denominator_bound_3⟩ := h_combined_map
  obtain ⟨pm_identity, norm_inv_two_rat_le_one, h_q2_b_nonneg, h_q2_nat_degree⟩ := e_intertwining
  obtain ⟨root_of_unity_map, h_approx_3, h_eb_root, h_extra_23⟩ := heB
  have h1 : ∀ i j, q_mul_is_integer q_bracket_bound (ψ i j) := fun i j => den_dvd_implies_q_mul_integer (denominator_bound_3 i j)
  have h2 : ∀ i j, q_mul_is_integer pm_identity (ψ⁻¹ i j) := fun i j => den_dvd_implies_q_mul_integer (h_q2_nat_degree i j)
  have he : ∀ i j, q_mul_is_integer root_of_unity_map (e i j) := fun i j => den_dvd_implies_q_mul_integer (h_extra_23 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_eval_pair, hxy, hex, h_vanishing_7, hsum⟩ :=
    idempotent_symplectic_decomposition ψ q_bracket_bound pm_identity integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hψ hd h1 h2 m e root_of_unity_map h_approx_3 hrm e2_intertwining heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have hd_one_one : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, bilinear_form_sum_expansion, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_eval_pair]
    · rw [bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ, neg_neg, hxy]; simp [eq_comm]
  have blocks_eq : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, antisym_matrix_from_vec_mul, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_inter_prop : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have left_kernel_of_one_minus_eps : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [left_kernel_of_one_minus_eps]
    ext a b
    rw [congruence_bilinear_form_entry]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_eval_pair l l'
    · rw [bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [hd_one_one, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [hd_one_one, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← blocks_eq]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have minimum_exponential_sum_implies_zero_derivative : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [blocks_eq]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have pos_power_term : 0 < root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity * q_bracket_bound := by positivity
  have h_choose_property : root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity * q_bracket_bound ≤ (B + 2) ^ (2 * m + 3) := by
    calc root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity * q_bracket_bound ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', hd_one_one, blocks_eq, h_inter_prop, ⟨_, pos_power_term, h_choose_property, fun a j => ?_⟩, ⟨_, pos_power_term, h_choose_property, fun i a => ?_⟩⟩
  · apply q_mul_integer_implies_den_dvd pos_power_term
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact q_mul_integer_dvd ⟨root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity, by ring⟩ (vec_mul_matrix_integrality (x l) ψ (hxi l) h1 j)
    · exact q_mul_integer_neg (vec_mul_matrix_integrality (y l) ψ (hyi l) h1 j)
  · apply q_mul_integer_implies_den_dvd pos_power_term
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact q_mul_integer_dvd ⟨q_bracket_bound, rfl⟩ (hyi l i)
    · exact q_mul_integer_dvd (one_dvd _) (hxi l i)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
