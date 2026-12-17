import Proofs.bilinear_symmetric_projection
import Proofs.lifted_set_symplectic
import Proofs.linear_map_frechet_deriv
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem alg_hom_maps_into_submodule {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ extend_scalars_submodule_theta_series_lie_algebra K U) :
    ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro l
    convert U.smul_mem (l 1) hA using 1
    ext i j
    change l ((A i j : ℚ) : K) = l 1 * A i j
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
  | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact U.zero_mem
  | add x y _ _ hx hy => intro l; rw [Matrix.map_add _ (map_add l)]; exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
theorem submodule_membership_via_rat_maps [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
    (h : ∀ l : K →ₗ[ℚ] ℚ, (Y.map l).map (Rat.cast : ℚ → K) ∈ W) : Y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
      b i • (Y.map (b.coord i)).map (Rat.cast : ℚ → K) := by
    ext p q
    conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply]
    rw [Matrix.sum_apply, Finsupp.sum_of_support_subset (b.repr (Y p q))
      (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (p, q)))
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm]; rfl
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _)
theorem map_l_commutes_with_rat_matrix_mul [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_l_commutes_with_rat_matrix_mul_right [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem int_matrix_map_mul_gaussian_theta_transformations [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem int_matrix_map_sub (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem cast_mem_extend_scalars_iff {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ extend_scalars_submodule_theta_series_lie_algebra K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem span_le_of_cast_in_submodule {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : extend_scalars_submodule_theta_series_lie_algebra K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem span_element_cast_in_submodule {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem real_matrix_lifts_to_complex {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) : real_cast_bound_at_level Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U :=
  submodule_membership_via_rat_maps _ _ fun l => cast_mem_extend_scalars_iff (alg_hom_maps_into_submodule h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem complexify_preserves_matrix_mul {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B :=
  Matrix.map_mul (f := ofRealHom)
theorem map_sub_distributive {m n : Type} (A B : Matrix m n ℝ) : real_cast_bound_at_level (A - B) = real_cast_bound_at_level A - real_cast_bound_at_level B := Matrix.map_sub _ ofReal_sub _ _
theorem map_rat_cast_idempotent {m n : Type} (A : Matrix m n ℚ) : real_cast_bound_at_level (A.map Rat.cast) = A.map Rat.cast := by ext; simp [real_cast_bound_at_level]
theorem exists_rat_linear_map_to_rat : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective 
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem map_additive_commutes_right_J {m : Type} (f : R →+ R') (x : Matrix m (fin_g_coproduct g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem map_additive_commutes_left_J {m : Type} (f : R →+ R') (x : Matrix (fin_g_coproduct g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem antisymmetric_map (f : R →+ R') {a : matrix_over g R} (h : anti_commutes_with_J a) : anti_commutes_with_J (a.map f) := by
  have h1 := congrArg (fun x : matrix_over g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), map_additive_commutes_right_J, map_additive_commutes_left_J, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem map_ring_hom_special_eigenspace_transform_2 (f : R →+ R') (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) :
    (submodule_of_sub c a v S).map f = submodule_of_sub (f c) (a.map f) (v.map f) (S.map f) := by
  have h := map_additive_commutes_right_J f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  simp only [submodule_of_sub, fromBlocks_2, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure (g : ℕ) (R : Type) [Field R] : Submodule R (matrix_over g R) where
  carrier := {a | anti_commutes_with_J a}
  zero_mem' := by simp [anti_commutes_with_J]
  add_mem' := fun {x y} (hx : anti_commutes_with_J x) (hy : anti_commutes_with_J y) => by
    change anti_commutes_with_J _
    unfold anti_commutes_with_J at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : anti_commutes_with_J x) => by
    change anti_commutes_with_J _
    unfold anti_commutes_with_J at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem zero_is_central : anti_commutes_with_J (0 : matrix_over g R) := (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).zero_mem
theorem antisym_adjoint_relation {a : matrix_over g R} (h : anti_commutes_with_J a) (x y : is_product_function g r R) : make_tuple (a * x) y = -make_tuple x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [make_tuple, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem bracket_right_zero (x : is_product_function g r R) : make_tuple x 0 = 0 := (bilinear_form_from_column R x).map_zero
theorem bracket_left_zero (x : is_product_function g r R) : make_tuple 0 x = 0 := (bilinear_form_from_column R).map_zero₂ x
theorem mk_zero_x : submodule_of_sub (0 : R) (0 : matrix_over g R) (0 : is_product_function g r R) 0 = 0 := by simp [submodule_of_sub, fromBlocks_2]
def tuple_to_linear_map (m1 : seminorm_axioms) (R : Type) [Field R] : (R × matrix_over g R × is_product_function g r R × neighborhood_structure r R) →ₗ[R] matrix_over (g + r) R where
  toFun p := submodule_of_sub p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [mk_zero_x] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : seminorm_axioms) (c c' : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : neighborhood_structure r R)
include m1
theorem tuple_add : submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') :=
  ((tuple_to_linear_map m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem tuple_sub : submodule_of_sub c a v S - submodule_of_sub c' a' v' S' = submodule_of_sub (c - c') (a - a') (v - v') (S - S') :=
  ((tuple_to_linear_map m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem tuple_smul (t : R) : t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) :=
  ((tuple_to_linear_map m1 R).map_smul t (c, a, v, S)).symm
theorem of_eq_b : submatrix_top_left_sum_type (submodule_of_sub c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem bracket_is_symmetric : (make_tuple v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem tuple_eq_iff (h : submodule_of_sub c a v S = submodule_of_sub c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem bracket_formula (h : anti_commutes_with_J a) (h' : anti_commutes_with_J a') : submodule_of_sub c a v S * submodule_of_sub c' a' v' S' - submodule_of_sub c' a' v' S' * submodule_of_sub c a v S =
    submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem center_construction_commutator_zero_cocycle (h : anti_commutes_with_J a) (h' : anti_commutes_with_J a') : submodule_of_sub 0 a v S * submodule_of_sub 0 a' v' S' - submodule_of_sub 0 a' v' S' * submodule_of_sub 0 a v S =
    submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v) (make_tuple v v') := by
  rw [bracket_formula m1 h h']; simp
end

theorem toC_rational (c : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) :
    theta_series_lie_algebra.toC (submodule_of_sub c a v S) = submodule_of_sub (c : ℂ) (theta_series_lie_algebra.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  map_ring_hom_special_eigenspace_transform_2 (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem toC_preserves_integrality {a : matrix_over g ℚ} (h : anti_commutes_with_J a) : anti_commutes_with_J (theta_series_lie_algebra.toC a) := antisymmetric_map (Rat.castHom ℂ).toAddMonoidHom h
theorem span_le_iff {𝔩 : Lie g} (W : Submodule ℂ (matrix_over g ℂ)) (h : ∀ A ∈ 𝔩, theta_series_lie_algebra.toC A ∈ W) : theta_series_lie_algebra.cons_bit 𝔩 ≤ W :=
  span_le_of_cast_in_submodule (U := 𝔩.toSubmodule) W h
theorem toC_mem_complex_span {𝔩 : Lie g} {A : matrix_over g ℚ} (h : A ∈ 𝔩) : theta_series_lie_algebra.toC A ∈ theta_series_lie_algebra.cons_bit 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem map_le_map_mulVecLin {𝔩 : Lie g} {Y : matrix_over g ℂ} (h : Y ∈ theta_series_lie_algebra.cons_bit 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  alg_hom_maps_into_submodule (U := 𝔩.toSubmodule) h l
theorem real_lie_element_mem_complex_span {𝔩 : Lie g} {Y : matrix_over g ℝ} (h : Y ∈ real_span_lie 𝔩) : real_cast_bound_at_level Y ∈ theta_series_lie_algebra.cons_bit 𝔩 := real_matrix_lifts_to_complex (U := 𝔩.toSubmodule) h
theorem toC_mul_real_matrices (A B : matrix_over g ℚ) : theta_series_lie_algebra.toC (A * B) = theta_series_lie_algebra.toC A * theta_series_lie_algebra.toC B := int_matrix_map_mul_gaussian_theta_transformations A B
theorem toC_sub_real_matrices (A B : matrix_over g ℚ) : theta_series_lie_algebra.toC (A - B) = theta_series_lie_algebra.toC A - theta_series_lie_algebra.toC B := int_matrix_map_sub A B
theorem complex_span_elements_integral {𝔩 : Lie g} (h : matrix_quadratic_form_bounds.anti_commuting_with_J 𝔩) {a : matrix_over g ℂ} (ha : a ∈ theta_series_lie_algebra.cons_bit 𝔩) : anti_commutes_with_J a :=
  span_le_iff (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℂ) (fun A hA => toC_preserves_integrality (h A hA)) ha
theorem bilinear_on_spans {𝔩 : Lie g} {a z : matrix_over g ℂ} (ha : a ∈ theta_series_lie_algebra.cons_bit 𝔩) (hz : z ∈ theta_series_lie_algebra.cons_bit 𝔩) : a * z - z * a ∈ theta_series_lie_algebra.cons_bit 𝔩 := by
  refine span_le_iff ((theta_series_lie_algebra.cons_bit 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine span_le_iff ((theta_series_lie_algebra.cons_bit 𝔩).comap (LinearMap.mulLeft ℂ (theta_series_lie_algebra.toC A) - LinearMap.mulRight ℂ (theta_series_lie_algebra.toC A)))
    (fun B hB => ?_) hz
  change theta_series_lie_algebra.toC A * theta_series_lie_algebra.toC B - theta_series_lie_algebra.toC B * theta_series_lie_algebra.toC A ∈ theta_series_lie_algebra.cons_bit 𝔩
  rw [← toC_mul_real_matrices, ← toC_mul_real_matrices, ← toC_sub_real_matrices]
  exact toC_mem_complex_span (𝔩.lie_mem hA hB)
def exists_commute {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem mem_iff_ad_zero {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ exists_commute z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem symmetric_element_satisfies_property {τ : triplet_structure g} (h : τ.IsSymm) : anti_commutes_with_J (real_cast_bound_at_level (cast_to_complex τ)) := by
  refine antisymmetric_map ofRealHom.toAddMonoidHom (a := cast_to_complex τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [anti_commutes_with_J, cast_to_complex, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem dual_map_difference {G : ℕ} (T : triplet_structure G) : tau_matrix T * extract_row_from_torus T = 0 := by simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]
theorem eigenvalue_iff_charpoly_root {T : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) (y : matrix_over (g + r) ℂ) :
    ev T y = 0 ↔ (to_onnf_abbrev T - I • 1) * y * (to_onnf_abbrev T + I • 1) = 0 := by
  have u : IsUnit (lifted_char_poly_eval T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : triplet_structure (g + r), lifted_char_poly_eval T * fromRows k (0 : triplet_structure (g + r)) = extract_row_from_torus T * k := fun k => by
    rw [lifted_char_poly_eval, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : triplet_structure (g + r)), (to_onnf_abbrev T + t • (1 : matrix_over (g + r) ℂ)) * (lifted_char_poly_eval T * fromRows a b) =
      lifted_char_poly_eval T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, to_onnf_abbrev, Matrix.mul_assoc,
      ← Matrix.mul_assoc (lifted_char_poly_eval T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (fin_g_coproduct (g + r)) (Fin (g + r)) ℂ,
      M = lifted_char_poly_eval T * fromRows ((lifted_char_poly_eval T)⁻¹ * M).toRows₁ ((lifted_char_poly_eval T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have inv_gamma_mul_eq_one : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change tau_matrix T * y * extract_row_from_torus T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * extract_row_from_torus T = extract_row_from_torus T * (y * extract_row_from_torus T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * extract_row_from_torus T = M at h0 ⊢
      rw [← fromRows_toRows M, tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [extract_row_from_torus, fromRows_mul, Matrix.one_mul]
    have h2 : (to_onnf_abbrev T + -I • (1 : matrix_over (g + r) ℂ)) * (y * extract_row_from_torus T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (fin_g_coproduct (g + r)) (Fin (g + r)) ℂ, 
        (to_onnf_abbrev T + -I • (1 : matrix_over (g + r) ℂ)) * y * (to_onnf_abbrev T + I • (1 : matrix_over (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (to_onnf_abbrev T + -I • 1) * y * (to_onnf_abbrev T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : matrix_over (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : matrix_over (g + r) ℂ => X * (lifted_char_poly_eval T * fromRows (1 : triplet_structure (g + r)) (0 : triplet_structure (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right inv_gamma_mul_eq_one,
      d (y * extract_row_from_torus T), e] at h1
    have h2 := congrArg (fun X : Matrix (fin_g_coproduct (g + r)) (Fin (g + r)) ℂ => (lifted_char_poly_eval T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (lifted_char_poly_eval T)⁻¹ (lifted_char_poly_eval T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 inv_gamma_mul_eq_one)] at h2
    rw [Matrix.mul_assoc, d (y * extract_row_from_torus T), h2.2, hR, ← Matrix.mul_assoc, dual_map_difference, Matrix.zero_mul]
theorem shifted_operator_product_zero {T : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) : (to_onnf_abbrev T - I • 1) * (to_onnf_abbrev T + I • 1) = 0 := by
  have h1 := (eigenvalue_iff_charpoly_root h 1).1 (by rw [ev, Matrix.mul_one]; exact dual_map_difference T)
  rwa [Matrix.mul_one] at h1

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
