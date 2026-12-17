import Proofs.teichmuller_matrix_approximation
import Proofs.witt_vector_elementary_matrix

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace good_matrix_transvection_decomposition

variable {p : ℕ} [Fact p.Prime]

theorem unit_det_implies {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (witt_vector_over_Zp p)}
    (hM : IsUnit M.det) : matrix_submodule_retraction M := by
  have det_bound_divisibility : IsUnit ((WittVector.constantCoeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 det_bound_divisibility)
  unfold matrix_submodule_retraction
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem diagonal_unit_determinant {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → witt_vector_over_Zp p}
    (hd : ∀ r, IsUnit (d r)) :
    matrix_submodule_retraction (Matrix.diagonal d) :=
  unit_det_implies (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem congruent_one_mod_p_is_unit {v : witt_vector_over_Zp p} (boolean_component_weight : (p : witt_vector_over_Zp p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := boolean_component_weight
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem monotone_decreasing_good_matrix_transvection_decomposition {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : tag_of f (m + c) ≤ tag_of f m := by
  unfold tag_of
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_row_update {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : witt_vector_over_Zp p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (witt_vector_over_Zp p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → witt_vector_over_Zp p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hensel_lift_result : l = y
      · subst hensel_lift_result; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hensel_lift_result, Ne.symm hl, Ne.symm hensel_lift_result]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def diag_transvection_vector {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (witt_vector_over_Zp p)ˣ) : ρ → witt_vector_over_Zp p :=
  fun r => if r = x then (v : witt_vector_over_Zp p) else if r = y then ((v⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) else 1

theorem diagonal_as_transvection_product {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (witt_vector_over_Zp p)ˣ) :
    Matrix.diagonal (diag_transvection_vector x y v) = Matrix.transvection x y (v : witt_vector_over_Zp p) *
      (Matrix.transvection y x (-((v⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p)) *
          (Matrix.transvection x y (v : witt_vector_over_Zp p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : witt_vector_over_Zp p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have boolean_component_weight : (v : witt_vector_over_Zp p) * ((v⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, diag_transvection_vector,
          Matrix.diagonal_apply]
    by_cases rank_subset_le : l = x
    · rw [rank_subset_le]; simp [hxy.symm]
    · by_cases hensel_lift_result : l = y
      · rw [hensel_lift_result]; simp [hxy, boolean_component_weight]
      · simp [Ne.symm rank_subset_le, Ne.symm hensel_lift_result]
  · by_cases hhy_2 : r = y
    · rw [hhy_2]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, diag_transvection_vector,
            Matrix.diagonal_apply]
      by_cases rank_subset_le : l = x
      · rw [rank_subset_le]; simp [hxy.symm]
      · by_cases hensel_lift_result : l = y
        · rw [hensel_lift_result]; simp [hxy, hxy.symm]
        · simp [Ne.symm rank_subset_le, Ne.symm hensel_lift_result]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hhy_2,
        diag_transvection_vector, Matrix.diagonal_apply, Matrix.one_apply, hrx, hhy_2, ite_false]

section good_matrix_predicate

variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def good_matrix_predicate (M : Matrix ρ ρ (witt_vector_over_Zp p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) → ξ E M b = ζ E b

def invariant_under_unit_matrix_good_matrix_transvection_decomposition : Prop :=
  ∀ M : Matrix ρ ρ (witt_vector_over_Zp p), good_matrix_predicate ζ ξ b M →
      ∀ (Z : ρ → product_finite_type → ZMod (p ^ n)) (w : Matrix ρ ρ (witt_vector_over_Zp p)),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ξ Z (M * w) b = ξ Z w b

def teichmuller_row_update_invariance : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), x ≠ y →
    (∀ m, tag_of (fun j => b (x, j)) (m + c) ≤ tag_of (fun j => b (y, j)) m) →
    ∀ E : ρ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (witt_vector_over_Zp p)).updateRow x (Pi.single x (1 : witt_vector_over_Zp p) +
        ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : witt_vector_over_Zp p) : ρ → witt_vector_over_Zp p))) b = ζ E b

variable {ζ ξ b}

theorem identity_is_good (h : xi_structure ζ ξ) : good_matrix_predicate ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem good_matrix_predicate.mul (hR : invariant_under_unit_matrix_good_matrix_transvection_decomposition ζ ξ b) {M M' : Matrix ρ ρ (witt_vector_over_Zp p)} (hM : good_matrix_predicate ζ ξ b M)
    (hM' : good_matrix_predicate ζ ξ b M') : good_matrix_predicate ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (unit_det_implies hM'.1)]; exact hM'.2 E hE⟩

theorem good_matrix_predicate.integral_approx_single_modulus (h : xi_structure ζ ξ) {M M' : Matrix ρ ρ (witt_vector_over_Zp p)} (hM : good_matrix_predicate ζ ξ b M)
    (det_bound_divisibility : IsUnit M'.det)
    (hc : ∀ x y, (p : witt_vector_over_Zp p) ^ n ∣ M x y - M' x y) : good_matrix_predicate ζ ξ b M' :=
  ⟨det_bound_divisibility, fun E hE => (h.congr E M M' b hE (unit_det_implies hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem transvection_with_teichmuller_satisfies_property (hS : teichmuller_row_update_invariance ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : good_matrix_predicate ζ ξ b (Matrix.transvection x y
        ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [transvection_row_update hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact monotone_decreasing_good_matrix_transvection_decomposition _ m c) E hE

theorem transvection_satisfies_property (h : xi_structure ζ ξ) (hR : invariant_under_unit_matrix_good_matrix_transvection_decomposition ζ ξ b) (hS : teichmuller_row_update_invariance ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : witt_vector_over_Zp p) :
        good_matrix_predicate ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : witt_vector_over_Zp p,
      good_matrix_predicate ζ ξ b (Matrix.transvection x y ((p : witt_vector_over_Zp p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (identity_is_good h).integral_approx_single_modulus h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                                                          isUnit_one) fun r l => ?_
    have hdvd : (p : witt_vector_over_Zp p) ^ n ∣ (p : witt_vector_over_Zp p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := teichmuller_unit_factorization.p_divides_zero_coeff_witt_vector
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : witt_vector_over_Zp p) ^ j * s =
        (p : witt_vector_over_Zp p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : witt_vector_over_Zp p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (transvection_with_teichmuller_satisfies_property hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem diagonal_transvection_pair_satisfies_property (h : xi_structure ζ ξ) (hR : invariant_under_unit_matrix_good_matrix_transvection_decomposition ζ ξ b) (hS : teichmuller_row_update_invariance ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (witt_vector_over_Zp p)ˣ) :
        good_matrix_predicate ζ ξ b (Matrix.diagonal (diag_transvection_vector x y v)) := by
  have T := transvection_satisfies_property h hR hS hxy hb
  have T' := transvection_satisfies_property h hR hS hxy.symm fun j => (hb j).symm
  rw [diagonal_as_transvection_product hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem product_of_diagonal_satisfies_property (h : xi_structure ζ ξ) (hR : invariant_under_unit_matrix_good_matrix_transvection_decomposition ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → witt_vector_over_Zp p)
    (hf : ∀ k ∈ s, good_matrix_predicate ζ ξ b (Matrix.diagonal (f k))) :
    good_matrix_predicate ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using identity_is_good h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end good_matrix_predicate

section Points

variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n}

def quadratic_form_sum_good_matrix_transvection_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ (β, j) (β, j') * a (β, j')

def extend_by_zero_sum {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def scale_copies_by_t {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def extend_weight_by_index {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem xi_at_zero_is_zero (aeval_scaling_homogeneous_norm_and_integral_dependence : homogeneous_property_def ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix ρ A (witt_vector_over_Zp p)) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    (hw : matrix_submodule_retraction w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := aeval_scaling_homogeneous_norm_and_integral_dependence Z w 0 0 morphism_evaluation_at_points hw
    _ = 0 := zero_smul' _

theorem xi_invariant_under_embedding_agreement (hsub : submatrix_invariance_witt_vector_teichmuller_main_properties ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → product_finite_type → ZMod (p ^ n)) {w w' : Matrix ρ A (witt_vector_over_Zp p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω)) (hw : matrix_submodule_retraction w) (hw' : matrix_submodule_retraction w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (height_bound_bilinear : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (height_bound_bilinear t) l
  exact (hsub Z w e b morphism_evaluation_at_points hw hb).trans ((congrArg (fun M => ξ Z M _) aeval_homogeneous_scaling_span_integrality_transcendence).trans
      (hsub Z w' e b morphism_evaluation_at_points hw' hb).symm)

theorem xi_diagonal_sum_elim_reduces (h : xi_structure ζ ξ) (hsub : submatrix_invariance_witt_vector_teichmuller_main_properties ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → product_finite_type → ZMod (p ^ n)) (V : B → product_finite_type → ZMod (p ^ n))
        (hE : uniform_random_variable (fun ω α => E α ω))
    (h_proper_analytic_6 : uniform_random_variable (fun ω α => Sum.elim E V α ω)) {d : σ → witt_vector_over_Zp p} {g : B → witt_vector_over_Zp p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (extend_by_zero_sum a) =
        ξ E (Matrix.diagonal d) a := by
  have main_theorem_assembly_3 : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ h_proper_analytic_6 (diagonal_unit_determinant main_theorem_assembly_3)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : uniform_random_variable (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have pullback_pos_def_instance := h.pull (Sum.elim E V) L (Matrix.diagonal d) a h_proper_analytic_6 hLU (diagonal_unit_determinant hd)
  simp only [hLE] at pullback_pos_def_instance
  refine (Eq.trans ?_ pullback_pos_def_instance.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem bilinear_form_expansion_measure_minkowski_constructions_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [measure_minkowski_constructions.inner_product_of_up_maps_formula, Ne.symm hr']]

theorem double_sum_identity_good_matrix_transvection_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (scale_copies_by_t (B := Fin N) a t x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula (σ ⊕ σ × Fin N) n κ x y *
      scale_copies_by_t (B := Fin N) a t y = (t : ℝ) ^ 2 * N * quadratic_form_sum_good_matrix_transvection_decomposition κ a := by
  rw [bilinear_form_expansion_measure_minkowski_constructions_2, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [scale_copies_by_t, quadratic_form_sum_good_matrix_transvection_decomposition, measure_minkowski_constructions.inner_product_of_up_maps_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem diagonal_congruence_at_point {ρ : Type} [DecidableEq ρ] {f f' : ρ → witt_vector_over_Zp p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem sum_sq_le_two_sum_sq (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem dist_sq_bound_symmetric {κ : ℝ} (h : xi_structure ζ ξ) (bound_add_diophantine_approximation_bounds_7 : additive_property_def ξ) (aeval_scaling_homogeneous_norm_and_integral_dependence : homogeneous_property_def ξ)
    (hsub : submatrix_invariance_witt_vector_teichmuller_main_properties ξ)
    (gram_det_result : bilinear_form_property_witt_vector_teichmuller_main_properties ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        invariant_under_unit_matrix_good_matrix_transvection_decomposition ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), teichmuller_row_update_invariance ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → witt_vector_over_Zp p}
    (hE : uniform_random_variable (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * quadratic_form_sum_good_matrix_transvection_decomposition κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.exists_independent_single_family (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → witt_vector_over_Zp p := fun r => (((hu r.1).unit⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) with def_g_def
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : matrix_submodule_retraction (Matrix.diagonal (Sum.elim u g)) :=
    diagonal_unit_determinant fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : matrix_submodule_retraction (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (witt_vector_over_Zp p)) :=
      unit_det_implies (by simp)
  have h_indicator_eval : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extend_weight_by_index a i) =
      ξ (Sum.elim E V) 1 (extend_weight_by_index a i) := by
    intro i
    have hk := product_of_diagonal_satisfies_property (b := extend_weight_by_index a i) h (hR _) Finset.univ
      (fun β => diag_transvection_vector (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => diagonal_transvection_pair_satisfies_property h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [extend_weight_by_index]) _)
    refine (xi_invariant_under_embedding_agreement hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (unit_det_implies hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [extend_weight_by_index, hi]
    · rintro (β | β) <;> refine diagonal_congruence_at_point ?_ <;>
        simp [diag_transvection_vector, Finset.prod_ite_eq, def_g_def, Function.Embedding.sumMap]
  have cubic_diophantine_bound_for_helper_fn : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, extend_weight_by_index a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, extend_weight_by_index a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (xi_at_zero_is_zero aeval_scaling_homogeneous_norm_and_integral_dependence _ _ hV hUf).trans (xi_at_zero_is_zero aeval_scaling_homogeneous_norm_and_integral_dependence _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (bound_add_diophantine_approximation_bounds_7 _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (h_indicator_eval i) ih).trans
          (bound_add_diophantine_approximation_bounds_7 _ _ _ _ hV h1f).symm)
  have h_sieve_weight : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, extend_weight_by_index a i =
      extend_by_zero_sum a + scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [extend_weight_by_index, extend_by_zero_sum, scale_copies_by_t, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [extend_weight_by_index, extend_by_zero_sum, scale_copies_by_t, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (extend_by_zero_sum a + scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (extend_by_zero_sum a + scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← h_sieve_weight]
    exact (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ _ _ hV hUf).trans ((congrArg _ (cubic_diophantine_bound_for_helper_fn Finset.univ)).trans
        (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ _ _ hV h1f).symm)
  have height_product_bound_height_invariance_and_dependence : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extend_by_zero_sum a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (extend_by_zero_sum a) ⊞₂ ξ (Sum.elim E V) 1
          (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (bound_add_diophantine_approximation_bounds_7 _ _ _ _ hV hUf).symm.trans (heq.trans (bound_add_diophantine_approximation_bounds_7 _ _ _ _ hV h1f))
  have hX := xi_diagonal_sum_elim_reduces h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (witt_vector_over_Zp p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : witt_vector_over_Zp p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (extend_by_zero_sum a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (extend_by_zero_sum a)) h1).trans
      ((xi_diagonal_sum_elim_reduces h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (witt_vector_over_Zp p), matrix_submodule_retraction w →
      norm_from_origin (ξ (Sum.elim E V) w (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
                       1 / N * quadratic_form_sum_good_matrix_transvection_decomposition κ a := by
    intro w hw
    rw [← inner_product_identities.dist_self_eq_norm_sq]
    refine (gram_det_result _ _ _ _ hV hw).trans ((double_sum_identity_good_matrix_transvection_decomposition κ a N _).trans ?_)
    have term_uohczk : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      norm_from_origin (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
                       (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        norm_from_origin (ξ (Sum.elim E V) 1 (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (extend_by_zero_sum a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [dist_self_add_eq_norm, height_product_bound_height_invariance_and_dependence, dist_comm, dist_self_add_eq_norm]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (norm_from_origin (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          norm_from_origin (ξ (Sum.elim E V) 1 (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (norm_from_origin (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          norm_from_origin (ξ (Sum.elim E V) 1 (scale_copies_by_t (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                           sum_sq_le_two_sum_sq _ _
    _ = 4 * quadratic_form_sum_good_matrix_transvection_decomposition κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end good_matrix_transvection_decomposition

open good_matrix_transvection_decomposition in
theorem main_theorem_8 : good_matrix_transvection_decomposition := by
  intro h_intro_6 analytic_bound hSub h_weight_bound_4 valuation_shift hTU hTS p _ _ W n ζ ξ κ hn hp2 hex h_g_d_c hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, h_nonneg_invariance⟩ := analytic_bound h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      dist_sq_bound_symmetric h_g_d_c hAdd h_nonneg_invariance (hSub h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT)
    (h_weight_bound_4 h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT) 
    (fun b M hM Z w morphism_evaluation_at_points hw => valuation_shift h_intro_6 p W n ζ ξ κ hn hp2 hex h_g_d_c hT M b hM.1 hM.2 Z w morphism_evaluation_at_points hw)
    (fun b x y c t hxy hl E' h_k_exists => hTS h_intro_6 valuation_shift hTU p W n ζ ξ κ hn hp2 hex h_g_d_c hT E' b x y c t
        hxy h_k_exists hl)
    E a hE (fun β => congruent_one_mod_p_is_unit (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * quadratic_form_sum_good_matrix_transvection_decomposition κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have modular_difference_expression_derivative : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ modular_difference_expression_derivative] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
