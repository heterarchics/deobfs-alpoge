import Mathlib
import Proofs.idempotent_filtration_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex NumberField almost_complex_lattice_automorphic.lie_adjugation_intertwining
open frobenius_lift_framework (rule_entry map_int_to_rat)
open E (vector_field_and_frame_conditions submodule_extension_structure theta_linear_map)
open almost_complex_lattice_automorphic.Lie (is_good_transform commutator_x)
open Polynomial

section h_section_48
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]

theorem ad_add_e7_padic_matrix_and_dense_action (x y : vec_2 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_smul_e7_padic_matrix_and_dense_action (c : K) (x : vec_2 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_zero_e7_padic_matrix_and_dense_action_2 : ad L K (0 : vec_2 n K) = 0 := by simp [ad]

theorem structure_constants_commutator_e7_padic_matrix_and_dense_action (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem bracket_component_formula (x y : vec_2 n K) (k : Fin n) :
    commutator_x L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [commutator_x, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_mul_expansion_e7_padic_matrix_and_dense_action (x y : vec_2 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem smul_mat_vec_smul (c : K) (M : sq_matrix n K) (v : vec_2 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_bracket_identity (x y : vec_2 n K) :
    ad L K (commutator_x L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (commutator_x L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, bracket_component_formula, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := ad_mul_expansion_e7_padic_matrix_and_dense_action L x y
  have g_inverse_lipschitz : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [ad_mul_expansion_e7_padic_matrix_and_dense_action, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, g_inverse_lipschitz, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, structure_constants_commutator_e7_padic_matrix_and_dense_action]

theorem ad_levi_civita_e7_padic_matrix_and_dense_action (x y v : vec_2 n K) :
    ad L K x *ᵥ commutator_x L K y v = commutator_x L K (ad L K x *ᵥ y) v + commutator_x L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (ad_bracket_identity L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [commutator_x] at h ⊢
  rw [h]; abel

theorem ad_eigenvalue_bracket (x y v : vec_2 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (boolean_component_weight : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ commutator_x L K y v = (a + b) • commutator_x L K y v := by
  rw [ad_levi_civita_e7_padic_matrix_and_dense_action, hy, boolean_component_weight]
  simp only [commutator_x, ad_smul_e7_padic_matrix_and_dense_action, smul_mat_vec_smul, Matrix.mulVec_smul, add_smul]

theorem bracket_add_left_e7_padic_matrix_and_dense_action_2 (y y' v : vec_2 n K) : commutator_x L K (y + y') v = commutator_x L K y v + commutator_x L K y' v := by
  simp [commutator_x, ad_add_e7_padic_matrix_and_dense_action, Matrix.add_mulVec]

theorem bracket_add_right_e7_padic_matrix_and_dense_action_2 (y v v' : vec_2 n K) : commutator_x L K y (v + v') = commutator_x L K y v + commutator_x L K y v' := by
  simp [commutator_x, Matrix.mulVec_add]

theorem bracket_smul_left_e7_padic_matrix_and_dense_action_2 (c : K) (y v : vec_2 n K) : commutator_x L K (c • y) v = c • commutator_x L K y v := by
  simp [commutator_x, ad_smul_e7_padic_matrix_and_dense_action, smul_mat_vec_smul]

theorem bracket_smul_right_e7_padic_matrix_and_dense_action_2 (c : K) (y v : vec_2 n K) : commutator_x L K y (c • v) = c • commutator_x L K y v := by
  simp [commutator_x, Matrix.mulVec_smul]

theorem bracket_zero_left_e7_padic_matrix_and_dense_action_2 (v : vec_2 n K) : commutator_x L K 0 v = 0 := by simp [commutator_x, ad_zero_e7_padic_matrix_and_dense_action_2]
theorem bracket_zero_right_e7_padic_matrix_and_dense_action_2 (v : vec_2 n K) : commutator_x L K v 0 = 0 := by simp [commutator_x]

theorem bracket_sub_left_e7_padic_matrix_and_dense_action_2 (y y' v : vec_2 n K) : commutator_x L K (y - y') v = commutator_x L K y v - commutator_x L K y' v := by
  have := bracket_add_left_e7_padic_matrix_and_dense_action_2 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem bracket_sub_right_e7_padic_matrix_and_dense_action_2 (y v v' : vec_2 n K) : commutator_x L K y (v - v') = commutator_x L K y v - commutator_x L K y v' := by
  simp [commutator_x, Matrix.mulVec_sub]

theorem jacobi_identity_e7_padic_matrix_and_dense_action_2 (c c' b : vec_2 n K) :
    commutator_x L K (commutator_x L K c c') b = commutator_x L K c (commutator_x L K c' b) - commutator_x L K c' (commutator_x L K c b) := by
  have h := ad_bracket_identity L c c'
  simp only [commutator_x] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_section_48


theorem bracket_self_eq_zero {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (x : vec_2 n K) : commutator_x L K x x = 0 := by
  ext k
  rw [bracket_component_formula, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def lie_algebra_carrier_e7_padic_matrix_and_dense_action {n : ℕ} (_L : structure_alt_jac n) (K : Type) : Type := Fin n → K

section lie_algebra_carrier_e7_padic_matrix_and_dense_action
variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]

instance lie_algebra_carrier_e7_padic_matrix_and_dense_action.lieRing_x : LieRing (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => commutator_x L K x y
    add_lie := fun x y z => bracket_add_left_e7_padic_matrix_and_dense_action_2 L x y z
    lie_add := fun x y z => bracket_add_right_e7_padic_matrix_and_dense_action_2 L x y z
    lie_self := fun x => bracket_self_eq_zero L x
    leibniz_lie := fun x y z => ad_levi_civita_e7_padic_matrix_and_dense_action L x y z }

instance lie_algebra_carrier_e7_padic_matrix_and_dense_action.lieAlgebra_x : LieAlgebra K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => bracket_smul_right_e7_padic_matrix_and_dense_action_2 L c x y }

instance lie_algebra_carrier_e7_padic_matrix_and_dense_action.finiteDimensional_2 : FiniteDimensional K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem bracket_eq_lie_bracket (x y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) : ⁅x, y⁆ = (commutator_x L K x y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) := rfl

theorem trace_mul_vec_lin_eq_trace (M : sq_matrix n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem killing_form_eq_trace_ad (x y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) :
    killingForm K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← trace_mul_vec_lin_eq_trace, Matrix.mulVecLin_mul]
  rfl

theorem trace_int_cast_mul_eq_trace (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem cartan_det_nonzero_e7_padic_matrix_and_dense_action (hp : (special_mu_set L).Nonempty) : (transpose_relation L K).det ≠ 0 := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hp
  let h_ker_eq : sq_matrix n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], transpose_relation L R = (Int.castRingHom R).mapMatrix h_ker_eq := by
    intro R _; ext i j; simp [transpose_relation, h_ker_eq]
  have h1 := left_kernel_of_one_minus_eps.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have one_point_weighted_sum_probabilistic_independence_bounds : h_ker_eq.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast one_point_weighted_sum_probabilistic_independence_bounds

theorem is_killing_of_nonempty (hp : (special_mu_set L).Nonempty) : LieAlgebra.IsKilling K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have boolean_component_weight : transpose_relation L K *ᵥ x = 0 := by
    ext i
    have := hx (show lie_algebra_carrier_e7_padic_matrix_and_dense_action L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [killing_form_eq_trace_ad, ad_mul_expansion_e7_padic_matrix_and_dense_action, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, trace_int_cast_mul_eq_trace, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, transpose_relation, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (cartan_det_nonzero_e7_padic_matrix_and_dense_action L K hp) boolean_component_weight
end lie_algebra_carrier_e7_padic_matrix_and_dense_action

def lie_algebra_to_matrix {n : ℕ} {L : structure_alt_jac n} {K : Type} (y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) : vec_2 n K := y

def lie_algebra_to_matrix_linear_map {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K] : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K →ₗ[K] vec_2 n K where
  toFun := lie_algebra_to_matrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_zero_is_zero {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] : lie_algebra_to_matrix (0 : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) = 0 := rfl
section h_section_22
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_eigenspace_eq_scalar_mul {f : Module.End K V} {μ : K} {v : V} (boolean_component_weight : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨boolean_component_weight, h0⟩)

theorem eigenvalue_is_minpoly_root [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (boolean_component_weight : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨boolean_component_weight, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem eigenspace_decomposition_induction {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, P a → P b → P (a + b)) (eigenvalue_lower_bound : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) eigenvalue_lower_bound h0 bound_add_diophantine_approximation_bounds_7
end h_section_22


section h_section_61
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def eigenvalue_finset_e7_padic_matrix_and_dense_action_2 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) id μ

theorem lagrange_basis_eval_self (f : Module.End K V) {μ : K} (hμ : μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) : (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ).eval μ = 1 := by
  show (Lagrange.basis (eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) (Set.injOn_id _) hμ

theorem lagrange_basis_eval_other (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) :
    (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ).eval ν = 0 := by
  show (Lagrange.basis (eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f) h hν

theorem decomposition_via_lagrange {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f, aeval f (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ) v := by
  refine eigenspace_decomposition_induction hD (P := fun v => v = ∑ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f, aeval f (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_eigenspace_eq_scalar_mul hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f := eigenvalue_is_minpoly_root hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [lagrange_basis_eval_other f hμ hν, zero_smul])
      (fun h => absurd hν h), lagrange_basis_eval_self f hν, one_smul]

theorem lagrange_aeval_into_eigenspace {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ) v ∈ f.eigenspace μ := by
  refine eigenspace_decomposition_induction hD (P := fun v => aeval f (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_eigenspace_eq_scalar_mul hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [lagrange_basis_eval_other f hμν (eigenvalue_is_minpoly_root hw h0), zero_smul]; exact zero_mem _

theorem aeval_preserves_invariant_submodule_e7_padic_matrix_and_dense_action_2 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem non_integer_eigenvalue_exists {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_2 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [decomposition_via_lagrange hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (lagrange_aeval_into_eigenspace hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_section_61


section h_section_38
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)] (H : LieSubalgebra K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) [H.IsCartanSubalgebra]

theorem weight_root_space_action (z : H) {χ : H → K} {y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K} (hy : y ∈ rootSpace H χ) :
    ad L K (lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) *ᵥ lie_algebra_to_matrix y = χ z • lie_algebra_to_matrix y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg lie_algebra_to_matrix this

theorem root_spaces_span : ⨆ χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem root_space_induction {P : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K → Prop} (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)), ∀ y ∈ rootSpace H χ, P y) (v : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [root_spaces_span H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 bound_add_diophantine_approximation_bounds_7

theorem weight_module_induction {P : vec_2 n K → Prop} (h0 : P 0) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)), ∀ y ∈ rootSpace H χ, P (lie_algebra_to_matrix y)) (v : vec_2 n K) : P v :=
  root_space_induction H (P := fun y => P (lie_algebra_to_matrix y)) h0 bound_add_diophantine_approximation_bounds_7 hm v

theorem integral_weight_implies_top_image (z : H) (hz : ∀ χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K), ∃ k : ℤ, χ z = k) :
    of_lb_and L (lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine weight_module_induction H (P := fun v => v ∈ of_lb_and L (lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : lie_algebra_to_matrix y ∈ wt L (lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) k := by
    show lie_algebra_to_matrix y ∈ Module.End.eigenspace (ad L K (lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, weight_root_space_action H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) i) k) this

variable {H} in
theorem root_space_image_in_ideal {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) {χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} {a : H}
    (ha : lie_algebra_to_matrix (a : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, lie_algebra_to_matrix y ∈ I := by
  intro y hy
  have hy' : ad L K (lie_algebra_to_matrix (a : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) *ᵥ lie_algebra_to_matrix y ∈ I := by
    have h_y_pow_ne_zero : lie_algebra_to_matrix y ∈ top_divides_y0 L I := by rw [hI]; exact Submodule.mem_top
    simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_y_pow_ne_zero
    exact h_y_pow_ne_zero _ ha
  rw [weight_root_space_action H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def active_weights_finset (I : is_symplectic_form n K) : Finset (Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, lie_algebra_to_matrix y ∈ I

variable {H} in
theorem coroot_image_in_ideal {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) {α : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} (hα : α ∈ active_weights_finset H I) :
    lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (lie_algebra_to_matrix_linear_map L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have h_z_eq_neg_sum : lie_algebra_to_matrix z ∈ top_divides_y0 L I := by rw [hI]; exact Submodule.mem_top
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at h_z_eq_neg_sum
  exact h_z_eq_neg_sum _ hyI

def weight_index (α : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : ℕ := (Fintype.equivFin (Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) α : ℕ)

theorem weight_index_injective : Function.Injective (weight_index H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def chain_coeff_difference (α χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem coroot_eval_chain_coeff_diff (α χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : χ (coroot α) = (chain_coeff_difference H α χ : K) := by
  rw [apply_coroot_eq_cast, chain_coeff_difference]

def weight_polynomial_e7_padic_matrix_and_dense_action (I : is_symplectic_form n K) (χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : ℤ[X] :=
  ∑ α ∈ active_weights_finset H I, Polynomial.C (chain_coeff_difference H α χ) * Polynomial.X ^ weight_index H α

variable {H} in
theorem weight_polynomial_nonzero {I : is_symplectic_form n K} {χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} (hχ : χ ∈ active_weights_finset H I) : weight_polynomial_e7_padic_matrix_and_dense_action H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (weight_index H χ)) h0
  simp only [weight_polynomial_e7_padic_matrix_and_dense_action, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (weight_index_injective H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [coroot_eval_chain_coeff_diff, hc] at h2
  norm_num at h2

theorem exists_nonvanishing_eval_point_e7_padic_matrix_and_dense_action (I : is_symplectic_form n K) : ∃ t : ℕ, ∀ χ ∈ active_weights_finset H I, (weight_polynomial_e7_padic_matrix_and_dense_action H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ active_weights_finset H I, weight_polynomial_e7_padic_matrix_and_dense_action H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => weight_polynomial_nonzero hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def generic_element (I : is_symplectic_form n K) (t : ℕ) : H := ∑ α ∈ active_weights_finset H I, ((t : K) ^ weight_index H α) • coroot α

theorem generic_element_weight_eval (I : is_symplectic_form n K) (t : ℕ) (χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) :
    χ (generic_element H I t) = (((weight_polynomial_e7_padic_matrix_and_dense_action H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, generic_element, map_sum]
  simp only [map_smul, Weight.toLinear_apply, coroot_eval_chain_coeff_diff, smul_eq_mul, weight_polynomial_e7_padic_matrix_and_dense_action, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem generic_element_image_in_ideal {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) (t : ℕ) : lie_algebra_to_matrix ((generic_element H I t : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) ∈ I := by
  have : ((generic_element H I t : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) =
      ∑ α ∈ active_weights_finset H I, ((t : K) ^ weight_index H α) • ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) := by
    simp [generic_element]
  show ((generic_element H I t : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) ∈ I.comap (lie_algebra_to_matrix_linear_map L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (coroot_image_in_ideal hI hα)
end h_section_38

section section_name_70
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)] {H : LieSubalgebra K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} [H.IsCartanSubalgebra]

def generic_ad_endomorphism (H : LieSubalgebra K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) [H.IsCartanSubalgebra] (I : is_symplectic_form n K) (t : ℕ) : Module.End K (vec_2 n K) :=
  (ad L K (lie_algebra_to_matrix ((generic_element H I t : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K))).mulVecLin

theorem inactive_coroot_orthogonality {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) {χ β : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} (hχ : χ ∈ active_weights_finset H I)
    (hβ : β.IsNonZero) (h_mem_dual : β ∉ active_weights_finset H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact h_mem_dual (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, root_space_image_in_ideal hI (coroot_image_in_ideal hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have kernel_nonzero := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left kernel_nonzero

theorem weight_vanishes_on_non_nondegenerate {χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem weight_in_span_of_coroots {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) (y : H) (hy : lie_algebra_to_matrix (y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) ∈ I) :
    lie_algebra_to_matrix (y : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) ∈ Submodule.span K
      (((active_weights_finset H I).image fun α => lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : Set (vec_2 n K)) := by
  let ι : H →ₗ[K] vec_2 n K := (lie_algebra_to_matrix_linear_map L K).comp (H.incl : H →ₗ[K] lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)
  have hι : ∀ z : H, ι z = lie_algebra_to_matrix (z : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := lie_algebra_carrier_e7_padic_matrix_and_dense_action L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let beta_representation_prop : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((active_weights_finset H I : Finset _) : Set (Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K))))
  let derivation_integrality : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) | β.IsNonZero ∧ β ∉ active_weights_finset H I})
  have hle : (⊤ : Submodule K H) ≤ beta_representation_prop ⊔ derivation_integrality := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases h_alpha_eq_pr : α ∈ active_weights_finset H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, h_alpha_eq_pr, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, h_alpha_eq_pr⟩, rfl⟩)
  obtain ⟨one_le_y_x, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have extension_defect : beta_representation_prop ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact coroot_image_in_ideal hI (Finset.mem_coe.mp hα)
  have h_y2_in_i : ι y2 ∈ I := by
    have : y2 = y - one_le_y_x := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (extension_defect hy1)
  have hz : ∀ χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K), χ y2 = 0 := by
    intro χ
    by_cases h_embed_exists : χ.IsNonZero
    · by_cases chi_integral_property : χ ∈ active_weights_finset H I
      · have threshold_bound_indexing_construction : derivation_integrality ≤ LinearMap.ker (Weight.toLinear K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, h_mem_dual⟩, rfl⟩
          show Weight.toLinear K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact inactive_coroot_orthogonality hI chi_integral_property hβ h_mem_dual
        have := threshold_bound_indexing_construction hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact chi_integral_property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_embed_exists, root_space_image_in_ideal hI h_y2_in_i h⟩)
    · exact weight_vanishes_on_non_nondegenerate h_embed_exists y2
  have h_y2_nonneg : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have h_eval_pair : y = one_le_y_x := by rw [← hsum, h_y2_nonneg, add_zero]
  have h_interval_shift : beta_representation_prop ≤ (Submodule.span K
      (((active_weights_finset H I).image fun α => lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : Set (vec_2 n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, h_eval_pair]
  exact h_interval_shift hy1

theorem ad_nilpotent_on_regular_weight_vector {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ active_weights_finset H I, χ (generic_element H I t) ≠ 0)
    {α : Weight K H (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)} (hα : α ∈ active_weights_finset H I) (v : vec_2 n K) :
    ad L K (lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) *ᵥ aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) v = 0 := by
  refine weight_module_induction H (P := fun v => ad L K (lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) *ᵥ
      aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have h_y_decomp : lie_algebra_to_matrix y ∈ (generic_ad_endomorphism H I t).eigenspace (χ (generic_element H I t)) := by
    rw [Module.End.mem_eigenspace_iff, generic_ad_endomorphism, Matrix.mulVecLin_apply, weight_root_space_action H _ hy]
  show ad L K (lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) *ᵥ aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) (lie_algebra_to_matrix y) = 0
  rw [aeval_eigenspace_eq_scalar_mul h_y_decomp]
  by_cases hy0 : lie_algebra_to_matrix y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := eigenvalue_is_minpoly_root h_y_decomp hy0
  by_cases h_degree_bound : χ (generic_element H I t) = 0
  · have h_chi_3 : χ (coroot α) = 0 := by
      by_cases h_embed_exists : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_embed_exists, root_space_image_in_ideal hI (coroot_image_in_ideal hI hα) h⟩) h_degree_bound
      · exact weight_vanishes_on_non_nondegenerate h_embed_exists _
    rw [Matrix.mulVec_smul, weight_root_space_action H _ hy, h_chi_3, zero_smul, smul_zero]
  · rw [lagrange_basis_eval_other _ (Ne.symm h_degree_bound) hS, zero_smul, Matrix.mulVec_zero]

theorem aeval_in_span_of_coroots {I : is_symplectic_form n K} (hI : top_divides_y0 L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ active_weights_finset H I, χ (generic_element H I t) ≠ 0)
    (v : vec_2 n K) (boolean_component_weight : v ∈ I) :
    aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) v ∈ Submodule.span K
      (((active_weights_finset H I).image fun α => lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : Set (vec_2 n K)) := by
  set S := Submodule.span K
      (((active_weights_finset H I).image fun α => lie_algebra_to_matrix ((coroot α : H) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) : Set (vec_2 n K)) with h_s_def_3
  have hnorm : ∀ m x : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K, lie_algebra_to_matrix m ∈ I → lie_algebra_to_matrix ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : lie_algebra_to_matrix x ∈ top_divides_y0 L I := by rw [hI]; exact Submodule.mem_top
    simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (lie_algebra_carrier_e7_padic_matrix_and_dense_action L K) :=
    { toSubmodule := I.comap (lie_algebra_to_matrix_linear_map L K)
      lie_mem := fun {x m} hm => by
        show lie_algebra_to_matrix ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have h_lie_ideal_eq := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show lie_algebra_carrier_e7_padic_matrix_and_dense_action L K from v) ∈ (I'.restr H).toSubmodule := boolean_component_weight
  rw [h_lie_ideal_eq, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have h_v_eq : v = lie_algebra_to_matrix (y + z) := hyz.symm
  change v = lie_algebra_to_matrix y + lie_algebra_to_matrix z at h_v_eq
  rw [h_v_eq, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : lie_algebra_to_matrix y ∈ I := (Submodule.mem_inf.mp hy).1
    have h_witness_19 : y ∈ H := (Submodule.mem_inf.mp hy).2
    have commutator_in_r : generic_ad_endomorphism H I t (lie_algebra_to_matrix y) = 0 := by
      have h0 : ⁅(generic_element H I t : H), (⟨y, h_witness_19⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => lie_algebra_to_matrix (w : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have h_y_decomp : lie_algebra_to_matrix y ∈ (generic_ad_endomorphism H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact commutator_in_r
    rw [aeval_eigenspace_eq_scalar_mul h_y_decomp]
    by_cases hy0 : lie_algebra_to_matrix y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [lagrange_basis_eval_self _ (eigenvalue_is_minpoly_root h_y_decomp hy0), one_smul]
    exact weight_in_span_of_coroots hI ⟨y, h_witness_19⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) (lie_algebra_to_matrix z) ∈ S)
      hz (fun α z hz => ?_) (by rw [coe_zero_is_zero, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) (lie_algebra_to_matrix a + lie_algebra_to_matrix b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) (lie_algebra_to_matrix z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [coe_zero_is_zero, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (generic_ad_endomorphism H I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism H I t) 0) (lie_algebra_to_matrix a + lie_algebra_to_matrix b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have h_alpha_in_active : α.val ∈ active_weights_finset H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have h_y_decomp : lie_algebra_to_matrix z ∈ (generic_ad_endomorphism H I t).eigenspace (α.val (generic_element H I t)) := by
      rw [Module.End.mem_eigenspace_iff, generic_ad_endomorphism, Matrix.mulVecLin_apply, weight_root_space_action H _ hz]
    rw [aeval_eigenspace_eq_scalar_mul h_y_decomp]
    by_cases norm_nonneg_z : lie_algebra_to_matrix z = 0
    · rw [norm_nonneg_z, smul_zero]; exact zero_mem _
    rw [lagrange_basis_eval_other _ (Ne.symm (hreg _ h_alpha_in_active)) (eigenvalue_is_minpoly_root h_y_decomp norm_nonneg_z), zero_smul]
    exact zero_mem _
theorem trivial_e7_property : filtration_decomposition_property_e7_padic_matrix_and_dense_action := by
  intro n L K _ _ _ I h_cone_admissibility hI
  haveI := is_killing_of_nonempty L K h_cone_admissibility
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have h_dom : top_divides_y0 L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := exists_nonvanishing_eval_point_e7_padic_matrix_and_dense_action (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ active_weights_finset (LieSubalgebra.engel K x0) I, χ (generic_element (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [generic_element_weight_eval]; exact_mod_cast ht χ hχ
  have h_top_image := integral_weight_implies_top_image (LieSubalgebra.engel K x0) _ fun χ => ⟨_, generic_element_weight_eval (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, commutator_x L K (lie_algebra_to_matrix ((generic_element (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K)) b = 0 →
      aeval (generic_ad_endomorphism (LieSubalgebra.engel K x0) I t) (lagrange_basis_polynomial_e7_padic_matrix_and_dense_action (generic_ad_endomorphism (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (generic_ad_endomorphism (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [aeval_eigenspace_eq_scalar_mul hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [lagrange_basis_eval_self _ (eigenvalue_is_minpoly_root hbe h0), one_smul]
  refine ⟨_, generic_element_image_in_ideal h_dom t, h_top_image, (active_weights_finset (LieSubalgebra.engel K x0) I).image fun α =>
    lie_algebra_to_matrix ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : lie_algebra_carrier_e7_padic_matrix_and_dense_action L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨coroot_image_in_ideal h_dom hα, integral_weight_implies_top_image _ _ fun χ => ⟨_, coroot_eval_chain_coeff_diff _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact ad_nilpotent_on_regular_weight_vector h_dom t hreg hα b
  · intro b hb commutator_in_r
    rw [← hP0 b commutator_in_r]
    exact aeval_in_span_of_coroots h_dom t hreg b hb
end section_name_70

end almost_complex_lattice_automorphic.E7
