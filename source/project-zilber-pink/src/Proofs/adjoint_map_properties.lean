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

theorem ad_additive_e7_padic_matrix_and_dense_action (x y : vec_2 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_homogeneous (c : K) (x : vec_2 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_zero_e7_padic_matrix_and_dense_action_3 : ad L K (0 : vec_2 n K) = 0 := by simp [ad]

theorem structure_constant_commutator_e7_padic_matrix_and_dense_action (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem ad_bracket_component_formula (x y : vec_2 n K) (k : Fin n) :
    commutator_x L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [commutator_x, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_product_expansion (x y : vec_2 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem scalar_mul_vec_compat (c : K) (M : sq_matrix n K) (v : vec_2 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_is_Lie_bracket (x y : vec_2 n K) :
    ad L K (commutator_x L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (commutator_x L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, ad_bracket_component_formula, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := ad_product_expansion L x y
  have g_inverse_lipschitz : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [ad_product_expansion, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, g_inverse_lipschitz, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, structure_constant_commutator_e7_padic_matrix_and_dense_action]

theorem lie_bracket_action_levi_condition (x y v : vec_2 n K) :
    ad L K x *ᵥ commutator_x L K y v = commutator_x L K (ad L K x *ᵥ y) v + commutator_x L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (ad_is_Lie_bracket L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [commutator_x] at h ⊢
  rw [h]; abel

theorem eigenvector_weight_sum (x y v : vec_2 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (boolean_component_weight : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ commutator_x L K y v = (a + b) • commutator_x L K y v := by
  rw [lie_bracket_action_levi_condition, hy, boolean_component_weight]
  simp only [commutator_x, ad_homogeneous, scalar_mul_vec_compat, Matrix.mulVec_smul, add_smul]

theorem bracket_add_left_e7_padic_matrix_and_dense_action_3 (y y' v : vec_2 n K) : commutator_x L K (y + y') v = commutator_x L K y v + commutator_x L K y' v := by
  simp [commutator_x, ad_additive_e7_padic_matrix_and_dense_action, Matrix.add_mulVec]

theorem bracket_add_right_e7_padic_matrix_and_dense_action_3 (y v v' : vec_2 n K) : commutator_x L K y (v + v') = commutator_x L K y v + commutator_x L K y v' := by
  simp [commutator_x, Matrix.mulVec_add]

theorem bracket_smul_left_e7_padic_matrix_and_dense_action_3 (c : K) (y v : vec_2 n K) : commutator_x L K (c • y) v = c • commutator_x L K y v := by
  simp [commutator_x, ad_homogeneous, scalar_mul_vec_compat]

theorem bracket_smul_right_e7_padic_matrix_and_dense_action_3 (c : K) (y v : vec_2 n K) : commutator_x L K y (c • v) = c • commutator_x L K y v := by
  simp [commutator_x, Matrix.mulVec_smul]

theorem bracket_zero_left_e7_padic_matrix_and_dense_action_3 (v : vec_2 n K) : commutator_x L K 0 v = 0 := by simp [commutator_x, ad_zero_e7_padic_matrix_and_dense_action_3]
theorem bracket_zero_right_e7_padic_matrix_and_dense_action_3 (v : vec_2 n K) : commutator_x L K v 0 = 0 := by simp [commutator_x]

theorem bracket_sub_left_e7_padic_matrix_and_dense_action_3 (y y' v : vec_2 n K) : commutator_x L K (y - y') v = commutator_x L K y v - commutator_x L K y' v := by
  have := bracket_add_left_e7_padic_matrix_and_dense_action_3 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem bracket_sub_right_e7_padic_matrix_and_dense_action_3 (y v v' : vec_2 n K) : commutator_x L K y (v - v') = commutator_x L K y v - commutator_x L K y v' := by
  simp [commutator_x, Matrix.mulVec_sub]

theorem jacobi_identity_e7_padic_matrix_and_dense_action_3 (c c' b : vec_2 n K) :
    commutator_x L K (commutator_x L K c c') b = commutator_x L K c (commutator_x L K c' b) - commutator_x L K c' (commutator_x L K c b) := by
  have h := ad_is_Lie_bracket L c c'
  simp only [commutator_x] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_section_48

section section_start_31
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aeval_eigenvector_eval_e7_padic_matrix_and_dense_action {f : Module.End K V} {μ : K} {v : V} (boolean_component_weight : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨boolean_component_weight, h0⟩)

theorem eigenvalue_in_minpoly_roots [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (boolean_component_weight : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨boolean_component_weight, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem eigenspace_span_propagation {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, P a → P b → P (a + b)) (eigenvalue_lower_bound : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) eigenvalue_lower_bound h0 bound_add_diophantine_approximation_bounds_7
end section_start_31

theorem aeval_mulVecLin_eq_action {n : ℕ} {K : Type} [Field K] (M : sq_matrix n K) (p : K[X]) (v : vec_2 n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (vec_2 n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section section_start_22
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def eigenvalue_finset_e7_padic_matrix_and_dense_action_3 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def lagrange_idempotent_poly (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) id μ

theorem lagrange_idempotent_eval_self (f : Module.End K V) {μ : K} (hμ : μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) : (lagrange_idempotent_poly f μ).eval μ = 1 := by
  show (Lagrange.basis (eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) (Set.injOn_id _) hμ

theorem lagrange_idempotent_eval_other (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) :
    (lagrange_idempotent_poly f μ).eval ν = 0 := by
  show (Lagrange.basis (eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f) h hν

theorem spectral_decomposition_e7_padic_matrix_and_dense_action {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, aeval f (lagrange_idempotent_poly f μ) v := by
  refine eigenspace_span_propagation hD (P := fun v => v = ∑ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, aeval f (lagrange_idempotent_poly f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aeval_eigenvector_eval_e7_padic_matrix_and_dense_action hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f := eigenvalue_in_minpoly_roots hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [lagrange_idempotent_eval_other f hμ hν, zero_smul])
      (fun h => absurd hν h), lagrange_idempotent_eval_self f hν, one_smul]

theorem spectral_projection_in_eigenspace {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (lagrange_idempotent_poly f μ) v ∈ f.eigenspace μ := by
  refine eigenspace_span_propagation hD (P := fun v => aeval f (lagrange_idempotent_poly f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aeval_eigenvector_eval_e7_padic_matrix_and_dense_action hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [lagrange_idempotent_eval_other f hμν (eigenvalue_in_minpoly_roots hw h0), zero_smul]; exact zero_mem _

theorem aeval_preserves_invariant_submodule_e7_padic_matrix_and_dense_action_3 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem non_integer_eigenvalue_nonvanishing {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (lagrange_idempotent_poly f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [spectral_decomposition_e7_padic_matrix_and_dense_action hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (spectral_projection_in_eigenspace hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end section_start_22

theorem half_not_integer (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem exists_rational_linear_map_avoiding_integers {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨phi_is_nonzero, height_zero_one_bound_2⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨phi_is_nonzero, height_zero_one_bound_2, fun i hi => ?_⟩
    have h_valuation_ctrl : phi_is_nonzero (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, height_zero_one_bound_2, smul_eq_mul, mul_one]
    rw [h_valuation_ctrl] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have exists_integer_valued_element_sharing_kernel : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, h_dual_map_witness, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem exists_integer_valued_element_sharing_kernel inferInstance
    have h_cont_diff_local_inverse : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨phi_is_nonzero + ((1 / 2 - phi_is_nonzero μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [height_zero_one_bound_2, h_cont_diff_local_inverse]
    · have : (phi_is_nonzero + ((1 / 2 - phi_is_nonzero μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact half_not_integer i

theorem exists_primitive_root_alg_closed {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem denominator_clearing_rational_linear_map {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section section_name_29
attribute [local instance] Classical.propDecidable

theorem eigenspace_mat_mulVecLin_iff {n : ℕ} {K : Type} [Field K] (M : sq_matrix n K) (μ : K) (v : vec_2 n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem mat_ext_mulVecLin_injective {n : ℕ} {K : Type} [Field K] {A B : sq_matrix n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem separable_adjoin_finite_order_holds : separable_adjoin_finite_order := by
  intro n L K _ _ _ I h_separation hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (vec_2 n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (vec_2 n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← aeval_mulVecLin_eq_action, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, zero_character_bounded_denominator⟩ := hadj
  have hq : aeval A q = M := zero_character_bounded_denominator
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← aeval_mulVecLin_eq_action, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ top_divides_y0 L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, not_le_witness⟩ := SetLike.not_le_iff_exists.mp hnot
  have h_not_in_eigenspace : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := not_le_witness
  obtain ⟨p_adic_prime_nonzero, h_min_image_2, h_log_nonneg_25, hw0⟩ := non_integer_eigenvalue_nonvanishing hD h_not_in_eigenspace
  set w_is_grade_zero := aeval f (lagrange_idempotent_poly f p_adic_prime_nonzero) w with kronecker_def
  have h_delta_in_ideal : w_is_grade_zero ∈ I := aeval_preserves_invariant_submodule_e7_padic_matrix_and_dense_action_3 I hIf _ w hwI
  have h_kronecker_2 : w_is_grade_zero ∈ f.eigenspace p_adic_prime_nonzero := spectral_projection_in_eigenspace hD p_adic_prime_nonzero w
  obtain ⟨φ, hφ1, h_avoiding⟩ := exists_rational_linear_map_avoiding_integers p_adic_prime_nonzero h_log_nonneg_25
  obtain ⟨h_pos_n, hNe⟩ := denominator_clearing_rational_linear_map φ (eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f)
  set N := ∏ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := exists_primitive_root_alg_closed (K := K) h_pos_n
  have zeta_nonneg : ζ ≠ 0 := hζ.ne_zero h_pos_n.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have integer_shift_preserves_set : ∀ μ ν, μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f → ν ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f → μ + ν ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ zeta_nonneg]
  have h_eigenvalue_root : ∀ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have eigenvalue_coeff_eq_one : ∀ i : ℤ, ((i : K)) ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f → c i = 1 := by
    intro i hi
    have h_phi : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [h_phi] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_measure_eq_abs : c p_adic_prime_nonzero ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply h_avoiding k
    have h2 := he _ h_min_image_2
    rw [hk] at h2
    push_cast at h2
    have valuation_bound_submodule_2 : (N : ℚ) ≠ 0 := by exact_mod_cast h_pos_n.ne'
    exact (mul_left_cancel₀ valuation_bound_submodule_2 h2).symm
  let p : K[X] := ∑ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, Polynomial.C (c μ) * lagrange_idempotent_poly f μ
  have hp : ∀ μ ∈ eigenvalue_finset_e7_padic_matrix_and_dense_action_3 f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [lagrange_idempotent_eval_other f hν hμ, mul_zero])
      (fun h => absurd hμ h), lagrange_idempotent_eval_self f hμ, mul_one]
  set T : sq_matrix n K := aeval M p with hT
  have h_moller_condition : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v boolean_component_weight
    rw [hT, aeval_mulVecLin_eq_action]; exact aeval_eigenvector_eval_e7_padic_matrix_and_dense_action boolean_component_weight p
  have h_degree_le_n : T ^ N = 1 := by
    refine mat_ext_mulVecLin_injective fun v => ?_
    rw [Matrix.one_mulVec]
    refine eigenspace_span_propagation hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v boolean_component_weight => ?_) v
    rw [hT, ← map_pow, aeval_mulVecLin_eq_action, aeval_eigenvector_eval_e7_padic_matrix_and_dense_action boolean_component_weight, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (eigenvalue_in_minpoly_roots boolean_component_weight h0), h_eigenvalue_root μ (eigenvalue_in_minpoly_roots boolean_component_weight h0), one_smul]
  have h_mul_vec_single : ∀ y v, T *ᵥ commutator_x L K y v = commutator_x L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine eigenspace_span_propagation hD (P := fun y => ∀ v, T *ᵥ commutator_x L K y v = commutator_x L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [bracket_zero_left_e7_padic_matrix_and_dense_action_3]) (fun a b ha hb v => by
        rw [bracket_add_left_e7_padic_matrix_and_dense_action_3, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, bracket_add_left_e7_padic_matrix_and_dense_action_3]) ?_ y
    intro μ y hy v
    refine eigenspace_span_propagation hD (P := fun v => T *ᵥ commutator_x L K y v = commutator_x L K (T *ᵥ y) (T *ᵥ v))
      (by simp [bracket_zero_right_e7_padic_matrix_and_dense_action_3]) (fun a b ha hb => by
        rw [bracket_add_right_e7_padic_matrix_and_dense_action_3, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, bracket_add_right_e7_padic_matrix_and_dense_action_3]) ?_ v
    intro ν v boolean_component_weight
    have commutator_in_r : commutator_x L K y v ∈ f.eigenspace (μ + ν) := by
      rw [eigenspace_mat_mulVecLin_iff] at hy boolean_component_weight ⊢
      exact eigenvector_weight_sum L x y v μ ν hy boolean_component_weight
    rw [h_moller_condition _ _ commutator_in_r, h_moller_condition _ _ hy, h_moller_condition _ _ boolean_component_weight, bracket_smul_left_e7_padic_matrix_and_dense_action_3, bracket_smul_right_e7_padic_matrix_and_dense_action_3, smul_smul]
    by_cases corollary_Q : commutator_x L K y v = 0
    · simp [corollary_Q]
    have hy0 : y ≠ 0 := fun h => corollary_Q (by rw [h, bracket_zero_left_e7_padic_matrix_and_dense_action_3])
    have cons_le_sum_pairs : v ≠ 0 := fun h => corollary_Q (by rw [h, bracket_zero_right_e7_padic_matrix_and_dense_action_3])
    have hμ := eigenvalue_in_minpoly_roots hy hy0
    have hν := eigenvalue_in_minpoly_roots boolean_component_weight cons_le_sum_pairs
    have hμν := eigenvalue_in_minpoly_roots commutator_in_r corollary_Q
    rw [hp _ hμ, hp _ hν, hp _ hμν, integer_shift_preserves_set μ ν hμ hν hμν, mul_comm]
  have h_is_unit_6 : IsUnit T := IsUnit.of_pow_eq_one h_degree_le_n h_pos_n.ne'
  have card_aut_eq_card_wd : is_good_transform L T := by
    refine ⟨h_is_unit_6, fun y => mat_ext_mulVecLin_injective fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h_mul_vec_single y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v boolean_component_weight
    by_cases h1 : p.eval μ = 1
    · left; rw [h_moller_condition _ _ boolean_component_weight, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, h_moller_condition _ _ boolean_component_weight, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, card_aut_eq_card_wd, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, h_pos_n, h_degree_le_n⟩, ?_, ?_⟩
  · intro v boolean_component_weight
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) boolean_component_weight (fun i v boolean_component_weight => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := boolean_component_weight
    rw [h_moller_condition _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := eigenvalue_in_minpoly_roots hv' h0
    rw [hp _ hi, eigenvalue_coeff_eq_one i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : is_symplectic_form n K := sInf {V : is_symplectic_form n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have h_j_le_pow_n : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have h_in_restrict_support : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have h_indep_subset : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, commutator_x L K c' b ∈ J := by
      intro b hb
      let abc_conjunction : vec_2 n K →ₗ[K] vec_2 n K :=
        { toFun := fun c' => commutator_x L K c' b
          map_add' := fun _ _ => bracket_add_left_e7_padic_matrix_and_dense_action_3 L _ _ _
          map_smul' := fun _ _ => bracket_smul_left_e7_padic_matrix_and_dense_action_3 L _ _ _ }
      let sc_reaches_class : is_symplectic_form n K := J ⊓ J.comap abc_conjunction
      have h_sc_reaches : J ≤ sc_reaches_class := by
        refine sInf_le ⟨?_, fun v => ⟨h_in_restrict_support v, ?_⟩⟩
        · rintro a ⟨haJ, term_odarjv⟩ a' ⟨mul_le_mul_right_2, h_mem_cond_2⟩
          refine ⟨h_indep_subset a haJ a' mul_le_mul_right_2, ?_⟩
          show commutator_x L K (commutator_x L K a a') b ∈ J
          rw [jacobi_identity_e7_padic_matrix_and_dense_action_3]
          exact sub_mem (h_indep_subset a haJ _ h_mem_cond_2) (h_indep_subset a' mul_le_mul_right_2 _ term_odarjv)
        · show commutator_x L K (T *ᵥ v - v) b ∈ J
          rw [bracket_sub_left_e7_padic_matrix_and_dense_action_3, ← hb, ← h_mul_vec_single, hb]
          exact h_in_restrict_support _
      exact fun c' hc' => (h_sc_reaches hc').2
    have cubic_diophantine_bound_for_helper_fn : ∀ z c', c' ∈ J → commutator_x L K c' z ∈ J := by
      intro z
      refine eigenspace_span_propagation hD (P := fun z => ∀ c', c' ∈ J → commutator_x L K c' z ∈ J)
        (fun c' _ => by rw [bracket_zero_right_e7_padic_matrix_and_dense_action_3]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [bracket_add_right_e7_padic_matrix_and_dense_action_3]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact h_indep_subset c' hc' _ (h_in_restrict_support u)
    have h_alg_closed : top_divides_y0 L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨cubic_diophantine_bound_for_helper_fn z c' hc'.1, ?_⟩
      have hz : z ∈ top_divides_y0 L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have kernel_nonzero : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨w_is_grade_zero, ⟨?_, h_delta_in_ideal⟩, hw0⟩
      rcases hsplit p_adic_prime_nonzero w_is_grade_zero h_kronecker_2 with h | ⟨u, hu⟩
      · exfalso
        rw [h_moller_condition _ _ h_kronecker_2, hp _ h_min_image_2] at h
        have : (c p_adic_prime_nonzero - 1) • w_is_grade_zero = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h_measure_eq_abs))
      · rw [hu]; exact h_in_restrict_support u
    exact le_trans (hI.2 ⟨kernel_nonzero, h_alg_closed⟩ inf_le_right) (le_trans inf_le_left h_j_le_pow_n)
end section_name_29

end almost_complex_lattice_automorphic.E7
