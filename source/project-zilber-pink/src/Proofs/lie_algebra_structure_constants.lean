import Mathlib
import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix

def conjecture_classification_statement : Prop := ∀ N (c : Fin N → sq_matrix N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  ad_equivariance c h ^ 3 = ad_equivariance c h → (∀ z, ad_equivariance c z * ad_equivariance c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : sq_matrix N ℂ) (C : Fin N → sq_matrix N ℤ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, ad_equivariance c (fun r => E r i) * E = E * (C i).map (Int.cast : ℤ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → ad_equivariance c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    ad_equivariance c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def lie_algebra_structure_matrix_form : Prop := ∀ N (c : Fin N → sq_matrix N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  ad_equivariance c h ^ 3 = ad_equivariance c h → (∀ z, ad_equivariance c z * ad_equivariance c h = 0 → z = 0) →
  ∃ (l : ℕ) (E : sq_matrix N ℂ) (C : Fin N → sq_matrix N ℚ) (wt : Fin N → Fin l → ℤ) (μ : Fin l → ℤ), IsUnit E.det ∧
    (∀ i, ad_equivariance c (fun r => E r i) * E = E * (C i).map (Rat.cast : ℚ → ℂ)) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → ad_equivariance c (fun r => E r i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    ad_equivariance c h * E = E * diagonal (fun i => ((-(wt i ⬝ᵥ μ) : ℤ) : ℂ))


def lie_algebra_structure_linear_independent_form : Prop := ∀ N (c : Fin N → sq_matrix N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 →
  ad_equivariance c h ^ 3 = ad_equivariance c h → (∀ z, ad_equivariance c z * ad_equivariance c h = 0 → z = 0) →
  ∃ (ι : Type) (_ : Fintype ι) (l : ℕ) (v : ι → vec_2 N ℂ) (C : ι → ι → ι → ℚ) (wt : ι → Fin l → ℤ)
    (μ : Fin l → ℤ), LinearIndependent ℂ v ∧ Fintype.card ι = N ∧
    (∀ i j, ad_equivariance c (v i) *ᵥ v j = ∑ k, ((C i k j : ℚ) : ℂ) • v k) ∧
    (∀ i j k, C i k j ≠ 0 → wt k = wt i + wt j) ∧ (∀ i j, wt i = wt j → wt i ≠ 0 → i = j) ∧
    (∀ i j k, wt i = 0 → k ≠ j → C i k j = 0) ∧ (∀ i, wt i ≠ 0 → ad_equivariance c (v i) ^ 3 = 0) ∧
    ((∀ k, ∃ i, wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ wt i ∨ wt i ≤ 0) ∧
    (Finset.univ.filter fun i => wt i = 0).card = l ∧
    ∀ i, ad_equivariance c h *ᵥ v i = (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ) • v i

section
variable {N : ℕ}

theorem invertible_matrix_mul_inv (E : sq_matrix N ℂ) (hE : IsUnit E.det) : E⁻¹ * E = 1 ∧ E * E⁻¹ = 1 :=
  ⟨nonsing_inv_mul E hE, mul_nonsing_inv E hE⟩

theorem invertible_matrix_vec_mul_injective (E : sq_matrix N ℂ) (hE : IsUnit E.det) (u v : vec_2 N ℂ) (h : E *ᵥ u = E *ᵥ v) : u = v := by
  have := congrArg (fun w => E⁻¹ *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, nonsing_inv_mul E hE, Matrix.one_mulVec] using this

theorem int_matrix_mul_std_basis (M : sq_matrix N ℤ) (j : Fin N) : (M *ᵥ Pi.single j 1) = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem complex_matrix_mul_std_basis (M : sq_matrix N ℂ) (j : Fin N) : M *ᵥ Pi.single j 1 = fun k => M k j := by
  funext k; simp [mulVec, dotProduct, Pi.single_apply]

theorem structure_constants_antisymmetric (E : sq_matrix N ℂ) (hE : IsUnit E.det) (A : Fin N → sq_matrix N ℂ) (C : Fin N → sq_matrix N ℤ)
    (hb : ∀ i, A i * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (hanti : ∀ i j, A i *ᵥ (fun r => E r j) = -(A j *ᵥ (fun r => E r i))) (i j k : Fin N) :
    C i k j = -C j k i := by
  have boolean_component_weight : ∀ i j, A i *ᵥ (fun r => E r j) = E *ᵥ (fun k => ((C i k j : ℤ) : ℂ)) := by
    intro i j
    rw [← complex_matrix_mul_std_basis E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, complex_matrix_mul_std_basis]
    rfl
  have e := hanti i j
  rw [boolean_component_weight, boolean_component_weight, ← Matrix.mulVec_neg] at e
  have e2 := congrFun (invertible_matrix_vec_mul_injective E hE _ _ e) k
  simp only [Pi.neg_apply] at e2
  exact_mod_cast e2

theorem structure_constants_jacobi_identity (E : sq_matrix N ℂ) (hE : IsUnit E.det) (c : Fin N → sq_matrix N ℂ) (C : Fin N → sq_matrix N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ))
    (det_ratio_eq : ∀ x y : vec_2 N ℂ, (∑ a, x a • c a) * (∑ a, y a • c a) - (∑ a, y a • c a) * (∑ a, x a • c a) =
      ∑ a, ((∑ b, x b • c b) *ᵥ y) a • c a) (i j : Fin N) :
    C i * C j - C j * C i = ∑ k, C i k j • C k := by
  obtain ⟨h1, h2⟩ := invertible_matrix_mul_inv E hE
  have hinj : Function.Injective (fun M : sq_matrix N ℤ => M.map (Int.cast : ℤ → ℂ)) :=
    Matrix.map_injective Int.cast_injective
  set centralizing_element : Fin N → sq_matrix N ℂ := fun i => (C i).map (Int.cast : ℤ → ℂ) with h_divisibility_3
  have hconj : ∀ i, centralizing_element i = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hsum : ∀ y : vec_2 N ℂ, (∑ k, y k • centralizing_element k) = E⁻¹ * (∑ a, (E *ᵥ y) a • c a) * E := by
    intro y
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mulVec, dotProduct,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have boolean_component_weight : (∑ b, E b i • c b) *ᵥ (fun r => E r j) = E *ᵥ (fun k => centralizing_element i k j) := by
    rw [← complex_matrix_mul_std_basis E j, Matrix.mulVec_mulVec, hb i, ← Matrix.mulVec_mulVec, complex_matrix_mul_std_basis]
  apply hinj
  have hs : (∑ k, C i k j • C k).map (Int.cast : ℤ → ℂ) = ∑ k, centralizing_element i k j • centralizing_element k := by
    ext a b; rw [Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply]; push_cast; simp [h_divisibility_3]
  have hm : ∀ M M' : sq_matrix N ℤ, (M * M').map (Int.cast : ℤ → ℂ) = M.map Int.cast * M'.map Int.cast :=
    fun M M' => Matrix.map_mul (f := Int.castRingHom ℂ)
  have hsub : ∀ M M' : sq_matrix N ℤ, (M - M').map (Int.cast : ℤ → ℂ) = M.map Int.cast - M'.map Int.cast :=
    fun M M' => map_sub (Int.castRingHom ℂ).mapMatrix M M'
  simp only [hs]
  rw [hsub, hm, hm]
  change centralizing_element i * centralizing_element j - centralizing_element j * centralizing_element i = _
  rw [hsum (fun k => centralizing_element i k j), ← boolean_component_weight]
  have hcol : ∀ i, (fun r => E r i) = E *ᵥ Pi.single i 1 := fun i => (complex_matrix_mul_std_basis E i).symm
  rw [← det_ratio_eq (fun r => E r i) (fun r => E r j), hconj i, hconj j]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul, ← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]

theorem conjugation_preserves_power (E A : sq_matrix N ℂ) (h1 : E⁻¹ * E = 1) (h2 : E * E⁻¹ = 1) (n : ℕ) :
    (E⁻¹ * A * E) ^ n = E⁻¹ * A ^ n * E := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, ih]
    calc E⁻¹ * A ^ n * E * (E⁻¹ * A * E) = E⁻¹ * A ^ n * (E * E⁻¹) * A * E := by
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [h2, Matrix.mul_one, pow_succ, Matrix.mul_assoc]

theorem trace_form_congruence (c : Fin N → sq_matrix N ℂ) (E : sq_matrix N ℂ) (i j : Fin N) :
    ((∑ a, E a i • c a) * (∑ a, E a j • c a)).trace =
      (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem integer_trace_form_congruence (E : sq_matrix N ℂ) (hE : IsUnit E.det) (c : Fin N → sq_matrix N ℂ) (C : Fin N → sq_matrix N ℤ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ)) (i j : Fin N) :
    ((((C i * C j).trace : ℤ)) : ℂ) = (Eᵀ * (of fun a b => (c a * c b).trace) * E) i j := by
  obtain ⟨h1, h2⟩ := invertible_matrix_mul_inv E hE
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← trace_form_congruence]
  have : (((C i * C j).trace : ℤ) : ℂ) = ((C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ)).trace := by
    have hm : (C i * C j).map (Int.cast : ℤ → ℂ) = (C i).map (Int.cast : ℤ → ℂ) * (C j).map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    rw [← hm]
    simp [Matrix.trace, Matrix.diag]
  rw [this, hconj i, hconj j]
  calc (E⁻¹ * (∑ a, E a i • c a) * E * (E⁻¹ * (∑ a, E a j • c a) * E)).trace
      = (E⁻¹ * ((∑ a, E a i • c a) * (∑ a, E a j • c a) * E)).trace := by
        congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc E (E⁻¹), h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]

end

section
variable {N : ℕ}
theorem commutator_expansion (c : Fin N → sq_matrix N ℂ) (x y : vec_2 N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ i, ∑ j, (x i * y j) • (c i * c j - c j * c i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem vec_product_expansion (c : Fin N → sq_matrix N ℂ) (x y : vec_2 N ℂ) :
    (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) = ∑ i, ∑ j, (x i * y j) • ∑ k, c i k j • c k := by
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  calc _ = ∑ j, ∑ k, ∑ i, (x i * c i k j * y j) • c k := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, (x i * c i k j * y j) • c k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring_nf

theorem commutator_equals_vec_product (c : Fin N → sq_matrix N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (x y : vec_2 N ℂ) :
    (∑ i, x i • c i) * (∑ i, y i • c i) - (∑ i, y i • c i) * (∑ i, x i • c i) =
      ∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k := by
  rw [commutator_expansion, vec_product_expansion]; simp only [hj]

theorem vec_product_antisymmetric (c : Fin N → sq_matrix N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x y : vec_2 N ℂ) :
    (∑ i, x i • c i) *ᵥ y = -((∑ i, y i • c i) *ᵥ x) := by
  funext k
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.neg_apply]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha j i k]; ring

theorem matrix_vec_reindex_sum (c : Fin N → sq_matrix N ℂ) (E : sq_matrix N ℂ) (y : vec_2 N ℂ) :
    (∑ k, (E *ᵥ y) k • c k) = ∑ i, y i • ∑ k, E k i • c k := by
  simp only [mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
end

section
variable {N : ℕ}
theorem single_col_in_span (C : sq_matrix N ℤ) (j : Fin N) (h : ∀ k, k ≠ j → C k j = 0) :
    C *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨C j j, ?_⟩
  funext k
  rw [int_matrix_mul_std_basis]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk, h k hk]

theorem map_int_cast_id (M : sq_matrix N ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by ext; simp

theorem unit_det_implies_unit_matrix (E : sq_matrix N ℂ) (hE : IsUnit E.det) : IsUnit E⁻¹ :=
  (Matrix.isUnit_nonsing_inv_iff).mpr ((Matrix.isUnit_iff_isUnit_det E).mpr hE)

theorem nilpotent_conjugacy_preservation (E A : sq_matrix N ℂ) (hE : IsUnit E.det) (C : sq_matrix N ℤ) (hA : C.map (Int.cast : ℤ → ℂ) = E⁻¹ * A * E)
    (h3 : A ^ 3 = 0) : C ^ 3 = 0 := by
  obtain ⟨h1, h2⟩ := invertible_matrix_mul_inv E hE
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℂ)) Int.cast_injective
  have hp : (C ^ 3).map (Int.cast : ℤ → ℂ) = (C.map (Int.cast : ℤ → ℂ)) ^ 3 :=
    map_pow (Int.castRingHom ℂ).mapMatrix C 3
  simp only
  rw [hp, hA, conjugation_preserves_power E _ h1 h2, h3]
  simp

theorem rational_det_nonzero_via_conjugation (E K : sq_matrix N ℂ) (hE : IsUnit E.det) (hK : K.det ≠ 0) (M : sq_matrix N ℚ)
    (hM : M.map (Rat.cast : ℚ → ℂ) = Eᵀ * K * E) : M.det ≠ 0 := by
  intro h0
  have := congrArg (Rat.castHom ℂ) h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at this
  change (M.map (Rat.cast : ℚ → ℂ)).det = 0 at this
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
  have h_e_eq_zero : E.det ≠ 0 := hE.ne_zero
  exact hK (by simpa [h_e_eq_zero] using this)
end

section
variable {N : ℕ}
theorem mulVec_add_left (c : Fin N → sq_matrix N ℂ) (x y z : vec_2 N ℂ) :
    (∑ i, (x i + y i) • c i) *ᵥ z = (∑ i, x i • c i) *ᵥ z + (∑ i, y i • c i) *ᵥ z := by
  simp only [add_smul, Finset.sum_add_distrib]; rw [Matrix.add_mulVec]

theorem antisymmetric_action_vanishes (c : Fin N → sq_matrix N ℂ) (ha : ∀ i j k, c i k j = -c j k i) (x : vec_2 N ℂ) :
    (∑ i, x i • c i) *ᵥ x = 0 := by
  have e := vec_product_antisymmetric c ha x x
  have : (2 : ℂ) • ((∑ i, x i • c i) *ᵥ x) = 0 := by
    rw [two_smul]; nth_rewrite 1 [e]; simp
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

theorem leibniz_lie_2 (c : Fin N → sq_matrix N ℂ) (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (x y z : vec_2 N ℂ) : (∑ i, x i • c i) *ᵥ ((∑ i, y i • c i) *ᵥ z) =
      (∑ k, ((∑ i, x i • c i) *ᵥ y) k • c k) *ᵥ z + (∑ i, y i • c i) *ᵥ ((∑ i, x i • c i) *ᵥ z) := by
  rw [← commutator_equals_vec_product c hj, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

theorem mulVec_smul_right (c : Fin N → sq_matrix N ℂ) (t : ℂ) (x y : vec_2 N ℂ) :
    (∑ i, x i • c i) *ᵥ (t • y) = t • ((∑ i, x i • c i) *ᵥ y) := Matrix.mulVec_smul _ _ _

def lie_module_type (_c : Fin N → sq_matrix N ℂ) : Type := Fin N → ℂ

variable (c : Fin N → sq_matrix N ℂ)
instance lie_module_type.lie_module_add_comm_group : AddCommGroup (lie_module_type c) := inferInstanceAs (AddCommGroup (Fin N → ℂ))
instance lie_module_type.ring_hom_agreement_mod_J : Module ℂ (lie_module_type c) := inferInstanceAs (Module ℂ (Fin N → ℂ))
instance lie_module_type.finite_dimensional_join : FiniteDimensional ℂ (lie_module_type c) := inferInstanceAs (FiniteDimensional ℂ (Fin N → ℂ))

variable {c}
@[reducible] def lie_ring_from_structure_constants (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) : LieRing (lie_module_type c) where
  bracket x y := (∑ i, x i • c i) *ᵥ y
  add_lie x y z := mulVec_add_left c x y z
  lie_add _ _ _ := Matrix.mulVec_add _ _ _
  lie_self x := antisymmetric_action_vanishes c ha x
  leibniz_lie x y z := leibniz_lie_2 c hj x y z

@[reducible] def lie_algebra_from_structure_constants (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) :
    @LieAlgebra ℂ (lie_module_type c) _ (lie_ring_from_structure_constants ha hj) :=
  @LieAlgebra.mk ℂ (lie_module_type c) _ (lie_ring_from_structure_constants ha hj) (lie_module_type.ring_hom_agreement_mod_J c) (fun t x y => mulVec_smul_right c t x y)
end

section
variable {N : ℕ} {c : Fin N → sq_matrix N ℂ}
theorem trace_of_product_via_bilinear_form (c : Fin N → sq_matrix N ℂ) (x y : vec_2 N ℂ) :
    ((∑ a, x a • c a) * (∑ b, y b • c b)).trace = x ⬝ᵥ ((of fun a b => (c a * c b).trace) *ᵥ y) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, dotProduct, mulVec, Matrix.of_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem unit_matrix_mul_vec_eq_zero_imp_eq_zero (K : sq_matrix N ℂ) (hu : IsUnit K.det) (x : vec_2 N ℂ) (h : K *ᵥ x = 0) : x = 0 := by
  have : x = (K⁻¹ * K) *ᵥ x := by rw [nonsing_inv_mul K hu, Matrix.one_mulVec]
  rw [this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem dot_product_single_basis_eq_zero_imp_zero (v : vec_2 N ℂ) (h : ∀ k, (Pi.single k 1 : vec_2 N ℂ) ⬝ᵥ v = 0) : v = 0 := by
  funext k; simpa [dotProduct, Pi.single_apply] using h k

theorem lie_algebra_is_killing_from_structure_constants (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (hK : (of fun i j => (c i * c j).trace).det ≠ 0) :
    @LieAlgebra.IsKilling ℂ (lie_module_type c) _ (lie_ring_from_structure_constants ha hj) (lie_algebra_from_structure_constants ha hj) := by
  let _ := lie_ring_from_structure_constants ha hj
  let _ := lie_algebra_from_structure_constants ha hj
  refine LieAlgebra.IsKilling.mk ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  set K : sq_matrix N ℂ := of fun a b => (c a * c b).trace with h_k_def_2
  have hkf : ∀ y : lie_module_type c, killingForm ℂ (lie_module_type c) y x = (y : Fin N → ℂ) ⬝ᵥ (K *ᵥ (x : Fin N → ℂ)) := by
    intro y
    rw [killingForm_apply_apply]
    have is_unit_preserved_under_ring_map : (LieAlgebra.ad ℂ (lie_module_type c) y ∘ₗ LieAlgebra.ad ℂ (lie_module_type c) x) =
        (show lie_module_type c →ₗ[ℂ] lie_module_type c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) := by
      refine LinearMap.ext fun z => ?_
      exact Matrix.mulVec_mulVec (m := Fin N) (n := Fin N) (o := Fin N) (show Fin N → ℂ from z)
        (∑ a, y a • c a) (∑ a, x a • c a)
    rw [is_unit_preserved_under_ring_map]
    have ht : LinearMap.trace ℂ (lie_module_type c) (show lie_module_type c →ₗ[ℂ] lie_module_type c from
          Matrix.toLin' (m := Fin N) (n := Fin N) ((∑ a, y a • c a) * (∑ a, x a • c a))) =
        LinearMap.trace ℂ (Fin N → ℂ) (Matrix.toLin' ((∑ a, y a • c a) * (∑ a, x a • c a))) := rfl
    rw [ht, Matrix.trace_toLin'_eq]
    exact trace_of_product_via_bilinear_form c y x
  have hKx : K *ᵥ (x : Fin N → ℂ) = 0 :=
    dot_product_single_basis_eq_zero_imp_zero _ fun k => (hkf (Pi.single k 1 : Fin N → ℂ)).symm.trans (hx _ (LieSubmodule.mem_top _))
  rw [LieSubmodule.mem_bot]
  exact unit_matrix_mul_vec_eq_zero_imp_eq_zero K (isUnit_iff_ne_zero.mpr hK) x hKx
end

section
variable {N : ℕ}
theorem exists_common_denominator_for_rationals {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  rw [mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem clear_denominators_preserving_eigenrelation (c : Fin N → sq_matrix N ℂ) (E : sq_matrix N ℂ) (norm_bounded_by_p_adic_valuation_galois_2 : Fin N → sq_matrix N ℚ)
    (hb : ∀ i, (∑ a, E a i • c a) * E = E * (norm_bounded_by_p_adic_valuation_galois_2 i).map (Rat.cast : ℚ → ℂ)) :
    ∃ (D : ℕ) (main_hypothesis_structure_hypothesis_chains_and_bounded_existence : Fin N → sq_matrix N ℤ), 0 < D ∧ (∀ i k j, main_hypothesis_structure_hypothesis_chains_and_bounded_existence i k j = 0 ↔ norm_bounded_by_p_adic_valuation_galois_2 i k j = 0) ∧
      ∀ i, (∑ a, ((D : ℂ) • E) a i • c a) * ((D : ℂ) • E) = ((D : ℂ) • E) * (main_hypothesis_structure_hypothesis_chains_and_bounded_existence i).map (Int.cast : ℤ → ℂ) := by
  obtain ⟨D, hD, hz⟩ := exists_common_denominator_for_rationals (fun t : Fin N × Fin N × Fin N => norm_bounded_by_p_adic_valuation_galois_2 t.1 t.2.1 t.2.2)
  choose z hz using hz
  refine ⟨D, fun i => Matrix.of fun k j => z (i, k, j), hD, fun i k j => ?_, fun i => ?_⟩
  · have e := hz (i, k, j)
    simp only at e
    simp only [Matrix.of_apply]
    constructor
    · intro h0; rw [h0] at e; simp at e
      rcases e with e | e
      · exact absurd e (by exact_mod_cast hD.ne')
      · exact e
    · intro h0; rw [h0] at e; simp at e; exact_mod_cast e.symm
  · have is_unit_preserved_under_ring_map : (Matrix.of fun k j => z (i, k, j)).map (Int.cast : ℤ → ℂ) = (D : ℂ) • (norm_bounded_by_p_adic_valuation_galois_2 i).map (Rat.cast : ℚ → ℂ) := by
      ext k j
      have e := congrArg (Rat.cast : ℚ → ℂ) (hz (i, k, j))
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at e
      simp [e]
    rw [is_unit_preserved_under_ring_map]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.smul_mul, Matrix.mul_smul, hb i]
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

omit [FiniteDimensional ℂ L] in
theorem engel_subalgebra_of_nilpotent_element (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) (y : L) :
    y ∈ LieSubalgebra.engel ℂ h ↔ ⁅h, y⁆ = 0 := by
  rw [LieSubalgebra.mem_engel_iff]
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ n : ℕ, ∀ y : L, (LieAlgebra.ad ℂ L h ^ (n + 1)) y = 0 → ⁅h, y⁆ = 0 := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        have : (LieAlgebra.ad ℂ L h ^ (n + 1)) ⁅h, y⁆ = 0 := by
          rw [pow_succ, Module.End.mul_apply] at hy
          simpa using hy
        exact hs y (ih _ this)
    cases n with
    | zero => simp at hn; subst hn; simp
    | succ n => exact key n y hn
  · intro hy; exact ⟨1, by simpa using hy⟩

theorem exists_cartan_subalgebra_containing_element (h : L) (hs : ∀ y : L, ⁅h, ⁅h, y⁆⁆ = 0 → ⁅h, y⁆ = 0) :
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ h ∈ H := by
  set Z := LieSubalgebra.engel ℂ h with z_def_3
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ y, y ∈ Z ↔ ⁅h, y⁆ = 0 := engel_subalgebra_of_nilpotent_element h hs
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ Z
  set H' : LieSubalgebra ℂ Z := LieSubalgebra.engel ℂ x with h_apply_11
  have hinj : Function.Injective (Z.incl : Z →ₗ⁅ℂ⁆ L) := Subtype.val_injective
  set H : LieSubalgebra ℂ L := H'.map Z.incl with h_height_def
  have h_sum_elim_mem : ∀ w : L, w ∈ H ↔ ∃ hw : w ∈ Z, (⟨w, hw⟩ : Z) ∈ H' := by
    intro w
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨v, boolean_component_weight, rfl⟩; exact ⟨v.2, boolean_component_weight⟩
    · rintro ⟨hw, hw'⟩; exact ⟨⟨w, hw⟩, hw', rfl⟩
  have z_fourth_power_bound : h ∈ Z := LieSubalgebra.self_mem_engel ℂ h
  have h_pair_in_h : (⟨h, z_fourth_power_bound⟩ : Z) ∈ H' := by
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w _
    have : ⁅(⟨h, z_fourth_power_bound⟩ : Z), w⁆ = 0 := by
      apply Subtype.ext
      exact (one_point_weighted_sum_probabilistic_independence_bounds w.1).mp w.2
    rw [this]; exact H'.zero_mem
  refine ⟨H, ⟨?_, ?_⟩, (h_sum_elim_mem h).mpr ⟨z_fourth_power_bound, h_pair_in_h⟩⟩
  · exact (LieEquiv.nilpotent_iff_equiv_nilpotent (LieSubalgebra.equivMapOfInjective _ H' hinj)).mp hx.nilpotent
  · refine le_antisymm ?_ (LieSubalgebra.le_normalizer H)
    intro y hy
    rw [LieSubalgebra.mem_normalizer_iff] at hy
    have hyh : ⁅y, h⁆ ∈ H := hy h ((h_sum_elim_mem h).mpr ⟨z_fourth_power_bound, h_pair_in_h⟩)
    obtain ⟨mp_result, _⟩ := (h_sum_elim_mem _).mp hyh
    have poly_arg_vanishes : y ∈ Z := by
      rw [one_point_weighted_sum_probabilistic_independence_bounds]
      apply hs
      have := (one_point_weighted_sum_probabilistic_independence_bounds _).mp mp_result
      rw [← lie_skew y h, lie_neg, neg_eq_zero] at this
      exact this
    rw [h_sum_elim_mem]
    refine ⟨poly_arg_vanishes, ?_⟩
    rw [← hx.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro w hw
    have exists_lift_with_decomposition : (w : L) ∈ H := (h_sum_elim_mem w).mpr ⟨w.2, hw⟩
    obtain ⟨hb, hb'⟩ := (h_sum_elim_mem _).mp (hy w exists_lift_with_decomposition)
    exact hb'
end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

theorem weight_of_cartan_element_bounded {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieAlgebra.IsKilling ℂ L]
    (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (α : LieModule.Weight ℂ H L) : α h = 0 ∨ α h = 1 ∨ α h = -1 := by
  obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
  have hx' : x ∈ LieAlgebra.rootSpace H α := hx
  have e1 : ∀ k : H, ⁅(k : L), x⁆ = α k • x := fun k => by
    have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hx' k
    simpa using this
  have e := h3 x
  simp only [e1 h, lie_smul, smul_smul] at e
  have : (α h * α h * α h - α h) • x = 0 := by rw [sub_smul, e, sub_self]
  have hc : α h * α h * α h - α h = 0 := (smul_eq_zero.mp this).resolve_right hx0
  have : α h * (α h - 1) * (α h + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
end

section
variable {N : ℕ} {c : Fin N → sq_matrix N ℂ}
theorem cube_idempotent_nested_kernel (A : sq_matrix N ℂ) (hA : A ^ 3 = A) (y : vec_2 N ℂ) (hy : A *ᵥ (A *ᵥ y) = 0) : A *ᵥ y = 0 := by
  rw [← hA, pow_succ, pow_succ, pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]

theorem exists_cartan_subalgebra_from_cube_condition (ha : ∀ i j k, c i k j = -c j k i)
    (hj : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k) (h : vec_2 N ℂ)
    (h3 : (∑ i, h i • c i) ^ 3 = ∑ i, h i • c i) :
    ∃ H : @LieSubalgebra ℂ (lie_module_type c) _ (lie_ring_from_structure_constants ha hj) (lie_algebra_from_structure_constants ha hj),
      @LieSubalgebra.IsCartanSubalgebra ℂ (lie_module_type c) _ (lie_ring_from_structure_constants ha hj) (lie_algebra_from_structure_constants ha hj) H ∧
      (show lie_module_type c from h) ∈ H := by
  let _ := lie_ring_from_structure_constants ha hj
  let _ := lie_algebra_from_structure_constants ha hj
  exact exists_cartan_subalgebra_containing_element (L := lie_module_type c) h fun y hy => cube_idempotent_nested_kernel _ h3 y hy
end

section
variable {N : ℕ}
theorem eigenvector_matrix_conjugation_rational {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → vec_2 N ℂ) (A : sq_matrix N ℂ) (C : ι → ι → ℚ)
    (boolean_component_weight : ∀ j, A *ᵥ v j = ∑ k, ((C k j : ℚ) : ℂ) • v k) :
    A * (Matrix.of fun r a => v (e a) r) =
      (Matrix.of fun r a => v (e a) r) * (Matrix.of fun k j => C (e k) (e j)).map (Rat.cast : ℚ → ℂ) := by
  ext r j
  have := congrFun (boolean_component_weight (e j)) r
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  rw [this, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem linear_independent_eigenvectors_det_is_unit {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (v : ι → vec_2 N ℂ) (boolean_component_weight : LinearIndependent ℂ v) :
    IsUnit (Matrix.of fun r a => v (e a) r).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact boolean_component_weight.comp e e.injective
end

section
variable {N : ℕ}
theorem eigenvector_matrix_diagonal_conjugation {ι : Type} (e : Fin N ≃ ι) (v : ι → vec_2 N ℂ) (A : sq_matrix N ℂ) (d : ι → ℂ)
    (boolean_component_weight : ∀ i, A *ᵥ v i = d i • v i) :
    A * (Matrix.of fun r a => v (e a) r) = (Matrix.of fun r a => v (e a) r) * diagonal (fun a => d (e a)) := by
  ext r a
  have := congrFun (boolean_component_weight (e a)) r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, this]
  ring

theorem filter_card_invariant_under_equiv {ι : Type} [Fintype ι] (e : Fin N ≃ ι) (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun a _ => e a) (by simp) (fun a₁ _ a₂ _ h => e.injective h) ?_
  intro b hb
  exact ⟨e.symm b, by simpa using hb, by simp⟩
end

section
variable {ι K M N' : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N'] [Module K N']
  {P : RootPairing ι K M N'} (b : P.Base)

theorem root_independence_over_support (f g : b.support → ℤ)
    (h : ∑ j : b.support, f j • P.root j = ∑ j : b.support, g j • P.root j) : f = g := by
  have hli : LinearIndependent K (fun j : b.support => P.root j) := b.linearIndepOn_root
  have := Fintype.linearIndependent_iff.mp hli (fun j => ((f j - g j : ℤ) : K)) (by
    simp only [Int.cast_sub, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
    rw [h, sub_self])
  funext j
  have hj := this j
  exact_mod_cast sub_eq_zero.mp (by exact_mod_cast hj)

noncomputable def root_expansion_coefficients (i : ι) : b.support → ℤ := fun j => (b.exists_root_eq_sum_int i).choose j

theorem root_decomposition (i : ι) : P.root i = ∑ j : b.support, root_expansion_coefficients b i j • P.root j := by
  obtain ⟨-, -, h⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rw [h]
  exact (Finset.sum_coe_sort b.support (fun j => (b.exists_root_eq_sum_int i).choose j • P.root j)).symm

theorem coefficients_same_sign (i : ι) : (∀ j, 0 ≤ root_expansion_coefficients b i j) ∨ (∀ j, root_expansion_coefficients b i j ≤ 0) := by
  obtain ⟨-, h, -⟩ := (b.exists_root_eq_sum_int i).choose_spec
  rcases h with h | h
  · exact Or.inl fun j => h.le j
  · exact Or.inr fun j => h.le j

theorem coeff_additive_on_roots {i j k : ι} (h : P.root k = P.root i + P.root j) :
    root_expansion_coefficients b k = root_expansion_coefficients b i + root_expansion_coefficients b j := by
  apply root_independence_over_support b
  rw [← root_decomposition, h, root_decomposition b i, root_decomposition b j, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem coeff_basis_is_single [DecidableEq ι] (i : b.support) : root_expansion_coefficients b i = Pi.single i 1 := by
  apply root_independence_over_support b
  rw [← root_decomposition]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem coeff_injective_frame_derivation_lift {i j : ι} (h : root_expansion_coefficients b i = root_expansion_coefficients b j) : i = j := by
  apply P.root.injective
  rw [root_decomposition b i, root_decomposition b j, h]

theorem coeff_nonzero_frame_derivation_lift (i : ι) [NeZero (2 : K)] : root_expansion_coefficients b i ≠ 0 := by
  intro h0
  have := root_decomposition b i
  rw [h0] at this
  simp at this
  exact P.ne_zero i this
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

abbrev root_subalgebra_type : Type := ↥(LieSubalgebra.root (H := H))

variable {H} (b : (LieAlgebra.IsKilling.rootSystem H).Base)

def weight_map_frame_derivation_lift : (b.support ⊕ root_subalgebra_type H) → (H → ℂ) := Sum.elim (fun _ => 0) (fun α => (α.1 : H → ℂ))

theorem killing_root_eq_coe (α : root_subalgebra_type H) (x : H) :
    (LieAlgebra.IsKilling.rootSystem H).root α x = (α.1 : H → ℂ) x := by
  rw [LieAlgebra.IsKilling.rootSystem_root_apply]; rfl

theorem coeff_neg_root {α β : root_subalgebra_type H} (h : (β.1 : H → ℂ) = -(α.1 : H → ℂ)) :
    root_expansion_coefficients b β = -root_expansion_coefficients b α := by
  apply root_independence_over_support b
  rw [← root_decomposition]
  have e : (LieAlgebra.IsKilling.rootSystem H).root β = -(LieAlgebra.IsKilling.rootSystem H).root α := by
    ext x; rw [killing_root_eq_coe, LinearMap.neg_apply, killing_root_eq_coe, h]; rfl
  rw [e, root_decomposition b α, ← Finset.sum_neg_distrib]
  simp only [Pi.neg_apply, neg_smul]

theorem coeff_add_root {α β γ : root_subalgebra_type H} (h : (γ.1 : H → ℂ) = (α.1 : H → ℂ) + (β.1 : H → ℂ)) :
    root_expansion_coefficients b γ = root_expansion_coefficients b α + root_expansion_coefficients b β := by
  apply coeff_additive_on_roots b
  ext x; rw [killing_root_eq_coe, LinearMap.add_apply, killing_root_eq_coe, killing_root_eq_coe, h]; rfl

theorem root_coe_injective {α β : root_subalgebra_type H} (h : (α.1 : H → ℂ) = (β.1 : H → ℂ)) : α = β := by
  apply Subtype.ext
  exact LieModule.Weight.ext fun x => congrFun h x

theorem root_nonzero_frame_derivation_lift (α : root_subalgebra_type H) : (α.1 : H → ℂ) ≠ 0 := by
  intro h0
  have := (Finset.mem_filter.mp α.2).2
  exact this h0
def integer_coefficient_map : (b.support ⊕ root_subalgebra_type H) → b.support → ℤ := Sum.elim (fun _ => 0) (root_expansion_coefficients b)

variable (v : Module.Basis (b.support ⊕ root_subalgebra_type H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (global_presentation_existence_conjecture_trivial : ∀ α : root_subalgebra_type H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 global_presentation_existence_conjecture_trivial

theorem v_in_weight_space (x) : v x ∈ genWeightSpace L (weight_map_frame_derivation_lift b x) := by
  rcases x with i | α
  · rw [hv1]
    change _ ∈ LieAlgebra.rootSpace H 0
    rw [LieAlgebra.rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  · exact global_presentation_existence_conjecture_trivial α

omit hv1 global_presentation_existence_conjecture_trivial in
theorem weight_space_independence (a : (b.support ⊕ root_subalgebra_type H) → ℂ) (y) (c : ℂ)
    (h : ∑ z, a z • v z = c • v y) : ∀ z, z ≠ y → a z = 0 := by
  classical
  have := Fintype.linearIndependent_iff.mp v.linearIndependent (fun z => a z - if z = y then c else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, h, sub_self])
  intro z hz
  simpa [hz] using this z

theorem gen_weight_component_has_weight (χ : H → ℂ) (a : (b.support ⊕ root_subalgebra_type H) → ℂ) (hu : ∑ z, a z • v z ∈ genWeightSpace L χ) :
    ∀ z, a z ≠ 0 → weight_map_frame_derivation_lift b z = χ := by
  classical
  set T := ∑ z, (if weight_map_frame_derivation_lift b z = χ then 0 else a z) • v z with hT
  set S := ∑ z, (if weight_map_frame_derivation_lift b z = χ then a z else 0) • v z with hS
  have hST : ∑ z, a z • v z = S + T := by
    rw [hS, hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have local_smoothness : S ∈ genWeightSpace L χ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · rw [← hz]; exact SMulMemClass.smul_mem _ (v_in_weight_space b v hv1 global_presentation_existence_conjecture_trivial z)
    · simp
  have analytic_approx_3 : T ∈ genWeightSpace L χ := by
    have : T = ∑ z, a z • v z - S := by rw [hST]; abel
    rw [this]; exact sub_mem hu local_smoothness
  have iterated_tower_bounds_3 : T ∈ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := by
    refine sum_mem fun z _ => ?_
    split_ifs with hz
    · simp
    · exact LieSubmodule.mem_iSup_of_mem (weight_map_frame_derivation_lift b z) (LieSubmodule.mem_iSup_of_mem hz
        (SMulMemClass.smul_mem _ (v_in_weight_space b v hv1 global_presentation_existence_conjecture_trivial z)))
  have valuation_subring_integral : T = 0 := by
    have hd := LieModule.iSupIndep_genWeightSpace ℂ H L χ
    have : T ∈ genWeightSpace L χ ⊓ ⨆ ψ, ⨆ (_ : ψ ≠ χ), genWeightSpace L ψ := ⟨analytic_approx_3, iterated_tower_bounds_3⟩
    exact (LieSubmodule.mem_bot _).mp (hd.le_bot this)
  have hz := Fintype.linearIndependent_iff.mp v.linearIndependent _ (hT.symm.trans valuation_subring_integral)
  intro z norm_nonneg_z
  by_contra kernel_nonzero
  have := hz z
  simp [kernel_nonzero] at this
  exact norm_nonneg_z this

theorem structure_constants_additive_on_weights (C : (b.support ⊕ root_subalgebra_type H) → (b.support ⊕ root_subalgebra_type H) → (b.support ⊕ root_subalgebra_type H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (kernel_nonzero : C x z y ≠ 0) :
    integer_coefficient_map b z = integer_coefficient_map b x + integer_coefficient_map b y := by
  have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace (v_in_weight_space b v hv1 global_presentation_existence_conjecture_trivial x) (v_in_weight_space b v hv1 global_presentation_existence_conjecture_trivial y)
  rw [hC] at hm
  have e := gen_weight_component_has_weight b v hv1 global_presentation_existence_conjecture_trivial _ _ hm z (by exact_mod_cast kernel_nonzero)
  rcases x with i | α <;> rcases y with j | β <;> rcases z with k | γ <;>
    simp only [weight_map_frame_derivation_lift, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero] at e <;>
    simp only [integer_coefficient_map, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero]
  · exact absurd e (root_nonzero_frame_derivation_lift γ)
  · exact absurd e.symm (root_nonzero_frame_derivation_lift β)
  · rw [root_coe_injective e]
  · exact absurd e.symm (root_nonzero_frame_derivation_lift α)
  · rw [root_coe_injective e]
  · have : (β.1 : H → ℂ) = -(α.1 : H → ℂ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
    rw [coeff_neg_root b this]; simp
  · exact coeff_add_root b e
end

section
open LieAlgebra LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base)

theorem zero_weight_implies_coroot (x) (h : integer_coefficient_map b x = 0) : ∃ i, x = Sum.inl i := by
  rcases x with i | α
  · exact ⟨i, rfl⟩
  · exact absurd h (coeff_nonzero_frame_derivation_lift b α)

theorem nonzero_weight_injective (x y) (h : integer_coefficient_map b x = integer_coefficient_map b y) (h0 : integer_coefficient_map b x ≠ 0) : x = y := by
  rcases x with i | α <;> rcases y with j | β
  · exact absurd rfl h0
  · exact absurd h.symm (coeff_nonzero_frame_derivation_lift b β)
  · exact absurd h (coeff_nonzero_frame_derivation_lift b α)
  · rw [coeff_injective_frame_derivation_lift b h]

theorem weight_total_order_trichotomy (x) : 0 ≤ integer_coefficient_map b x ∨ integer_coefficient_map b x ≤ 0 := by
  rcases x with i | α
  · exact Or.inl le_rfl
  · rcases coefficients_same_sign b α with h | h
    · exact Or.inl fun j => h j
    · exact Or.inr fun j => h j

open Classical in
theorem cartan_element_weight_is_single (k : b.support) : integer_coefficient_map b (Sum.inr k.1) = Pi.single k 1 := coeff_basis_is_single b k

theorem zero_weight_count_equals_coroot_count [DecidablePred fun x : b.support ⊕ root_subalgebra_type H => integer_coefficient_map b x = 0] :
    (Finset.univ.filter fun x : b.support ⊕ root_subalgebra_type H => integer_coefficient_map b x = 0).card = Fintype.card b.support := by
  have : (Finset.univ.filter fun x : b.support ⊕ root_subalgebra_type H => integer_coefficient_map b x = 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with i | α
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq]
      exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, iff_false]
      exact coeff_nonzero_frame_derivation_lift b α
  rw [this, Finset.card_map, Finset.card_univ]

theorem coroots_commute_frame_derivation_lift_2 (i j : b.support) :
    ⁅(((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L), (((LieAlgebra.IsKilling.rootSystem H).coroot j : H) : L)⁆ = 0 := by
  rw [← LieSubalgebra.coe_bracket, trivial_lie_zero]; rfl

variable (v : Module.Basis (b.support ⊕ root_subalgebra_type H) ℂ L)
  (hv1 : ∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L))
  (global_presentation_existence_conjecture_trivial : ∀ α : root_subalgebra_type H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ))
include hv1 global_presentation_existence_conjecture_trivial

theorem cartan_bracket_weight_eigenvalue (k : H) (y) : ⁅(k : L), v y⁆ = weight_map_frame_derivation_lift b y k • v y := by
  rcases y with j | β
  · simp only [weight_map_frame_derivation_lift, Sum.elim_inl, zero_smul]
    rw [hv1, ← LieSubalgebra.coe_bracket, trivial_lie_zero]
    simp
  · have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (global_presentation_existence_conjecture_trivial β) k
    simpa [weight_map_frame_derivation_lift] using this

theorem zero_weight_structure_constant_vanishes (C : (b.support ⊕ root_subalgebra_type H) → (b.support ⊕ root_subalgebra_type H) → (b.support ⊕ root_subalgebra_type H) → ℚ)
    (hC : ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z) (x y z) (hx : integer_coefficient_map b x = 0) (hzy : z ≠ y) :
    C x z y = 0 := by
  obtain ⟨i, rfl⟩ := zero_weight_implies_coroot b x hx
  have key := cartan_bracket_weight_eigenvalue b v hv1 global_presentation_existence_conjecture_trivial ((LieAlgebra.IsKilling.rootSystem H).coroot i) y
  rw [← hv1, hC] at key
  have := weight_space_independence b v (fun z => ((C (Sum.inl i) z y : ℚ) : ℂ)) y _ key z hzy
  exact_mod_cast this

theorem cartan_bracket_via_coroot_dot_product (k : H) (n : b.support → ℤ) (hn : ∀ j : b.support, ((j.1).1 : H → ℂ) k = n j) (x) :
    ⁅(k : L), v x⁆ = (((-(integer_coefficient_map b x ⬝ᵥ (-n))) : ℤ) : ℂ) • v x := by
  rw [cartan_bracket_weight_eigenvalue b v hv1 global_presentation_existence_conjecture_trivial]
  congr 1
  rcases x with i | α
  · simp [weight_map_frame_derivation_lift, integer_coefficient_map]
  · simp only [weight_map_frame_derivation_lift, Sum.elim_inr, integer_coefficient_map]
    have e : (α.1 : H → ℂ) k = (∑ j : b.support, root_expansion_coefficients b α j • (LieAlgebra.IsKilling.rootSystem H).root j) k := by
      rw [← killing_root_eq_coe, ← root_decomposition]
    rw [e, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, killing_root_eq_coe, hn, zsmul_eq_mul, dotProduct, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_neg, Int.cast_sum, Int.cast_mul]
end

section
variable {N : ℕ}
theorem idempotent_triple_application (A : sq_matrix N ℂ) (hA : A ^ 3 = A) (y : vec_2 N ℂ) : A *ᵥ (A *ᵥ (A *ᵥ y)) = A *ᵥ y := by
  have : A * A * A = A := by rw [← pow_two, ← pow_succ, hA]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]

theorem matrix_zero_from_vanishing_action (M : sq_matrix N ℂ) (h : ∀ y, M *ᵥ y = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [complex_matrix_mul_std_basis] at this
  simpa using this

theorem cubic_annihilation_implies_cube_zero (A : sq_matrix N ℂ) (h : ∀ y, A *ᵥ (A *ᵥ (A *ᵥ y)) = 0) : A ^ 3 = 0 := by
  apply matrix_zero_from_vanishing_action
  intro y
  rw [pow_succ, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact h y
end

def rational_structure_constants_existence : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (b : (LieAlgebra.IsKilling.rootSystem H).Base),
  ∃ (v : Module.Basis (b.support ⊕ root_subalgebra_type H) ℂ L)
    (C : (b.support ⊕ root_subalgebra_type H) → (b.support ⊕ root_subalgebra_type H) → (b.support ⊕ root_subalgebra_type H) → ℚ),
    (∀ i, v (Sum.inl i) = ((LieAlgebra.IsKilling.rootSystem H).coroot i : L)) ∧
    (∀ α : root_subalgebra_type H, v (Sum.inr α) ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ)) ∧
    ∀ x y, ⁅v x, v y⁆ = ∑ z, ((C x z y : ℚ) : ℂ) • v z

def triple_bracket_vanishing_in_root_spaces : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ (α : root_subalgebra_type H) (x : L), x ∈ LieAlgebra.rootSpace H (α.1 : H → ℂ) → ∀ y : L, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0

section
variable {N : ℕ}
theorem ad_single_eq_map_int_cast_frame_derivation_lift (L : structure_alt_jac N) (R : Type) [CommRing R] (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  unfold ad
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ i) h
end

theorem conjecture_implies_lie_algebra_diagonalization (construction_bound : conjecture_classification_statement) : lie_algebra_diagonalization := by
  intro N c h hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, house_one_le_one_house_function_and_theta_polynomials, h_apply, h_poly_ineq_2, hbase, hrank, hh⟩ := construction_bound N c h hc hK h3 hz
  obtain ⟨h1, h2⟩ := invertible_matrix_mul_inv E hE
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Int.cast : ℤ → ℂ) := hb
  have hanti : ∀ i j, (∑ a, E a i • c a) *ᵥ (fun r => E r j) = -((∑ a, E a j • c a) *ᵥ (fun r => E r i)) :=
    fun i j => vec_product_antisymmetric c hc.1 _ _
  have halt := structure_constants_antisymmetric E hE (fun i => ∑ a, E a i • c a) C hb' hanti
  have det_ratio_eq := structure_constants_jacobi_identity E hE c C hb' (commutator_equals_vec_product c hc.2)
  let L : structure_alt_jac N := ⟨C, halt, det_ratio_eq⟩
  have h_locally_principal : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)} := by
    intro i j hi
    rw [ad_single_eq_map_int_cast_frame_derivation_lift, map_int_cast_id]
    exact single_col_in_span (C i) j fun k hk => h_apply i j k hi hk
  let H : frobenius_lift_framework.graded_structure N l := ⟨L, wt, hgr, house_one_le_one_house_function_and_theta_polynomials, h_locally_principal⟩
  have hconj : ∀ i, (C i).map (Int.cast : ℤ → ℂ) = E⁻¹ * (∑ a, E a i • c a) * E := by
    intro i; rw [Matrix.mul_assoc, hb' i, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have block_sign_matrix : ∀ y, ad H.L ℂ y = E⁻¹ * ad_equivariance c (E *ᵥ y) * E := by
    intro y
    show (∑ i, y i • (C i).map (Int.cast : ℤ → ℂ)) = E⁻¹ * (∑ k, (E *ᵥ y) k • c k) * E
    rw [matrix_vec_reindex_sum]
    simp only [hconj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨l, H, μ, E⁻¹, ⟨?_, ?_, hbase, hrank⟩, unit_det_implies_unit_matrix E hE, ?_, ?_⟩
  · refine rational_det_nonzero_via_conjugation E _ hE hK _ ?_
    ext i j
    rw [← integer_trace_form_congruence E hE c C hb' i j]
    simp [transpose_relation]
    rfl
  · intro i hi
    rw [ad_single_eq_map_int_cast_frame_derivation_lift, map_int_cast_id]
    exact nilpotent_conjugacy_preservation E (∑ a, E a i • c a) hE (C i) (hconj i) (h_poly_ineq_2 i hi)
  · intro x
    rw [block_sign_matrix, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, Matrix.mul_assoc (E⁻¹ * ad_equivariance c x) E E⁻¹, h2,
      Matrix.mul_one]
  · have := congrArg (fun M => E⁻¹ * M * E⁻¹) hh
    rw [← Matrix.mul_assoc E⁻¹ E, h1, Matrix.one_mul] at this
    rw [← this, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem hq_implies_frame_derivation_lift_2 (hq : lie_algebra_structure_matrix_form) : conjecture_classification_statement := by
  intro N c h0 hc hK h3 hz
  obtain ⟨l, E, C, wt, μ, hE, hb, hgr, house_one_le_one_house_function_and_theta_polynomials, h_apply, h_poly_ineq_2, hbase, hrank, hh⟩ := hq N c h0 hc hK h3 hz
  have hb' : ∀ i, (∑ a, E a i • c a) * E = E * (C i).map (Rat.cast : ℚ → ℂ) := hb
  obtain ⟨D, main_hypothesis_structure_hypothesis_chains_and_bounded_existence, hD, house_zero_eq_zero_house_function_and_theta_polynomials, hbz⟩ := clear_denominators_preserving_eigenrelation c E C hb'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨l, (D : ℂ) • E, main_hypothesis_structure_hypothesis_chains_and_bounded_existence, wt, μ, ?_, hbz, ?_, house_one_le_one_house_function_and_theta_polynomials, ?_, ?_, hbase, hrank, ?_⟩
  · rw [Matrix.det_smul]; exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hD0)) hE
  · intro i j k h1; exact hgr i j k (fun h2 => h1 ((house_zero_eq_zero_house_function_and_theta_polynomials i k j).mpr h2))
  · intro i j k hi hk; exact (house_zero_eq_zero_house_function_and_theta_polynomials i k j).mpr (h_apply i j k hi hk)
  · intro i hi
    have e : (∑ a, ((D : ℂ) • E) a i • c a) = (D : ℂ) • ∑ a, E a i • c a := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    have h_g3_fixed : (∑ a, E a i • c a) ^ 3 = 0 := h_poly_ineq_2 i hi
    show (∑ a, ((D : ℂ) • E) a i • c a) ^ 3 = 0
    rw [e, smul_pow, h_g3_fixed, smul_zero]
  · rw [Matrix.mul_smul, hh, Matrix.smul_mul]

theorem hq_implies_frame_derivation_lift_3 (hq : lie_algebra_structure_matrix_form) : lie_algebra_diagonalization := conjecture_implies_lie_algebra_diagonalization (hq_implies_frame_derivation_lift_2 hq)

theorem hI_implies_hq (hI : lie_algebra_structure_linear_independent_form) : lie_algebra_structure_matrix_form := by
  intro N c h0 hc hK h3 hz
  obtain ⟨ι, _, l, v, C, wt, μ, hli, hcard, boolean_component_weight, hgr, house_one_le_one_house_function_and_theta_polynomials, h_apply, h_poly_ineq_2, hbase, hrank, hh⟩ :=
    hI N c h0 hc hK h3 hz
  classical
  let e : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hcol : ∀ a, (fun r => (Matrix.of fun r a => v (e a) r) r a) = v (e a) := fun a => rfl
  refine ⟨l, Matrix.of fun r a => v (e a) r, fun a => Matrix.of fun k j => C (e a) (e k) (e j),
    fun a => wt (e a), μ, linear_independent_eigenvectors_det_is_unit e v hli, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    rw [hcol]
    exact eigenvector_matrix_conjugation_rational e v (ad_equivariance c (v (e a))) (C (e a)) (boolean_component_weight (e a))
  · intro a j k h1; exact hgr (e a) (e j) (e k) h1
  · intro a b h1 h2; exact e.injective (house_one_le_one_house_function_and_theta_polynomials _ _ h1 h2)
  · intro a j k hi hk; exact h_apply (e a) (e j) (e k) hi (fun h => hk (e.injective h))
  · intro a hi; rw [hcol]; exact h_poly_ineq_2 (e a) hi
  · intro k; obtain ⟨i, hi⟩ := hbase.1 k; exact ⟨e.symm i, by simpa using hi⟩
  · intro a; exact hbase.2 (e a)
  · convert (filter_card_invariant_under_equiv e (fun i => wt i = 0)).trans hrank
  · exact eigenvector_matrix_diagonal_conjugation e v (ad_equivariance c h0) (fun i => (((-(wt i ⬝ᵥ μ) : ℤ)) : ℂ)) hh

theorem hI_implies (hI : lie_algebra_structure_linear_independent_form) : lie_algebra_diagonalization := hq_implies_frame_derivation_lift_3 (hI_implies_hq hI)

set_option maxHeartbeats 1000000 in
theorem hA_hB_implies_hI (hA : rational_structure_constants_existence) (hB : triple_bracket_vanishing_in_root_spaces) : lie_algebra_structure_linear_independent_form := by
  intro N c h0 hc hK h3 hz
  letI := lie_ring_from_structure_constants hc.1 hc.2
  letI := lie_algebra_from_structure_constants hc.1 hc.2
  haveI := lie_algebra_is_killing_from_structure_constants hc.1 hc.2 hK
  have h_g3_fixed : (∑ i, h0 i • c i) ^ 3 = ∑ i, h0 i • c i := h3
  obtain ⟨H, hH, conductor_discriminant_bound_height_and_lattice_definitions⟩ := exists_cartan_subalgebra_from_cube_condition hc.1 hc.2 h0 h_g3_fixed
  haveI := hH
  obtain ⟨b⟩ := RootPairing.nonempty_base (LieAlgebra.IsKilling.rootSystem H)
  obtain ⟨v, C, hv1, global_presentation_existence_conjecture_trivial, hC⟩ := hA (lie_module_type c) H b
  let kappa_injective : H := ⟨h0, conductor_discriminant_bound_height_and_lattice_definitions⟩
  have shifted_poly_eq : ∀ y : lie_module_type c, ⁅(kappa_injective : lie_module_type c), ⁅(kappa_injective : lie_module_type c), ⁅(kappa_injective : lie_module_type c), y⁆⁆⁆ = ⁅(kappa_injective : lie_module_type c), y⁆ :=
    fun y => idempotent_triple_application _ h_g3_fixed y
  have complex_sign_to_zmod2 : ∀ j : b.support, ∃ n : ℤ, ((j.1).1 : H → ℂ) kappa_injective = n := by
    intro j
    rcases weight_of_cartan_element_bounded kappa_injective shifted_poly_eq j.1.1 with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose n hn using complex_sign_to_zmod2
  have hinj : ∀ z : lie_module_type c, (∀ y : lie_module_type c, ⁅z, ⁅(kappa_injective : lie_module_type c), y⁆⁆ = 0) → z = 0 := by
    intro z hzy
    apply hz z
    apply matrix_zero_from_vanishing_action
    intro y
    rw [← Matrix.mulVec_mulVec]
    exact hzy y
  let s : Fin (Fintype.card b.support) ≃ b.support := (Fintype.equivFin b.support).symm
  have hwt : ∀ x y : b.support ⊕ root_subalgebra_type H, (fun k => integer_coefficient_map b x (s k)) = (fun k => integer_coefficient_map b y (s k)) →
      integer_coefficient_map b x = integer_coefficient_map b y := by
    intro x y h; funext j; have := congrFun h (s.symm j); simpa using this
  refine ⟨b.support ⊕ root_subalgebra_type H, inferInstance, Fintype.card b.support, fun x => v x, C,
    fun x k => integer_coefficient_map b x (s k), fun k => -n (s k), v.linearIndependent, ?_, fun x y => hC x y, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← Module.finrank_eq_card_basis v]; exact Module.finrank_fin_fun ℂ
  · intro x y z kernel_nonzero; funext k; simp [structure_constants_additive_on_weights b v hv1 global_presentation_existence_conjecture_trivial C hC x y z kernel_nonzero]
  · intro x y h1 h2
    apply nonzero_weight_injective b x y (hwt x y h1)
    intro k_nonneg; apply h2; funext k; simp [k_nonneg]
  · intro x y z hx hzy
    apply zero_weight_structure_constant_vanishes b v hv1 global_presentation_existence_conjecture_trivial C hC x y z _ hzy
    funext j; have := congrFun hx (s.symm j); simpa using this
  · intro x hx
    rcases x with i | α
    · exact absurd (by funext k; rfl) hx
    · apply cubic_annihilation_implies_cube_zero
      intro y
      exact hB (lie_module_type c) H kappa_injective shifted_poly_eq hinj α (v (Sum.inr α)) (global_presentation_existence_conjecture_trivial α) y
  · intro k
    refine ⟨Sum.inr (s k).1, ?_⟩
    funext k'
    classical
    show integer_coefficient_map b (Sum.inr (s k).1) (s k') = _
    rw [cartan_element_weight_is_single b (s k)]
    simp [Pi.single_apply, s.injective.eq_iff]
  · intro x
    rcases weight_total_order_trichotomy b x with h | h
    · exact Or.inl fun k => by simpa using h (s k)
    · exact Or.inr fun k => by simpa using h (s k)
  · have : (Finset.univ.filter fun x : b.support ⊕ root_subalgebra_type H => (fun k => integer_coefficient_map b x (s k)) = 0) =
        (Finset.univ.filter fun x : b.support ⊕ root_subalgebra_type H => integer_coefficient_map b x = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; funext j; have := congrFun h (s.symm j); simpa using this
      · intro h; funext k; simp [h]
    rw [this]
    convert zero_weight_count_equals_coroot_count b
  · intro x
    have e := cartan_bracket_via_coroot_dot_product b v hv1 global_presentation_existence_conjecture_trivial kappa_injective n hn x
    have hd : ((fun k => integer_coefficient_map b x (s k)) ⬝ᵥ fun k => -n (s k)) = integer_coefficient_map b x ⬝ᵥ (-n) := by
      simp only [dotProduct, Pi.neg_apply]
      exact Equiv.sum_comp s (fun j => integer_coefficient_map b x j * -n j)
    rw [hd]
    exact e

theorem hA_hB_implies (hA : rational_structure_constants_existence) (hB : triple_bracket_vanishing_in_root_spaces) : lie_algebra_diagonalization := hI_implies (hA_hB_implies_hI hA hB)

section
open LieAlgebra LieModule LieAlgebra.IsKilling

def chain_length_at_most_two_frame_derivation_lift_3 : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H),
  (∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆) → (∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0) →
  ∀ α β : Weight ℂ H L, α.IsNonZero → chainLength α β ≤ 2

theorem chain_length_implies_hB (hG : chain_length_at_most_two_frame_derivation_lift_3) : triple_bracket_vanishing_in_root_spaces := by
  intro L _ _ _ _ H _ h h3 hinj α x hx y
  have hα : (α.1).IsNonZero := (Finset.mem_filter.mp α.2).2
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0 := by
    intro χ y hy
    have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hx
      (lie_mem_genWeightSpace_of_mem_genWeightSpace hx (lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy))
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let β : Weight ℂ H L := ⟨χ, hχ⟩
    by_contra kernel_nonzero
    have exists_integer_valued_element_sharing_kernel : rootSpace H ((3 : ℤ) • (α.1 : H → ℂ) + β) ≠ ⊥ := by
      intro h0
      have e : (α.1 : H → ℂ) + ((α.1 : H → ℂ) + ((α.1 : H → ℂ) + χ)) = (3 : ℤ) • (α.1 : H → ℂ) + β := by
        change _ = (3 : ℤ) • (α.1 : H → ℂ) + χ
        funext k; simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]; push_cast
        simp only [Pi.mul_apply, Pi.ofNat_apply]; ring
      rw [e] at hm
      change _ ∈ rootSpace H _ at hm
      rw [h0] at hm
      exact kernel_nonzero ((LieSubmodule.mem_bot _).mp hm)
    rw [rootSpace_zsmul_add_ne_bot_iff α.1 β hα 3] at exists_integer_valued_element_sharing_kernel
    have h1 := chainTopCoeff_add_chainBotCoeff α.1 β
    have h2 := hG L H h h3 hinj α.1 β hα
    omega
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, lie_add, h₁, h₂, add_zero]
end

theorem hA_chain_length_implies (hA : rational_structure_constants_existence) (hG : chain_length_at_most_two_frame_derivation_lift_3) : lie_algebra_diagonalization := hA_hB_implies hA (chain_length_implies_hB hG)


section
open LieAlgebra LieModule LieAlgebra.IsKilling

def rational_structure_constants : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra], ∃ e : root_subalgebra_type H → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : root_subalgebra_type H, (γ.1 : H → ℂ) = α.1 + β.1 → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : root_subalgebra_type H, (β.1 : H → ℂ) = -(α.1 : H → ℂ) → ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L)

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem sum_single_smul_eq_smul {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → L) (z0 : ι) (c : ℚ) :
    ∑ z, (((Pi.single z0 c : ι → ℚ) z : ℚ) : ℂ) • w z = (c : ℂ) • w z0 := by
  rw [Finset.sum_eq_single z0]
  · simp
  · intro z _ hz; simp [Pi.single_apply, hz]
  · simp

theorem coroot_in_integer_span_of_simple_roots (b : (LieAlgebra.IsKilling.rootSystem H).Base) (α : root_subalgebra_type H) :
    ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) =
      ((coroot α.1 : H) : L) := by
  have h1 := b.coroot_mem_span_int α
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, ?_⟩
  rw [← rootSystem_coroot_apply, ← hc]
  simp [Int.cast_smul_eq_zsmul]
end

section
open LieAlgebra LieModule LieAlgebra.IsKilling

theorem rational_structure_implies_hA (hq : rational_structure_constants) : rational_structure_constants_existence := by
  intro L _ _ _ _ H _ b
  classical
  obtain ⟨e, he, bound_add_diophantine_approximation_bounds_7, hneg⟩ := hq L H
  set cr : b.support → L := fun i => (((LieAlgebra.IsKilling.rootSystem H).coroot i : H) : L) with h_basis_ext
  set w : b.support ⊕ root_subalgebra_type H → L := Sum.elim cr e with hw
  have hind : iSupIndep fun χ : H → ℂ => (genWeightSpace L χ : Submodule ℂ L) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℂ H L)
  have h_cr_in_gen_weight : ∀ i, cr i ∈ (genWeightSpace L (0 : H → ℂ) : Submodule ℂ L) := by
    intro i
    change cr i ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L)
    rw [rootSpace_zero_eq]
    exact ((LieAlgebra.IsKilling.rootSystem H).coroot i).2
  have h_lin_indep_2 : LinearIndependent ℂ cr := by
    have h0 : LinearIndependent ℂ (fun i : b.support => ((LieAlgebra.IsKilling.rootSystem H).coroot i : H)) :=
      b.linearIndepOn_coroot
    exact h0.map' H.toSubmodule.subtype (Submodule.ker_subtype _)
  have h_injective_10 : Function.Injective (fun α : root_subalgebra_type H => (α.1 : H → ℂ)) := by
    intro α β h; exact root_coe_injective h
  have h_lin_indep_11 : LinearIndependent ℂ e :=
    (hind.comp h_injective_10).linearIndependent _ (fun α => (he α).1) (fun α => (he α).2)
  have hdis : Disjoint (Submodule.span ℂ (Set.range cr)) (Submodule.span ℂ (Set.range e)) := by
    refine (hind (0 : H → ℂ)).mono ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h_cr_in_gen_weight i
    · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
      exact Submodule.mem_iSup_of_mem (α.1 : H → ℂ) (Submodule.mem_iSup_of_mem (root_nonzero_frame_derivation_lift α) (he α).1)
  have hli : LinearIndependent ℂ w := h_lin_indep_2.sum_type h_lin_indep_11 hdis
  have cubic_diophantine_bound_for_helper_fn : Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) = ⊤ := by
    have hr : (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) =
        (LieAlgebra.IsKilling.rootSystem H).coroot '' (b.support : Set (root_subalgebra_type H)) := by
      ext x; simp
    rw [hr, b.span_coroot_support]
    exact RootPairing.IsRootSystem.span_coroot_eq_top
  have exists_integer_valued_element_sharing_kernel : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    have h_in_ideal_prod : (⨆ χ : H → ℂ, (genWeightSpace L χ : Submodule ℂ L)) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top, LieSubmodule.top_toSubmodule]
    rw [← h_in_ideal_prod, iSup_le_iff]
    intro χ
    by_cases h_embed_exists : χ = 0
    · subst h_embed_exists
      intro x hx
      change x ∈ ((rootSpace H 0 : LieSubmodule ℂ H L) : Submodule ℂ L) at hx
      rw [rootSpace_zero_eq] at hx
      have h1 : (⟨x, hx⟩ : H) ∈ Submodule.span ℂ (Set.range fun i : b.support => (LieAlgebra.IsKilling.rootSystem H).coroot i) := by
        rw [cubic_diophantine_bound_for_helper_fn]; exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := H.toSubmodule.subtype) h1
      rw [← Submodule.span_image, ← Set.range_comp] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
    · by_cases hbot : genWeightSpace L χ = ⊥
      · rw [hbot]; simp
      · let β : Weight ℂ H L := ⟨χ, hbot⟩
        have hβ : β.IsNonZero := fun h0 => h_embed_exists h0
        let α : root_subalgebra_type H := ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
        intro x hx
        have h1 := finrank_rootSpace_eq_one β hβ
        have hex : e α ∈ rootSpace H (β : H → ℂ) := (he α).1
        have kernel_nonzero : (⟨e α, hex⟩ : rootSpace H (β : H → ℂ)) ≠ 0 := by
          intro h0; apply (he α).2; exact congrArg Subtype.val h0
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ kernel_nonzero).mp h1 ⟨x, hx⟩
        have hx' : x = c • e α := by
          have := congrArg Subtype.val hc; simpa using this.symm
        rw [hx']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr α, rfl⟩)
  have log_height_rational_bound : ∀ x y, ∃ q : (b.support ⊕ root_subalgebra_type H) → ℚ, ⁅w x, w y⁆ = ∑ z, ((q z : ℚ) : ℂ) • w z := by
    rintro (i | α) (j | β)
    · refine ⟨0, ?_⟩
      simp only [hw, Sum.elim_inl, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero]
      exact coroots_commute_frame_derivation_lift_2 b i j
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he β).1 ((LieAlgebra.IsKilling.rootSystem H).coroot i)
      have hn := apply_coroot_eq_cast (i.1.1) β.1
      refine ⟨Pi.single (Sum.inr β) (((chainBotCoeff (i.1.1 : H → ℂ) β.1 : ℤ) - (chainTopCoeff (i.1.1 : H → ℂ) β.1 : ℤ) : ℤ) : ℚ), ?_⟩
      rw [sum_single_smul_eq_smul]
      simp only [hw, h_basis_ext, Sum.elim_inl, Sum.elim_inr]
      rw [← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rfl
    · have hact := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (he α).1 ((LieAlgebra.IsKilling.rootSystem H).coroot j)
      have hn := apply_coroot_eq_cast (j.1.1) α.1
      refine ⟨Pi.single (Sum.inr α) (-(((chainBotCoeff (j.1.1 : H → ℂ) α.1 : ℤ) - (chainTopCoeff (j.1.1 : H → ℂ) α.1 : ℤ) : ℤ) : ℚ)), ?_⟩
      rw [sum_single_smul_eq_smul]
      simp only [hw, h_basis_ext, Sum.elim_inl, Sum.elim_inr]
      rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module, hact, rootSystem_coroot_apply, hn]
      push_cast; rw [neg_smul]
    · by_cases hz : (β.1 : H → ℂ) = -(α.1 : H → ℂ)
      · obtain ⟨q0, zero_character_bounded_denominator⟩ := hneg α β hz
        obtain ⟨c, hc⟩ := coroot_in_integer_span_of_simple_roots b α
        refine ⟨Sum.elim (fun i => q0 * c i) 0, ?_⟩
        simp only [hw, Sum.elim_inr]
        rw [zero_character_bounded_denominator, ← hc, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero,
          add_zero, Finset.smul_sum, smul_smul, Rat.cast_mul, Rat.cast_intCast, h_basis_ext]
      · by_cases hγ : ∃ γ : root_subalgebra_type H, (γ.1 : H → ℂ) = α.1 + β.1
        · obtain ⟨γ, hγ⟩ := hγ
          obtain ⟨q0, zero_character_bounded_denominator⟩ := bound_add_diophantine_approximation_bounds_7 α β γ hγ
          refine ⟨Pi.single (Sum.inr γ) q0, ?_⟩
          rw [sum_single_smul_eq_smul]; exact zero_character_bounded_denominator
        · refine ⟨0, ?_⟩
          simp only [Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero, hw, Sum.elim_inr]
          have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace (he α).1 (he β).1
          by_cases hbot : genWeightSpace L ((α.1 : H → ℂ) + (β.1 : H → ℂ)) = ⊥
          · rw [hbot] at hm; exact (LieSubmodule.mem_bot _).mp hm
          · exfalso
            let δ : Weight ℂ H L := ⟨_, hbot⟩
            have hδ : δ.IsNonZero := by
              intro h0
              apply hz
              have k_nonneg : (α.1 : H → ℂ) + (β.1 : H → ℂ) = 0 := h0
              funext k
              have := congrFun k_nonneg k
              simp only [Pi.add_apply, Pi.zero_apply] at this
              simp only [Pi.neg_apply]
              linear_combination this
            exact hγ ⟨⟨δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ⟩⟩, rfl⟩
  choose C hC using log_height_rational_bound
  refine ⟨Module.Basis.mk hli exists_integer_valued_element_sharing_kernel, fun x z y => C x y z, ?_, ?_, ?_⟩
  · intro i; rw [Module.Basis.mk_apply]; rfl
  · intro α; rw [Module.Basis.mk_apply]; exact (he α).1
  · intro x y; simp only [Module.Basis.mk_apply]; exact hC x y
end

theorem rational_structure_and_chain_length_implies (hq : rational_structure_constants) (hG : chain_length_at_most_two_frame_derivation_lift_3) : lie_algebra_diagonalization := hA_chain_length_implies (rational_structure_implies_hA hq) hG

end almost_complex_lattice_automorphic.evaluation_subspace
