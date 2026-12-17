import Mathlib
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL.rational_matrix_norm_bounds

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.GL

theorem linear_map_expand_single {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (y : Fin n → ℚ) :
    ∑ j, y j * L (Pi.single j 1) = L y := by
  have hy : y = ∑ j, y j • (Pi.single j (1 : ℚ) : Fin n → ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul]

theorem dual_basis_complex_identity {n s' ℓ : ℕ} (μ : Fin n → ℚ) (κ : Fin n → Fin s' → ℚ) (κ' : Fin n → Fin ℓ → ℚ)
    (a : Fin s') (h1 : ∀ i, ∑ j, μ j * κ j i = if a = i then 1 else 0)
    (h2 : ∀ i, ∑ j, μ j * κ' j i = 0) (v : Fin s' → ℂ) (w : Fin ℓ → ℂ) :
    ∑ j, ((μ j : ℚ) : ℂ) * (∑ i, ((κ j i : ℚ) : ℂ) * v i + ∑ i, ((κ' j i : ℚ) : ℂ) * w i) = v a := by
  have e1 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ j i : ℚ) : ℂ) * v i) = (if a = i then 1 else 0) * v i := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * v i) (h1 i)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i) = 0 := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * w i) (h2 i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i))]
  simp_rw [e1, e2]
  simp

theorem rational_submodule_basis_decomposition_rational_matrix_norm_bounds : ideal_geometry_conjectures.GL.rational_submodule_basis_decomposition_gluing_data_and_stability := by
  intro n Λ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  let fin_basis := Module.finBasis ℚ Λ
  let coefficient_sum_norm := Module.finBasis ℚ W
  let P := Λ.projectionOnto W hW
  let Q := W.projectionOnto Λ hW.symm
  let germ_data_structure : Fin (Module.finrank ℚ Λ) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ fin_basis.repr.toLinearMap ∘ₗ P
  let dual_eval_map_2 : Fin (Module.finrank ℚ W) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ coefficient_sum_norm.repr.toLinearMap ∘ₗ Q
  have hLμ : ∀ a i, germ_data_structure i (fin_basis a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [germ_data_structure, P, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have germ_data_zero : ∀ a i, germ_data_structure i (coefficient_sum_norm a : Fin n → ℚ) = 0 := by
    intro a i
    simp [germ_data_structure, P, Submodule.projectionOnto_apply_right]
  have h_coeff_zero_5 : ∀ a i, dual_eval_map_2 i (fin_basis a : Fin n → ℚ) = 0 := by
    intro a i
    simp [dual_eval_map_2, Q, Submodule.projectionOnto_apply_right]
  have eval_identity_2 : ∀ a i, dual_eval_map_2 i (coefficient_sum_norm a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [dual_eval_map_2, Q, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have h_all_zero : ∀ i, ∀ v ∈ Λ, dual_eval_map_2 i v = 0 := by
    intro i v boolean_component_weight
    have : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).mpr boolean_component_weight
    simp [dual_eval_map_2, this]
  have h_frobenius_defect_eq : ∀ x : Fin n → ℚ, x = ∑ i, germ_data_structure i x • (fin_basis i : Fin n → ℚ) + ∑ i, dual_eval_map_2 i x • (coefficient_sum_norm i : Fin n → ℚ) := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hW x
    have hp : (P x : Fin n → ℚ) = ∑ i, germ_data_structure i x • (fin_basis i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (fin_basis.sum_repr (P x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    have hq : (Q x : Fin n → ℚ) = ∑ i, dual_eval_map_2 i x • (coefficient_sum_norm i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (coefficient_sum_norm.sum_repr (Q x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    rw [← hp, ← hq]
    rw [Submodule.projection_apply, Submodule.projection_apply] at h1
    exact h1.symm
  refine ⟨Module.finrank ℚ Λ, Module.finrank ℚ W, fun i => (fin_basis i : Fin n → ℚ),
    fun i => (coefficient_sum_norm i : Fin n → ℚ), fun j i => germ_data_structure i (Pi.single j 1), fun j i => dual_eval_map_2 i (Pi.single j 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hW
    simpa using this
  · exact fin_basis.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (fin_basis i).2
    · intro v boolean_component_weight
      have := fin_basis.sum_repr ⟨v, boolean_component_weight⟩
      have h2 : v = ∑ i, fin_basis.repr ⟨v, boolean_component_weight⟩ i • (fin_basis i : Fin n → ℚ) := by
        have h3 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    exact h_frobenius_defect_eq _
  · intro j
    constructor
    · intro h
      funext i
      exact h_all_zero i _ h
    · intro h
      rw [h_frobenius_defect_eq (Pi.single j 1)]
      have h0 : ∀ i, dual_eval_map_2 i (Pi.single j 1) = 0 := fun i => congrFun h i
      simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (fin_basis i).2
  · intro x hx
    funext a
    have := h_all_zero a _ hx
    rw [map_sum] at this
    simpa [map_smul, eval_identity_2] using this
  · intro u inj_pair_variable h_intro_35 heq
    have hz := fun j => congrFun heq j
    simp only at hz
    have cross_product_proportionality : ∀ a (inj_pair_variable : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((fin_basis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((germ_data_structure i (Pi.single j 1) : ℚ) : ℂ) * (u i + inj_pair_variable.1 i) +
          ∑ i, ((dual_eval_map_2 i (Pi.single j 1) : ℚ) : ℂ) * inj_pair_variable.2 i) = u a + inj_pair_variable.1 a := by
      intro a inj_pair_variable
      refine dual_basis_complex_identity _ _ _ a (fun i => ?_) (fun i => ?_) (fun i => u i + inj_pair_variable.1 i) inj_pair_variable.2
      · rw [linear_map_expand_single, hLμ]
      · rw [linear_map_expand_single, h_coeff_zero_5]
    have graded_eigenvector_fixed : ∀ a (inj_pair_variable : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((coefficient_sum_norm a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((germ_data_structure i (Pi.single j 1) : ℚ) : ℂ) * (u i + inj_pair_variable.1 i) +
          ∑ i, ((dual_eval_map_2 i (Pi.single j 1) : ℚ) : ℂ) * inj_pair_variable.2 i) = inj_pair_variable.2 a := by
      intro a inj_pair_variable
      simp_rw [add_comm (∑ i, ((germ_data_structure i (Pi.single _ 1) : ℚ) : ℂ) * (u i + inj_pair_variable.1 i))]
      refine dual_basis_complex_identity _ _ _ a (fun i => ?_) (fun i => ?_) inj_pair_variable.2 (fun i => u i + inj_pair_variable.1 i)
      · rw [linear_map_expand_single, eval_identity_2]
      · rw [linear_map_expand_single, germ_data_zero]
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have := cross_product_proportionality a inj_pair_variable
      rw [show (∑ j, (((fin_basis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((germ_data_structure i (Pi.single j 1) : ℚ) : ℂ) * (u i + inj_pair_variable.1 i) +
          ∑ i, ((dual_eval_map_2 i (Pi.single j 1) : ℚ) : ℂ) * inj_pair_variable.2 i)) =
          ∑ j, (((fin_basis a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((germ_data_structure i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_intro_35.1 i) +
          ∑ i, ((dual_eval_map_2 i (Pi.single j 1) : ℚ) : ℂ) * h_intro_35.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], cross_product_proportionality a h_intro_35] at this
      exact (add_left_cancel this).symm
    · have := graded_eigenvector_fixed a inj_pair_variable
      rw [show (∑ j, (((coefficient_sum_norm a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((germ_data_structure i (Pi.single j 1) : ℚ) : ℂ) * (u i + inj_pair_variable.1 i) +
          ∑ i, ((dual_eval_map_2 i (Pi.single j 1) : ℚ) : ℂ) * inj_pair_variable.2 i)) =
          ∑ j, (((coefficient_sum_norm a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((germ_data_structure i (Pi.single j 1) : ℚ) : ℂ) * (u i + h_intro_35.1 i) +
          ∑ i, ((dual_eval_map_2 i (Pi.single j 1) : ℚ) : ℂ) * h_intro_35.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], graded_eigenvector_fixed a h_intro_35] at this
      exact this.symm


theorem linear_indep_on_extraction {n ℓ : ℕ} (v : Fin n → Fin ℓ → ℚ) :
    ∃ I : Finset (Fin n), LinearIndepOn ℚ v (I : Set (Fin n)) ∧
      ∀ i, v i ∈ Submodule.span ℚ (v '' (I : Set (Fin n))) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn ℚ v (I : Set (Fin n)))
    Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.2, fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.mpr hi))
  · by_contra exists_integer_valued_element_sharing_kernel
    have h_algebraic_indep_2 : LinearIndepOn ℚ v ((insert i I : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hI.2, exists_integer_valued_element_sharing_kernel⟩
    have := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_algebraic_indep_2⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem adjugate_integer_bound {ℓ : ℕ} (compatible_homomorphism_data : Matrix (Fin ℓ) (Fin ℓ) ℤ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ k l, |compatible_homomorphism_data k l| ≤ X) (i j : Fin ℓ) : |compatible_homomorphism_data.adjugate i j| ≤ ℓ.factorial * X ^ ℓ := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := compatible_homomorphism_data.updateRow j (Pi.single i 1)) (x := X) ?_
  · simpa [nsmul_eq_mul] using h
  · intro k l
    simp only [AbsoluteValue.abs_apply]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
        omega
      · simp [hl]
        omega
    · rw [Matrix.updateRow_ne hk]
      exact hX k l

theorem mulVec_complex_norm_bound {ℓ : ℕ} (algebraic_structure_data_centralizer_adjoin_approximation : Matrix (Fin ℓ) (Fin ℓ) ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i j, ‖algebraic_structure_data_centralizer_adjoin_approximation i j‖ ≤ K) (y : Fin ℓ → ℂ) : ‖Matrix.mulVec algebraic_structure_data_centralizer_adjoin_approximation y‖ ≤ ℓ * K * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, algebraic_structure_data_centralizer_adjoin_approximation i j * y j‖ ≤ ∑ j, ‖algebraic_structure_data_centralizer_adjoin_approximation i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ℓ, K * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hK i j) (norm_le_pi_norm y j) (norm_nonneg _) hK0
    _ = ℓ * K * ‖y‖ := by simp; ring

theorem norm_bound_integer_matrix_mulVec {ℓ : ℕ} (compatible_homomorphism_data : Matrix (Fin ℓ) (Fin ℓ) ℤ) (differentiability_of_matrix_determinant : compatible_homomorphism_data.det ≠ 0) (X : ℤ)
    (hX1 : 1 ≤ X) (hX : ∀ k l, |compatible_homomorphism_data k l| ≤ X) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * ‖Matrix.mulVec (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)) E‖ := by
  have hadj : (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)).adjugate = compatible_homomorphism_data.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate compatible_homomorphism_data).symm
  have h_det_map : (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)).det = (compatible_homomorphism_data.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det compatible_homomorphism_data).symm
  have key : (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)).det • E =
      Matrix.mulVec (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)).adjugate (Matrix.mulVec (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)) E) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : ‖E‖ ≤ ‖(compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)).det • E‖ := by
    rw [norm_smul, h_det_map]
    have : (1 : ℝ) ≤ ‖(compatible_homomorphism_data.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs differentiability_of_matrix_determinant
    nlinarith [norm_nonneg E]
  rw [key] at h1
  refine h1.trans (mulVec_complex_norm_bound _ _ (by positivity) (fun i j => ?_) _)
  rw [hadj, Matrix.map_apply, Complex.norm_intCast]
  have := adjugate_integer_bound compatible_homomorphism_data X hX1 hX i j
  have h2 : ((|compatible_homomorphism_data.adjugate i j| : ℤ) : ℝ) ≤ ((ℓ.factorial * X ^ ℓ : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

theorem norm_bound_rational_matrix_mulVec (ℓ d0 : ℕ) (moller_character_formula : 1 ≤ d0) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ)
    (hA : LinearIndependent ℚ (fun k => A k)) (z : Fin ℓ → Fin ℓ → ℤ)
    (hz : ∀ k l, (d0 : ℚ) * A k l = z k l) (shift_le_out : ℝ) (h_l1_norm_height : 1 ≤ shift_le_out)
    (hb : ∀ k l, |((A k l : ℚ) : ℝ)| ≤ shift_le_out) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ ℓ * ℓ.factorial * (2 * d0 * shift_le_out) ^ ℓ * d0 *
      ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
  let compatible_homomorphism_data : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of z
  have is_unit_preserved_under_ring_map : compatible_homomorphism_data.map (Int.cast : ℤ → ℚ) = (d0 : ℚ) • A := by
    ext k l
    simp [compatible_homomorphism_data, ← hz k l]
  have h_det_factorization : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero
  have differentiability_of_matrix_determinant : compatible_homomorphism_data.det ≠ 0 := by
    intro h0
    have h1 : ((compatible_homomorphism_data.det : ℤ) : ℚ) = (compatible_homomorphism_data.map (Int.cast : ℤ → ℚ)).det :=
      (Int.castRingHom ℚ).map_det compatible_homomorphism_data
    rw [is_unit_preserved_under_ring_map, Matrix.det_smul, h0, Int.cast_zero] at h1
    have hd : (d0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hd) h_det_factorization h1.symm
  have one_le_d : (1 : ℝ) ≤ d0 := by exact_mod_cast moller_character_formula
  set X : ℤ := max ⌈(d0 : ℝ) * shift_le_out⌉ 1 with h_ratio_quantity_eq
  have hX1 : 1 ≤ X := le_max_right _ _
  have hzr : ∀ k l, ((z k l : ℤ) : ℝ) = (d0 : ℝ) * ((A k l : ℚ) : ℝ) := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hz k l)
    push_cast at this
    exact this.symm
  have hX : ∀ k l, |compatible_homomorphism_data k l| ≤ X := by
    intro k l
    have h1 : ((|z k l| : ℤ) : ℝ) ≤ (d0 : ℝ) * shift_le_out := by
      push_cast
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d0)]
      exact mul_le_mul_of_nonneg_left (hb k l) (by positivity)
    have h2 : |z k l| ≤ ⌈(d0 : ℝ) * shift_le_out⌉ := by
      have := h1.trans (Int.le_ceil ((d0 : ℝ) * shift_le_out))
      exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  have x_le_shift : (X : ℝ) ≤ 2 * d0 * shift_le_out := by
    have h1 : ((X : ℤ) : ℝ) = max ((⌈(d0 : ℝ) * shift_le_out⌉ : ℤ) : ℝ) 1 := by
      rw [h_ratio_quantity_eq]; push_cast; rfl
    rw [h1]
    have h2 := Int.ceil_lt_add_one ((d0 : ℝ) * shift_le_out)
    have h3 : (1 : ℝ) ≤ d0 * shift_le_out := by nlinarith
    apply max_le <;> nlinarith
  have alg_hom_result : Matrix.mulVec (compatible_homomorphism_data.map (Int.cast : ℤ → ℂ)) E = (d0 : ℂ) • fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (fun q : ℚ => (q : ℂ)) (hz k l)
    push_cast at this
    simp only [compatible_homomorphism_data, Matrix.of_apply]
    rw [← this]
    ring
  have h := norm_bound_integer_matrix_mulVec compatible_homomorphism_data differentiability_of_matrix_determinant X hX1 hX E
  rw [alg_hom_result, norm_smul, Complex.norm_natCast] at h
  refine h.trans ?_
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := by exact_mod_cast (zero_le_one.trans hX1)
  have hp : (X : ℝ) ^ ℓ ≤ (2 * d0 * shift_le_out) ^ ℓ := pow_le_pow_left₀ h_log_height_nonneg_3 x_le_shift ℓ
  have hn := norm_nonneg (fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l)
  have : (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) ≤ ℓ * ℓ.factorial * (2 * d0 * shift_le_out) ^ ℓ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) * ((d0 : ℝ) * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖)
      = ((ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by ring
    _ ≤ ℓ * ℓ.factorial * (2 * d0 * shift_le_out) ^ ℓ * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
        gcongr

theorem rational_span_column_subset_bound : ideal_geometry_conjectures.GL.rational_span_statement := by
  intro n ℓ T hT ε d0 moller_character_formula hint C hC
  classical
  choose vector_x hzf using hint
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ I : Finset (Fin n), LinearIndepOn ℚ (ε m) (I : Set (Fin n)) ∧
      ∀ i, ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) :=
    Eventually.of_forall fun m => linear_indep_on_extraction (ε m)
  obtain ⟨I, hI⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp homogeneous_form_eval_diophantine_approximation_main_2
  let full_sum_bounds_and_degree_inequality : Fin I.card → Fin n := fun k => (I.equivFin.symm k : Fin n)
  have hrange : Set.range full_sum_bounds_and_degree_inequality = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (I.equivFin.symm k).2
    · intro hx
      exact ⟨I.equivFin ⟨x, hx⟩, by simp [full_sum_bounds_and_degree_inequality]⟩
  have hli : ∀ m, LinearIndepOn ℚ (ε m) (I : Set (Fin n)) →
      LinearIndependent ℚ (fun k => ε m (full_sum_bounds_and_degree_inequality k)) := by
    intro m h
    exact h.linearIndependent.comp (fun k => I.equivFin.symm k) I.equivFin.symm.injective
  have h_deformation : ∀ m, Submodule.span ℚ (ε m '' (I : Set (Fin n))) =
      Submodule.span ℚ (Set.range fun k => ε m (full_sum_bounds_and_degree_inequality k)) := by
    intro m
    rw [← hrange, ← Set.range_comp]
    rfl
  have hρ : ∀ m i, ∃ c : Fin I.card → ℚ,
      ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) → ε m i = ∑ k, c k • ε m (full_sum_bounds_and_degree_inequality k) := by
    intro m i
    by_cases h : ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n)))
    · rw [h_deformation, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  refine ⟨I.card, full_sum_bounds_and_degree_inequality, ρ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hI.exists
    have := (hli m hm.1).fintype_card_le_finrank
    simpa using this
  · filter_upwards [hI] with m hm i
    exact hρ m i (hm.2 i)
  · intro hℓ
    subst hℓ
    set Q : ℝ := I.card * I.card.factorial * (2 * d0 * max C 1) ^ I.card * d0 with hQ
    refine ⟨((I.card + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hI, hC, hT.1.eventually_ge_atTop Q] with m hm index_membership_2 a_mem_q E
    have analytic_approx_3 : 1 ≤ T m := hT.2 m
    have h_l1_norm_height : 1 ≤ max C 1 * T m := by
      have := le_max_right C 1
      nlinarith
    have hb : ∀ k l, |((Matrix.of (fun k l => ε m (full_sum_bounds_and_degree_inequality k) l) k l : ℚ) : ℝ)| ≤ max C 1 * T m := by
      intro k l
      simp only [Matrix.of_apply]
      refine (index_membership_2 (full_sum_bounds_and_degree_inequality k) l).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
    have hz : ∀ k l, (d0 : ℚ) * Matrix.of (fun k l => ε m (full_sum_bounds_and_degree_inequality k) l) k l = vector_x m (full_sum_bounds_and_degree_inequality k) l := by
      intro k l
      simp only [Matrix.of_apply]
      exact hzf m (full_sum_bounds_and_degree_inequality k) l
    have h := norm_bound_rational_matrix_mulVec I.card d0 moller_character_formula (Matrix.of fun k l => ε m (full_sum_bounds_and_degree_inequality k) l) (hli m hm.1)
      (fun k l => vector_x m (full_sum_bounds_and_degree_inequality k) l) hz (max C 1 * T m) h_l1_norm_height hb E
    simp only [Matrix.of_apply] at h
    refine h.trans ?_
    have hn := norm_nonneg (fun k => ∑ l, ((ε m (full_sum_bounds_and_degree_inequality k) l : ℚ) : ℂ) * E l)
    rw [Real.rpow_natCast]
    have e1 : (I.card : ℝ) * I.card.factorial * (2 * d0 * (max C 1 * T m)) ^ I.card * d0 =
        Q * T m ^ I.card := by
      rw [hQ, mul_pow]
      ring
    rw [e1]
    have : Q * T m ^ I.card ≤ T m ^ (I.card + 1) := by
      rw [pow_succ]
      have : 0 ≤ T m ^ I.card := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn


theorem norm_bound_same_floor_cells {w_of_EE_identity w_of_WEx_identity c : ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ⌊(w_of_EE_identity - c).re / s⌋ = ⌊(w_of_WEx_identity - c).re / s⌋) (h2 : ⌊(w_of_EE_identity - c).im / s⌋ = ⌊(w_of_WEx_identity - c).im / s⌋) :
    ‖w_of_EE_identity - w_of_WEx_identity‖ ≤ 2 * s := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at a1 a2
  have e1 : (w_of_EE_identity - c).re - (w_of_WEx_identity - c).re = (w_of_EE_identity - w_of_WEx_identity).re := by simp
  have e2 : (w_of_EE_identity - c).im - (w_of_WEx_identity - c).im = (w_of_EE_identity - w_of_WEx_identity).im := by simp
  rw [e1] at a1
  rw [e2] at a2
  calc ‖w_of_EE_identity - w_of_WEx_identity‖ ≤ |(w_of_EE_identity - w_of_WEx_identity).re| + |(w_of_EE_identity - w_of_WEx_identity).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

theorem floor_bounded_by_ceil {y R : ℝ} (h : |y| ≤ R) :
    ⌊y⌋ ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := abs_le.mp h
  have f1 := Int.sub_one_lt_floor y
  have f2 := Int.floor_le y
  have c1 := Int.le_ceil R
  constructor
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith

theorem piFinset_card_formula_rational_matrix_norm_bounds (k : ℕ) (M : ℤ) (hM : 0 ≤ M) :
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card : ℕ) : ℝ) =
      ((2 * (M : ℝ) + 1) ^ 2) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product]
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    have h' : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - -M : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  push_cast
  rw [h2]
  ring

theorem concentration_refined_cover_point : ideal_geometry_conjectures.GL.concentration_statement := by
  intro h_intro_105 hpc α T hT S k φ hφ hS
  classical
  obtain ⟨η, hη, h_eta_8⟩ := hS
  have from_membership : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η' : ℝ := η / (16 * ((k : ℝ) + 1)) with h_eta_def
  have eta_bound : 0 < η' := by positivity
  have h_lift_solution : η / 2 = η' * ((8 * (k + 1) : ℕ) : ℝ) := by
    rw [h_eta_def]
    push_cast
    field_simp
    ring
  have analytic_approx_3 : ∀ m, 1 ≤ T m := hT.2
  have valuation_subring_integral : ∀ m, 0 ≤ T m := fun m => zero_le_one.trans (analytic_approx_3 m)
  have hu1 : ∀ m, 1 ≤ T m ^ η' := fun m => Real.one_le_rpow (analytic_approx_3 m) eta_bound.le
  have house_pow_le_pow_house : ∀ m (j : ℕ), T m ^ (η' * (j : ℝ)) = (T m ^ η') ^ j := fun m j => by
    rw [Real.rpow_mul (valuation_subring_integral m), Real.rpow_natCast]
  choose C hC using fun i => hφ i η' eta_bound
  set Cb : ℝ := 1 + ∑ i, |C i| with range_bdd_above
  have h_one_le_cb : 1 ≤ Cb := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i))
    linarith
  have h_coeff_bound_12 : ∀ i, C i ≤ Cb := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    linarith
  let commute_D_recovered_from_ev : Fin k → ℕ → ℂ := fun i m =>
    if h : ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C i * T m ^ η' then h.choose else 0
  have commute_bound : ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ i, ∀ x ∈ S m, ‖φ i m x - commute_D_recovered_from_ev i m‖ ≤ Cb * T m ^ η' := by
    filter_upwards [Filter.eventually_all.mpr hC] with m hm i x hx
    have h := hm i
    simp only [commute_D_recovered_from_ev, dif_pos h]
    exact (h.choose_spec x hx).trans
      (mul_le_mul_of_nonneg_right (h_coeff_bound_12 i) (Real.rpow_nonneg (valuation_subring_integral m) _))
  let s : ℕ → ℝ := fun m => (T m ^ η')⁻¹ / 2
  have hs : ∀ m, 0 < s m := fun m => by
    have := hu1 m
    have : 0 < T m ^ η' := by linarith
    simp only [s]
    positivity
  let algebraic_structure_data_centralizer_adjoin_approximation : ℕ → ℤ := fun m => ⌈Cb * T m ^ η' / s m⌉ + 1
  let cell : ℕ → α → Fin k → ℤ × ℤ := fun m x i =>
    (⌊(φ i m x - commute_D_recovered_from_ev i m).re / s m⌋, ⌊(φ i m x - commute_D_recovered_from_ev i m).im / s m⌋)
  let box : ℕ → Finset (Fin k → ℤ × ℤ) := fun m =>
    Fintype.piFinset fun _ => Finset.Icc (-algebraic_structure_data_centralizer_adjoin_approximation m) (algebraic_structure_data_centralizer_adjoin_approximation m) ×ˢ Finset.Icc (-algebraic_structure_data_centralizer_adjoin_approximation m) (algebraic_structure_data_centralizer_adjoin_approximation m)
  let block_to_move_alt : ℕ → Finset (Finset α) := fun m =>
    (box m).image fun v => (S m).filter fun x => cell m x = v
  have hK : ∀ᶠ m in good_element_structure_graded_factorization_step, ((4 * Cb + 5) ^ 2) ^ k ≤ T m ^ η' :=
    ((tendsto_rpow_atTop eta_bound).comp hT.1).eventually_ge_atTop _
  have hcov : ∀ᶠ m in good_element_structure_graded_factorization_step, ((block_to_move_alt m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ block_to_move_alt m, x ∈ B := by
    filter_upwards [commute_bound, hK] with m hm term_zufvih
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ((block_to_move_alt m).card : ℝ) ≤ ((box m).card : ℝ) := by exact_mod_cast Finset.card_image_le
      have r_nonneg : 0 ≤ Cb * T m ^ η' / s m := by
        have := hu1 m
        have := hs m
        positivity
      have omega1_relation : 0 ≤ algebraic_structure_data_centralizer_adjoin_approximation m := by
        have := Int.ceil_nonneg r_nonneg
        simp only [algebraic_structure_data_centralizer_adjoin_approximation]
        omega
      have h2 : ((box m).card : ℝ) = ((2 * (algebraic_structure_data_centralizer_adjoin_approximation m : ℝ) + 1) ^ 2) ^ k := piFinset_card_formula_rational_matrix_norm_bounds k (algebraic_structure_data_centralizer_adjoin_approximation m) omega1_relation
      have hu := hu1 m
      have hR : Cb * T m ^ η' / s m = 2 * Cb * (T m ^ η') ^ 2 :=   by
        simp only [s]
        have : T m ^ η' ≠ 0 := by positivity
        field_simp
      have hM : 2 * (algebraic_structure_data_centralizer_adjoin_approximation m : ℝ) + 1 ≤ (4 * Cb + 5) * (T m ^ η') ^ 2 := by
        have hc := Int.ceil_lt_add_one (Cb * T m ^ η' / s m)
        have hu2 : 1 ≤ (T m ^ η') ^ 2 := one_le_pow₀ hu
        simp only [algebraic_structure_data_centralizer_adjoin_approximation]
        push_cast
        rw [hR] at hc ⊢
        nlinarith
      have hMp : 0 ≤ 2 * (algebraic_structure_data_centralizer_adjoin_approximation m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ algebraic_structure_data_centralizer_adjoin_approximation m := by exact_mod_cast omega1_relation
        linarith
      have h3 : ((2 * (algebraic_structure_data_centralizer_adjoin_approximation m : ℝ) + 1) ^ 2) ^ k ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
        gcongr
      rw [h_lift_solution, house_pow_le_pow_house]
      calc ((block_to_move_alt m).card : ℝ) ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
            rw [← h2] at h3
            exact h1.trans h3
        _ = ((4 * Cb + 5) ^ 2) ^ k * (T m ^ η') ^ (4 * k) := by
            rw [show ((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2 = (4 *    Cb + 5) ^ 2 * (T m ^ η') ^ 4 by ring,
              mul_pow, ← pow_mul, ← pow_mul (T m ^ η') 4 k]
        _ ≤ T m ^ η' * (T m ^ η') ^ (4 * k) := by
            gcongr
        _ = (T m ^ η') ^ (4 * k + 1) := by ring
        _ ≤ (T m ^ η') ^ (8 * (k + 1)) := pow_le_pow_right₀ hu     (by omega)
    · refine ⟨(S m).filter fun y => cell m y = cell m x,
        Finset.mem_image.mpr ⟨cell m x, ?_, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_product]
      have hb := hm i x hx
      have hasFDeriv_re_of_hasDerivAt : |(φ i m x - commute_D_recovered_from_ev i m).re / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (hs m).le
      have hasFDeriv_im_of_hasDerivAt : |(φ i m x - commute_D_recovered_from_ev i m).im / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (hs m).le
      exact ⟨floor_bounded_by_ceil hasFDeriv_re_of_hasDerivAt, floor_bounded_by_ceil hasFDeriv_im_of_hasDerivAt⟩
  obtain ⟨S', hsub, h_det_norm_lower_bound, hB⟩ := hpc α T hT.1 S η hη h_eta_8 block_to_move_alt hcov
  have kernel_nonzero : Nonempty α := by
    obtain ⟨m, hm⟩ := h_eta_8.exists
    have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [analytic_approx_3 m]) η
    have hc : 0 < (S m).card := by exact_mod_cast this.trans_le hm
    obtain ⟨x, _⟩ := Finset.card_pos.mp hc
    exact ⟨x⟩
  let x0 : ℕ → α := fun m => if h : (S' m).Nonempty then h.choose else Classical.arbitrary α
  have hx0 : ∀ᶠ m in good_element_structure_graded_factorization_step, x0 m ∈ S' m := by
    obtain ⟨choose_property_2, _, hS'⟩ := h_det_norm_lower_bound
    filter_upwards [hS'] with m hm
    have : 0 < T m ^ choose_property_2 := Real.rpow_pos_of_pos (by linarith [analytic_approx_3 m]) choose_property_2
    have hc : 0 < (S' m).card := by exact_mod_cast this.trans_le hm
    have hn := Finset.card_pos.mp hc
    simp only [x0, dif_pos hn]
    exact hn.choose_spec
  refine ⟨S', x0, η', hsub, h_det_norm_lower_bound, eta_bound, hx0, fun i => ?_⟩
  filter_upwards [hB, hx0] with m b_le_approximation h_mem_filter_3 x hx
  obtain ⟨B, h_exists_5, bound_witness_2⟩ := b_le_approximation
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h_exists_5
  have c1 := (Finset.mem_filter.mp (bound_witness_2 hx)).2
  have c2 := (Finset.mem_filter.mp (bound_witness_2 h_mem_filter_3)).2
  have hc : cell m x i = cell m (x0 m) i := by rw [c1, c2]
  simp only [cell, Prod.mk.injEq] at hc
  have := norm_bound_same_floor_cells (hs m) hc.1 hc.2
  calc ‖φ i m x - φ i m (x0 m)‖ ≤ 2 * s m := this
    _ = T m ^ (-η') := by
        simp only [s]
        rw [Real.rpow_neg (valuation_subring_integral m)]
        ring

end

end ideal_geometry_conjectures.GL.rational_matrix_norm_bounds
