module
public import Proofs.patched_minor_determinant
public import Proofs.fractional_ideal_division

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction

open MvPolynomial descent_data_frobenius_lifting Matrix bounded_height_framework.graded_localization_algebra valuation_ring_division_transfer

def coord_change_of_basis {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
    {k : Type} [Field k] {ρ : F.extension_data_valuation_ring_integral_closure k} {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    (P : patched_algebra_data ρ h T) (b : Fin g) (c : F.base_type) : normalized_weyl_element (adjoin_inverse_eval K h) F.coord :=
  letI := P.algebra
  P.polynomial_dual_number_geometry.derivation_family b (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c) *
    ((ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ : (normalized_weyl_element (adjoin_inverse_eval K h) F.coord)ˣ)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}

private theorem det_update_row_expand {L : Type} [CommRing L] (M : Matrix (Fin g) (Fin g) L) (a : Fin g)
    (x : Fin g → L) : (M.updateRow a x).det = ∑ j, x j * (M.updateRow a (Pi.single j 1)).det := by
  rw [det_eq_sum_mul_adjugate_row _ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, updateRow_idem, updateRow_self]

private theorem pi_component_is_unit {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : framed_variety_data F B)
    (a : Fin g) : IsUnit (π.action_2 a) := by
  unfold framed_variety_data.action_2 first_entry_indicator
  split_ifs
  exacts [isUnit_one, π.h_minor_is_unit]

def patch_matrix {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : framed_variety_data F B) :
    Matrix (Fin g) (Fin g) K :=
  fun a j => π.graded_localization.coefficient_def π.base a j / algebraMap B K (π.action_2 a)

private theorem patch_matrix_expansion {B E : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : framed_variety_data F B) (ι : E → F.base_type_2) (e : E) (a : Fin g) :
    algebraMap B K (patched_minor_value π ι e a) = ∑ j, patch_matrix π a j * F.grading_map (ι e) j := by
  obtain ⟨u, hu⟩ := pi_component_is_unit π a
  have hw : algebraMap B K (Ring.inverse (π.action_2 a)) = (algebraMap B K (π.action_2 a))⁻¹ := by
    rw [← hu, Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : algebraMap R K (F.minor (Function.update π.base a (ι e))) = π.graded_localization.volume *
      ((Matrix.of fun i j => F.grading_map (π.base i) j).updateRow a (F.grading_map (ι e))).det := by
    rw [IsScalarTower.algebraMap_apply R B K, ← π.as_determinant, π.graded_localization.minor_determinant_eq, π.field_eq]
    congr 2
    ext i j
    by_cases hi : i = a
    · subst hi
      simp
    · simp [hi]
  rw [patched_minor_value, map_mul, hw, ← IsScalarTower.algebraMap_apply, hm, det_update_row_expand,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [patch_matrix, structure_data_graded_localization_algebra.coefficient_def, π.field_eq]
  ring

private theorem sum_derivations_eval {B S ι : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : Finset ι) (f : ι → Derivation B S S) (z : S) : (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem patch_matrix_deriv_coord {k : Type} [Field k] {ρ : F.extension_data_valuation_ring_integral_closure k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : patched_algebra_data ρ h T) (a : Fin g) (z : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) :
    (letI := P.algebra; (P.polynomial_dual_number_geometry.derivation_family a z : K)) = ∑ j, patch_matrix P.patch a j * F.deriv j z := by
  letI := P.algebra
  have h1 := P.standard.2.2.2.2.2.2 a z
  have hw : algebraMap (adjoin_inverse_eval K h) K (P.patch.action_2 a) ≠ 0 := ((pi_component_is_unit P.patch a).map _).ne_zero
  simp only [structure_data_graded_localization_algebra.field, sum_derivations_eval, Derivation.smul_apply,
    P.patch.deriv_eq, smul_eq_mul] at h1
  simp only [patch_matrix, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hw, mul_comm, h1]

private theorem derivation_preserves_adjoin_singleton {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation ℤ S S) (s : Set S) (hb : ∀ b, D (algebraMap B S b) ∈ Algebra.adjoin B s)
    (hs : ∀ x ∈ s, D x ∈ Algebra.adjoin B s) : ∀ z ∈ Algebra.adjoin B s, D z ∈ Algebra.adjoin B s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap b => exact hb b
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def derivation_restrict_patch_matrix_derivations {B : Type} [CommRing B] [Algebra B K] (A : Subalgebra B K)
    (D : Derivation ℤ K K) (hA : ∀ z ∈ A, D z ∈ A) : Derivation ℤ A A where
  toFun z := ⟨D (z : K), hA _ z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

private theorem matrix_conjugation_identity_patch_matrix_derivations {L : Type} [Field L] (A M N v : Matrix (Fin g) (Fin g) L)
    (hN : N = M * Aᵀ) (det_bound_divisibility : IsUnit N.det) : Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = v := by
  have h1 : Aᵀ * (N⁻¹ * M) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, ← hN, nonsing_inv_mul _ det_bound_divisibility]
  calc Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = (Aᵀ * (N⁻¹ * M)) * v * (Aᵀ * (N⁻¹ * M))ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = v := by rw [h1]; simp

private theorem matrix_vec_dot_product_identity {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

private theorem matrix_sum_expansion {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) := by
  have h1 : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, matrix_vec_dot_product_identity]

private theorem derivation_unit_ratio_identity {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (u u' : Sˣ) :
    D u * ↑u⁻¹ - D u' * ↑u'⁻¹ = D (↑u * ↑u'⁻¹) * (↑u' * ↑u⁻¹) := by
  have h1 : D (↑u'⁻¹ : S) = -(↑u'⁻¹ : S) ^ 2 * D u' := by
    have := D.leibniz_of_mul_eq_one (a := (↑u'⁻¹ : S)) (b := ↑u') (by simp)
    simpa [smul_eq_mul] using this
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul]
  have hu : (u : S) * ↑u⁻¹ = 1 := u.mul_inv
  have hu' : (u' : S) * ↑u'⁻¹ = 1 := u'.mul_inv
  linear_combination (D u' * ↑u'⁻¹ * (↑u * ↑u⁻¹) - D u * ↑u⁻¹) * hu' + (D u' * ↑u'⁻¹) * hu

private theorem patch_matrix_deriv_ratio {k : Type} [Field k] {ρ : F.extension_data_valuation_ring_integral_closure k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : patched_algebra_data ρ h T) (b : Fin g) (c : F.base_type) :
    (coord_change_of_basis P b c : K) = ∑ l, patch_matrix P.patch b l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin)) := by
  letI := P.algebra
  show (P.polynomial_dual_number_geometry.derivation_family b (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c) : K) *
    (F.coord F.origin / F.coord c) = _
  rw [patch_matrix_deriv_coord, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show patch_matrix P.patch b l * F.deriv l (F.coord c / F.coord F.origin) * (F.coord F.origin / F.coord c) = _
  rw [div_eq_mul_inv _ (F.coord c / F.coord F.origin), inv_div]
  ring

theorem patch_coefficient_existence_patch_matrix_derivations_2 (h₁ : patched_minor_determinant_identity) (h₂ : derivation_part_identity) : patch_coefficient_existence_patch_matrix_derivations_3 := by
  intro R K E Θ _ _ _ _ g F ι Λ k _ ρ h T _ _ _ _ P hg hh ⟨o, ho⟩ h_final_bound_4
  letI := P.algebra
  refine ⟨{ η := patched_minor_value P.patch ι, det_eq := ?_, ℓ := coord_change_of_basis P, sub_mem := ?_, frame_derivation_id := ?_ }, rfl⟩
  · intro I
    rw [h_final_bound_4.2.1 I]
    exact h₁ R K g F (adjoin_inverse_eval K h) P.patch hg (ι ∘ I)
  · intro b c c'
    have hlc := P.standard.2.2.1
    have key := derivation_unit_ratio_identity (P.polynomial_dual_number_geometry.derivation_family b) (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)
      (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c')
    change P.polynomial_dual_number_geometry.red (coord_change_of_basis P b c) - P.polynomial_dual_number_geometry.red (coord_change_of_basis P b c') ∈ P.polynomial_dual_number_geometry.overlap c c'
    rw [← map_sub, show coord_change_of_basis P b c - coord_change_of_basis P b c' = _ from key, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hx : ((ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) *
          ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c')⁻¹) ∈ P.polynomial_dual_number_geometry.jacobian_alg_hom c' := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c, by simp⟩
      convert P.polynomial_dual_number_geometry.teich_overlap c c' (P.polynomial_dual_number_geometry.field_preserves_product b c' _ (P.polynomial_dual_number_geometry.red_in_teichmuller_prod c' _ hx)) using 1
      exact (P.polynomial_dual_number_geometry.field_red_commutes b _).symm
    · have hy : ((ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c' : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) *
          ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹) ∈ P.polynomial_dual_number_geometry.jacobian_alg_hom c := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c', by simp⟩
      exact P.polynomial_dual_number_geometry.teichmuller_overlap c c' (P.polynomial_dual_number_geometry.red_in_teichmuller_prod c _ hy)
  · intro f i
    obtain ⟨v, d, hd₁, hd₂, hd₃, degree_factorization, h_last_cond_2⟩ := h_final_bound_4.2.2 f i
    have hle : adjoin_inverse_eval K (F.den o) ≤ adjoin_inverse_eval K h := (away_localization_property_holds R K F.injective h hh).2 _ ho
    have det_ratio_eq : algebraMap R K (F.jacobian f) ≠ 0 := fun e =>
      ρ.jacobian_nonzero f (by rw [F.injective (e.trans (map_zero _).symm), map_zero])
    have hbase : ∀ c (b : adjoin_inverse_eval K h), d c (algebraMap (adjoin_inverse_eval K h) K b) =
        algebraMap (adjoin_inverse_eval K h) K ((P.patch.comm_ring_polynomial_derivative_structure f).part i b) :=
      fun c => h₂ R K g F (adjoin_inverse_eval K h) P.patch f i (d c) det_ratio_eq (hd₁ c)
    have hsub : ∀ c, ∀ w ∈ adjoin_subalgebra (adjoin_inverse_eval K (F.den o)) F.coord c, w ∈ adjoin_subalgebra (adjoin_inverse_eval K h) F.coord c := by
      intro c w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a', rfl⟩ := hx
        exact ratio_in_valuation_ring_graded_localization_algebra F.coord a' c
      | algebraMap b => exact Subalgebra.algebraMap_mem (adjoin_subalgebra (adjoin_inverse_eval K h) F.coord c) (⟨b, hle b.2⟩ : adjoin_inverse_eval K h)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have eventually_near_zero : ∀ c a, d c (F.coord a / F.coord c) ∈ adjoin_subalgebra (adjoin_inverse_eval K h) F.coord c :=
      fun c a => hsub c _ (hd₂ o c a)
    have h_g_d_c : ∀ c, ∀ z ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord, d c z ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord := by
      intro c
      refine derivation_preserves_adjoin_singleton (B := adjoin_inverse_eval K h) (d c) _ (fun b => ?_) ?_
      · rw [hbase]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have e : F.coord a / F.coord b = F.coord a / F.coord c * (F.coord b / F.coord c)⁻¹ := by
          rw [inv_div, div_mul_div_cancel₀ (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system c)]
        have hT : ∀ x y, F.coord x / F.coord y ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord := ratio_in_subalgebra _ _
        have hD : ∀ x, d c (F.coord x / F.coord c) ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord :=
          fun x => localized_subalgebra_le_ratio _ _ c (eventually_near_zero c x)
        have hI : (F.coord b / F.coord c)⁻¹ ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord := by
          rw [inv_div]
          exact hT c b
        show d c (F.coord a / F.coord b) ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord
        rw [e, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem (hT a c) (mul_mem (neg_mem (pow_mem hI 2)) (hD b))) (mul_mem hI (hD a))
    have hcoe : ∀ a c, (((ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a *
        (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ : (normalized_weyl_element (adjoin_inverse_eval K h) F.coord)ˣ) :
          normalized_weyl_element (adjoin_inverse_eval K h) F.coord) : K) = F.coord a / F.coord c := fun a c => by
      show F.coord a / F.coord F.origin * (F.coord F.origin / F.coord c) = _
      exact div_mul_div_cancel₀ (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system _)
    have h_ratio_in_oval : ∀ c, ∀ x ∈ adjoin_subalgebra (adjoin_inverse_eval K h) F.coord c, ∃ w ∈ ratio_subalgebra_descent_data_frobenius_lifting (adjoin_inverse_eval K h)
        (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin) c, (w : K) = x := by
      intro c x hx
      have is_unit_preserved_under_ring_map : adjoin_subalgebra (adjoin_inverse_eval K h) F.coord c ≤ (ratio_subalgebra_descent_data_frobenius_lifting (adjoin_inverse_eval K h)
          (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin) c).map (normalized_weyl_element (adjoin_inverse_eval K h) F.coord).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩, hcoe a c⟩
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.1 (is_unit_preserved_under_ring_map hx)
      exact ⟨w, hw, rfl⟩
    let d' : F.base_type → Derivation ℤ (normalized_weyl_element (adjoin_inverse_eval K h) F.coord) (normalized_weyl_element (adjoin_inverse_eval K h) F.coord) :=
      fun c => derivation_restrict_patch_matrix_derivations (normalized_weyl_element (adjoin_inverse_eval K h) F.coord) (d c) (h_g_d_c c)
    let graded_module_and_diophantine_approximation : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => F.grading_map (P.patch.base i) j
    let dyadic_lattice_vanishing : Matrix (Fin g) (Fin g) (adjoin_inverse_eval K h) :=
      Matrix.of fun i a => patched_minor_value P.patch id (P.patch.base i) a
    have eval_det_eq_matrix_det : IsUnit dyadic_lattice_vanishing.det := by
      rw [h₁ R K g F (adjoin_inverse_eval K h) P.patch hg P.patch.base, ← P.patch.as_determinant]
      exact P.patch.h_minor_is_unit
    have noetherian_factorization : dyadic_lattice_vanishing.map (algebraMap (adjoin_inverse_eval K h) K) = graded_module_and_diophantine_approximation * (patch_matrix P.patch)ᵀ := by
      ext i a
      simp only [Matrix.map_apply, Matrix.of_apply, dyadic_lattice_vanishing, graded_module_and_diophantine_approximation, Matrix.mul_apply, transpose_apply]
      rw [patch_matrix_expansion]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : (dyadic_lattice_vanishing⁻¹).map (algebraMap (adjoin_inverse_eval K h) K) = (dyadic_lattice_vanishing.map (algebraMap (adjoin_inverse_eval K h) K))⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, mul_nonsing_inv _ eval_det_eq_matrix_det, Matrix.map_one _ (map_zero _) (map_one _)]
    let box_bound_no_Q : Matrix (Fin g) (Fin g) (adjoin_inverse_eval K h) := fun i i' =>
      ⟨F.grading_map (P.patch.base i) ⬝ᵥ v *ᵥ F.grading_map (P.patch.base i'), hle (degree_factorization o _ _)⟩
    have hX : box_bound_no_Q.map (algebraMap (adjoin_inverse_eval K h) K) = graded_module_and_diophantine_approximation * v * graded_module_and_diophantine_approximationᵀ := by
      ext i i'
      show F.grading_map (P.patch.base i) ⬝ᵥ v *ᵥ F.grading_map (P.patch.base i') = _
      simp only [graded_module_and_diophantine_approximation, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let v' : Matrix (Fin g) (Fin g) (adjoin_inverse_eval K h) := dyadic_lattice_vanishing⁻¹ * box_bound_no_Q * (dyadic_lattice_vanishing⁻¹)ᵀ
    have hv' : (patch_matrix P.patch)ᵀ * v'.map (algebraMap (adjoin_inverse_eval K h) K) * patch_matrix P.patch = v := by
      have det_ne_zero_3 : IsUnit (dyadic_lattice_vanishing.map (algebraMap (adjoin_inverse_eval K h) K)).det := by
        have := eval_det_eq_matrix_det.map (algebraMap (adjoin_inverse_eval K h) K)
        rw [RingHom.map_det] at this
        exact this
      rw [show v'.map (algebraMap (adjoin_inverse_eval K h) K) = (dyadic_lattice_vanishing.map (algebraMap (adjoin_inverse_eval K h) K))⁻¹ *
          (graded_module_and_diophantine_approximation * v * graded_module_and_diophantine_approximationᵀ) * ((dyadic_lattice_vanishing.map (algebraMap (adjoin_inverse_eval K h) K))⁻¹)ᵀ by
        simp only [v', Matrix.map_mul, transpose_map, hinv, hX]]
      rw [noetherian_factorization] at det_ne_zero_3 ⊢
      exact matrix_conjugation_identity_patch_matrix_derivations _ graded_module_and_diophantine_approximation _ v rfl det_ne_zero_3
    have hℓ := patch_matrix_deriv_ratio P
    refine ⟨v', d', fun c b => Subtype.ext (hbase c b), fun c z hz => ?_, fun c z => ?_, fun a e e' => ?_⟩
    · change z ∈ P.polynomial_dual_number_geometry.jacobian_alg_hom c at hz
      change d' c z ∈ P.polynomial_dual_number_geometry.jacobian_alg_hom c
      rw [P.standard.2.2.1] at hz ⊢
      refine derivation_preserves_adjoin_singleton (d' c) _ (fun b => ?_) ?_ z hz
      · rw [show d' c (algebraMap _ _ b) = algebraMap _ _ ((P.patch.comm_ring_polynomial_derivative_structure f).part i b) from
          Subtype.ext (hbase c b)]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw, hwz⟩ := h_ratio_in_oval c _ (eventually_near_zero c a)
        have diagonal_neg_x : d' c ((ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a *
            (ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ : (normalized_weyl_element (adjoin_inverse_eval K h) F.coord)ˣ) :
              normalized_weyl_element (adjoin_inverse_eval K h) F.coord) = w := by
          refine Subtype.ext ?_
          show d c _ = _
          rw [hwz]
          exact congrArg (d c) (hcoe a c)
        rw [diagonal_neg_x]
        exact hw
    · apply Subtype.ext
      have polarization_origin_eq : P.polynomial_dual_number_geometry.origin = F.origin := P.standard.2.2.2.2.2.1
      show d c (z : K) = ((d' P.polynomial_dual_number_geometry.origin z - ∑ a, ∑ b,
        v' a b • (coord_change_of_basis P b c * P.polynomial_dual_number_geometry.derivation_family a z) : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) : K)
      rw [polarization_origin_eq, hd₃ c z]
      push_cast
      congr 1
      rw [← hv', ← matrix_sum_expansion]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show _ = algebraMap (adjoin_inverse_eval K h) K (v' a b) * ((coord_change_of_basis P b c : K) * (P.polynomial_dual_number_geometry.derivation_family a z : K))
      rw [hℓ b c, patch_matrix_deriv_coord]
      rfl
    · have hη : ∀ e, (algebraMap (adjoin_inverse_eval K h) K) ∘ patched_minor_value P.patch ι e =
          patch_matrix P.patch *ᵥ F.grading_map (ι e) :=
        fun e => funext fun a => patch_matrix_expansion P.patch ι e a
      have alg_hom_result : ∀ w : Fin g → adjoin_inverse_eval K h, (algebraMap (adjoin_inverse_eval K h) K) ∘ (v' *ᵥ w) =
          v'.map (algebraMap (adjoin_inverse_eval K h) K) *ᵥ ((algebraMap (adjoin_inverse_eval K h) K) ∘ w) :=
        fun w => funext fun a => RingHom.map_mulVec _ _ _ _
      apply P.patch.injective
      show algebraMap (adjoin_inverse_eval K h) K (2 ^ g * algebraMap R (adjoin_inverse_eval K h) (Λ.t a) ^ 2 *
          (patched_minor_value P.patch ι e ⬝ᵥ v' *ᵥ patched_minor_value P.patch ι e')) =
        algebraMap (adjoin_inverse_eval K h) K (∑ c, algebraMap R (adjoin_inverse_eval K h) (Λ.R a e e' c) *
          (P.patch.comm_ring_polynomial_derivative_structure f).part i (algebraMap R (adjoin_inverse_eval K h) (Λ.t c)))
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, RingHom.map_dotProduct, alg_hom_result, hη, hη,
        matrix_vec_dot_product_identity, hv', ← IsScalarTower.algebraMap_apply, h_last_cond_2 a e e', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← hbase F.origin, ← IsScalarTower.algebraMap_apply]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction
