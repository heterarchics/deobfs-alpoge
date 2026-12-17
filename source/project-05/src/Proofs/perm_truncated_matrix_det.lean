module
public import Proofs.primitive_element_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def perm_truncated_matrix (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem submatrix_perm_det_nonzero {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem extend_nonvanishing_det (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (perm_truncated_matrix r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (perm_truncated_matrix r π' k').det ≠ 0 := by
  classical
  obtain ⟨ceil_t_pow, degree_le_x⟩ : ∃ ceil_t_pow : Fin s, ceil_t_pow.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = perm_truncated_matrix r π (k + 1) := ⟨_, rfl⟩
  have omega1_relation : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single ceil_t_pow 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 omega1_relation), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum ceil_t_pow
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) ceil_t_pow = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have h_dim_bound : ceil_t_pow ≠ b := by rintro rfl; omega
        have hMb : M b ceil_t_pow = 0 :=     by
          rw [hM, perm_truncated_matrix, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right h_dim_bound]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have det_bound_divisibility : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      perm_truncated_matrix r (π * swap a ceil_t_pow) k' = (perm_truncated_matrix r π k').submatrix (swap a ceil_t_pow) id := by
    intro k' hk'
    ext b j
    simp only [perm_truncated_matrix, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have quadratic_form_bound_by_rank : (swap a ceil_t_pow b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b ceil_t_pow with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, quadratic_form_bound_by_rank]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ ceil_t_pow := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : perm_truncated_matrix r (π * swap a ceil_t_pow) k = (M.updateRow a x).submatrix (swap a ceil_t_pow) id := by
    ext b j
    simp only [perm_truncated_matrix, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b ceil_t_pow with rfl | h_dim_bound
    · simp [degree_le_x, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => h_dim_bound (Fin.ext (e.trans degree_le_x.symm))
        omega
      simp [hbv, hM, perm_truncated_matrix, Ne.symm h_dim_bound, degree_le_x]
    · have hbv : b.val ≠ k := fun e => h_dim_bound (Fin.ext (e.trans degree_le_x.symm))
      rw [swap_apply_of_ne_of_ne hba h_dim_bound]
      simp only [hba, ite_false, hM, perm_truncated_matrix, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a ceil_t_pow, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact submatrix_perm_det_nonzero _ (by rw [det_bound_divisibility]; exact mul_ne_zero hca omega1_relation)
  · rw [hswap k' hlt]
    exact submatrix_perm_det_nonzero _ (h k' hlt)

theorem full_perm_nonvanishing_det (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (perm_truncated_matrix r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (perm_truncated_matrix r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : perm_truncated_matrix r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [perm_truncated_matrix, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact extend_nonvanishing_det r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {type_e : Type}

def partial_option_map (k : ℕ) (β : Fin s → Option type_e) : Fin s → Option type_e := fun i => if i.val < k then β i else none

def option_support_bound (β : Fin s → Option type_e) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def last_defined_index (hs : 0 < s) (β : Fin s → Option type_e) : Fin s :=
  ⟨option_support_bound β - 1, by
    have : option_support_bound β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem beyond_support_is_none {β : Fin s → Option type_e} {i : Fin s} (h : option_support_bound β ≤ i.val) : β i = none := by
  by_contra kernel_nonzero
  have : i.val + 1 ≤ option_support_bound β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 kernel_nonzero⟩)
  omega

theorem find_first_some_never_none (hs : 0 < s) {β : Fin s → Option type_e} (h : ∃ i, β i ≠ none) :
    β (last_defined_index hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have kernel_nonzero : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero fun i : Fin s => i.val + 1
  have hlj : last_defined_index hs β = j := Fin.ext (by simp [last_defined_index, option_support_bound, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem update_none_truncates_at_first_some (hs : 0 < s) (β : Fin s → Option type_e) (k : ℕ) :
    partial_option_map k (Function.update β (last_defined_index hs β) none) = partial_option_map (min k (last_defined_index hs β).val) β := by
  funext i
  simp only [partial_option_map]
  by_cases hi : i = last_defined_index hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have boolean_component_weight : i.val ≠ (last_defined_index hs β).val := fun e => hi (Fin.ext e)
  have hp : (last_defined_index hs β).val = option_support_bound β - 1 := rfl
  by_cases hlt : i.val < (last_defined_index hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (last_defined_index hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (last_defined_index hs β).val by omega]
  · have hnone : β i = none := beyond_support_is_none (by omega)
    simp [hnone, show ¬ i.val < min k (last_defined_index hs β).val by omega]

theorem truncation_beyond_length_is_identity {k : ℕ} (hk : s ≤ k) (β : Fin s → Option type_e) : partial_option_map k β = β := by
  funext i
  simp [partial_option_map, show i.val < k by have := i.isLt; omega]

variable {K : intermediate_field_algebraic_height_bounds_5 s}

theorem extend_commutes_with_update_none (v : type_e → K) (β : Fin s → Option type_e) (p : Fin s) :
    option_elim_substitution v (Function.update β p none) = Function.update (option_elim_substitution v β) p (variable_in_intermediate_field K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [option_elim_substitution]
  · simp [option_elim_substitution, Function.update_of_ne hi]

theorem det_of_all_none_extension_is_one (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (v : type_e → K) : 𝒟.det (option_elim_substitution v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (option_elim_substitution v (fun _ : Fin s => (none : Option type_e)) a)) = 1 := by
    ext a i
    simp [option_elim_substitution, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold dual_basis_derivations_algebraic_height_bounds_5.det
  rw [h, Matrix.det_one]

theorem congruent_mod_at_least_two {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : has_bounded_ratio_representation X b (variable_in_intermediate_field K i) := by
  have x_le_shift : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((poly_to_integral_closure_map (MvPolynomial.X i) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨poly_to_integral_closure_map (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (poly_to_integral_closure_map (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (x_le_shift r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (x_le_shift r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem derivation_determinant_partial_derivative_relation (hC : laurent_series_derivative) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have height_bound_bilinear : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have h_update_col : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [h_update_col, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, height_bound_bilinear, hsum, smul_eq_mul]
  ring

theorem growth_condition_implies_property_algebraic_height_bounds_5 (G : ℕ → ℕ) (hC : laurent_series_derivative) (hE : implicit_function_height_bound G) : tree_existence_property G := by
  classical
  intro X b s type_e _ _ Θ 𝒟 v hX hs quadratic_form_bound_by_rank hΘ total_coeff_degree boolean_component_weight
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option type_e) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (option_elim_substitution v (partial_option_map k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (option_elim_substitution v (partial_option_map k β)) ≠ 0 := fun β => by simp [hS]
  have bounded_dep_cayley : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : partial_option_map k (fun _ : Fin s => (none : Option type_e)) = fun _ => none := by
      funext i
      simp [partial_option_map]
    rw [h0, det_of_all_none_extension_is_one]
    exact one_ne_zero
  have h_pairwise : ∀ β ∈ S, Function.update β (last_defined_index hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [update_none_truncates_at_first_some]
    exact (hmem β).1 hβ _
  have h_det_ne_zero_3 : ∀ β ∈ S, 𝒟.det (option_elim_substitution v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [truncation_beyond_length_is_identity le_rfl] at h
  let root : S := ⟨fun _ => none, bounded_dep_cayley⟩
  let pos : S → Fin s := fun β => last_defined_index hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (last_defined_index hs β.1) none, h_pairwise β.1 β.2⟩
  have fraction_surj : ∀ (β : S) (o : Option (Fin s)), has_bounded_ratio_representation X b (o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact congruent_mod_at_least_two hX hb1 _
    · show has_bounded_ratio_representation X b (option_elim_substitution v β.1 i)
      unfold option_elim_substitution
      rcases β.1 i with _ | σ
      · exact congruent_mod_at_least_two hX hb1 _
      · exact boolean_component_weight σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, choice_admissibility X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β.1)) P = 0 ∧
      aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [choice_admissibility, mv_polynomial_l1_norm_polynomial_l1_norm_height], fun h => absurd hβ h⟩
    · have bound_monotone_exponent : 𝒟.det (Function.update (option_elim_substitution v β.1) (pos β) (variable_in_intermediate_field _ (pos β))) ≠ 0 := by
        rw [← extend_commutes_with_update_none]
        exact h_det_ne_zero_3 _ (par β).2
      obtain ⟨P, hPs, hP0, h_find_spec, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β.1))
        (pos β) hX quadratic_form_bound_by_rank hΘ total_coeff_degree (fraction_surj β) (h_det_ne_zero_3 _ β.2) bound_monotone_exponent
      exact ⟨P, hPs, fun _ => ⟨hP0, h_find_spec, hPp⟩⟩
  choose P hPs laurent_bound using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨h_det_ne_zero_3 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, h_find_spec, hPp⟩ := laurent_bound β hβ
    have kernel_nonzero : ∃ i, β.1 i ≠ none := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      exact hβ (Subtype.ext (funext cubic_diophantine_bound_for_helper_fn))
    refine ⟨find_first_some_never_none hs kernel_nonzero, rfl, hP0, h_find_spec, hPp, ?_⟩
    have h := derivation_determinant_partial_derivative_relation hC 𝒟.D (option_elim_substitution v β.1) (variable_in_intermediate_field _ (pos β)) (pos β) (P β) hP0
    rw [← extend_commutes_with_update_none] at h
    exact h
  · obtain ⟨π, hπ⟩ := full_perm_nonvanishing_det (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (option_elim_substitution v (partial_option_map k fun a => some (H (π a))) a)) =
        perm_truncated_matrix (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [perm_truncated_matrix, partial_option_map, option_elim_substitution, ha]
      · simp [perm_truncated_matrix, partial_option_map, option_elim_substitution, ha, 𝒟.coord, Pi.single_apply]
    unfold dual_basis_derivations_algebraic_height_bounds_5.det
    rw [hm]
    exact hπ k

theorem matrix_permutation_implies_tree_existence : implies_tree := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => growth_condition_implies_property_algebraic_height_bounds_5 G hC (hG₀ G hG hle)⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
