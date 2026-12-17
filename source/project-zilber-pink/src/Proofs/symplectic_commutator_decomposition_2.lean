import Proofs.scalar_extension_submodule
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_in_symplectic_group (R : Type) [Field R] (γ : multiplicative_submultiplicative g) : coord_is_special R γ ∈ symplecticGroup (Fin g) R := by
  have h := congrArg (fun x : matrix_over g ℤ => x.map (Int.castRingHom R)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, map_J] at h
  exact SymplecticGroup.mem_iff.2 h
theorem norm_inv_eq_inv_norm (R : Type) [Field R] (γ : multiplicative_submultiplicative g) : (coord_is_special R γ)⁻¹ = coord_is_special R γ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← norm_mul_group_action_estimates, mul_inv_cancel, norm_one_group_action_estimates])

theorem commutator_decomposition_hypotheses_hold : commutator_decomposition_hypotheses := by
  intro m1 double_poly_map _ dg g r Γ _ π b c B L A a ha ⟨s₀, t₀, height_zero_one_bound_2, h_height_bound_25⟩ x hx S hS
  classical
  let W := ℚ × ↥(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ) × is_product_function g r ℚ × neighborhood_structure r ℚ
  let Y : W →ₗ[ℚ] matrix_over (g + r) ℚ := tuple_to_linear_map m1 ℚ ∘ₗ LinearMap.id.prodMap ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).subtype.prodMap LinearMap.id)
  have hY : ∀ w : W, Y w = submodule_of_sub w.1 w.2.1.1 w.2.2.1 w.2.2.2 := fun _ => rfl
  obtain ⟨n, ⟨β⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℚ W) := ⟨_, ⟨Module.finBasis ℚ W⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : Γ → matrix_over (g + r) ℚ, ∀ γ, G γ = six_zero_instance (coord_is_special ℚ (π γ)) (b γ) (c γ) := ⟨_, fun _ => rfl⟩
  have hc : ∀ γ (w : W), G γ * Y w * (G γ)⁻¹ - Y w = submodule_of_sub 0 (conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) w.2.1.1 - w.2.1.1)
      (coord_is_special ℚ (π γ) * w.2.2.1 - w.2.2.1 + (w.1 • b γ - conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) w.2.1.1 * b γ))
      (make_tuple (b γ) (coord_is_special ℚ (π γ) * w.2.2.1) - (2 : ℚ)⁻¹ • make_tuple (b γ) (conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) w.2.1.1 * b γ) + (2 * w.1) • c γ) := by
    intro γ w
    obtain ⟨matrix_right_inverse, -, matrix_left_inverse⟩ := (double_poly_map g r).1 ℚ
    have u := SymplecticGroup.symplectic_det ((matrix_right_inverse _).2 ⟨_, matrix_in_symplectic_group ℚ (π γ), b γ, c γ, A.cocycle_property.witt_trunc_lift γ, hG γ⟩).1
    rw [hY, hG, (matrix_left_inverse _ (matrix_in_symplectic_group ℚ (π γ)) (b γ) (c γ)).2.2 _ _ _ _ w.2.1.2, ← hG, Matrix.mul_nonsing_inv_cancel_right _ _ u,
      tuple_sub m1, norm_inv_eq_inv_norm, sub_self]
    congr 1 <;> rw [conjugate_by_gamma_group_action_analytic_solution] <;> abel
  have key : (fun k => submodule_of_sub 0 a x S * Y (β k) - Y (β k) * submodule_of_sub 0 a x S) ∈
      Submodule.span ℚ (Set.range fun γ k => G γ * Y (β k) * (G γ)⁻¹ - Y (β k)) := by
    refine submodule_membership_via_dual _ _ fun φ hφ => ?_
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin n → (ℚ × matrix_over g ℚ × is_product_function g r ℚ × neighborhood_structure r ℚ) →ₗ[ℚ] ℚ,
        ∀ F : Fin n → ℚ × matrix_over g ℚ × is_product_function g r ℚ × neighborhood_structure r ℚ, φ (fun k => tuple_to_linear_map m1 ℚ (F k)) = ∑ k, ψ k (F k) :=
      ⟨fun k => φ ∘ₗ LinearMap.single ℚ (fun _ => matrix_over (g + r) ℚ) k ∘ₗ tuple_to_linear_map m1 ℚ, fun F => by
        rw [← Finset.univ_sum_single (fun k => tuple_to_linear_map m1 ℚ (F k)), map_sum]; rfl⟩
    obtain ⟨combined_map_first_component, combined_map_normalized_theta_component, psi_natAdd_succ_eq, hψ'⟩ : ∃ (combined_map_first_component : Fin n → matrix_over g ℚ →ₗ[ℚ] ℚ) (combined_map_normalized_theta_component : Fin n → is_product_function g r ℚ →ₗ[ℚ] ℚ)
        (psi_natAdd_succ_eq : Fin n → neighborhood_structure r ℚ →ₗ[ℚ] ℚ), ∀ (a' : Fin n → matrix_over g ℚ) (v' : Fin n → is_product_function g r ℚ) (S' : Fin n → neighborhood_structure r ℚ),
        φ (fun k => submodule_of_sub 0 (a' k) (v' k) (S' k)) = ∑ k, (combined_map_first_component k (a' k) + combined_map_normalized_theta_component k (v' k) + psi_natAdd_succ_eq k (S' k)) :=
      ⟨fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _,
        fun k => ψ k ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _, fun a' v' S' =>
        (hψ fun k => (0, a' k, v' k, S' k)).trans (Finset.sum_congr rfl fun k _ => by
          simp only [LinearMap.comp_apply, ← map_add, LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add])⟩
    have normalized_cross_term : ∀ z : matrix_over g ℚ, LT_condition_structure π fun γ => conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) z := fun z =>
      (scalar_matrix_has_entries_in_von_mangoldt_set.mul (constant_matrix_has_entries_in_von_mangoldt_set z)).mul fun i j => ad_mulvec_z_pair (inversion_preserves_space (scalar_matrix_has_entries_in_von_mangoldt_set i j)) fun γ => by simp only [map_inv]
    have hd := dg g r Γ π b c B L A (fun _ => ∑ k, (2 * (β k).1) • psi_natAdd_succ_eq k)
      (fun γ => ∑ k, (-(2 : ℚ)⁻¹) • ((bilinear_form_from_column ℚ).compr₂ (psi_natAdd_succ_eq k)).compl₂
        (mulLeftLinearMap (Fin r) ℚ (conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) (β k).2.1.1)))
      (fun γ => ∑ k, ((β k).1 • combined_map_normalized_theta_component k - combined_map_normalized_theta_component k ∘ₗ mulLeftLinearMap (Fin r) ℚ (conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) (β k).2.1.1) +
        psi_natAdd_succ_eq k ∘ₗ (bilinear_form_from_column ℚ).flip (coord_is_special ℚ (π γ) * (β k).2.2.1)))
      (fun γ => ∑ k, (combined_map_first_component k (conjugate_by_gamma_group_action_analytic_solution ℚ (π γ) (β k).2.1.1 - (β k).2.1.1) + combined_map_normalized_theta_component k (coord_is_special ℚ (π γ) * (β k).2.2.1 - (β k).2.2.1)))
      (fun _ => constant_function_in_von_mangoldt_set _)
      (fun y z => ad_mulvec_z_pair (sum_preserves_S fun k => int_matrix_to_rat_mul_galois_matrix_arithmetic (constant_function_in_von_mangoldt_set (-(2 : ℚ)⁻¹))
        (((normalized_cross_term (β k).2.1.1).mul (constant_matrix_has_entries_in_von_mangoldt_set z)).linear_combination_of_evaluations (psi_natAdd_succ_eq k ∘ₗ bilinear_form_from_column ℚ y))) fun γ => by
          rw [LinearMap.sum_apply, LinearMap.sum_apply]; rfl)
      (fun y => ad_mulvec_z_pair (sum_preserves_S fun k => int_matrix_to_rat_add (closed_under_sub (constant_function_in_von_mangoldt_set ((β k).1 * combined_map_normalized_theta_component k y))
        (((normalized_cross_term (β k).2.1.1).mul (constant_matrix_has_entries_in_von_mangoldt_set y)).linear_combination_of_evaluations (combined_map_normalized_theta_component k)))
        ((scalar_matrix_has_entries_in_von_mangoldt_set.mul (constant_matrix_has_entries_in_von_mangoldt_set (β k).2.2.1)).linear_combination_of_evaluations (psi_natAdd_succ_eq k ∘ₗ bilinear_form_from_column ℚ y))) fun γ => by rw [LinearMap.sum_apply]; rfl)
      (sum_preserves_S fun k => int_matrix_to_rat_add (LT_condition_structure.linear_combination_of_evaluations (fun i j => closed_under_sub (normalized_cross_term (β k).2.1.1 i j) (constant_function_in_von_mangoldt_set _)) (combined_map_first_component k))
        (LT_condition_structure.linear_combination_of_evaluations (fun i j => closed_under_sub ((scalar_matrix_has_entries_in_von_mangoldt_set.mul (constant_matrix_has_entries_in_von_mangoldt_set (β k).2.2.1)) i j) (constant_function_in_von_mangoldt_set _)) (combined_map_normalized_theta_component k)))
      (fun γ => by
        have h1 := hφ _ (Submodule.subset_span ⟨γ, rfl⟩)
        simp only [hc] at h1
        rw [hψ'] at h1
        rw [← h1]
        simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearMap.flip_apply, equals_symmetric_maps_and_von_mangoldt_structure,
          mulLeftLinearMap_apply, smul_eq_mul]
        ring)
    have e1 := (hd 1).1 S hS
    have e2 := ((hd 1).2.1 x hx).2
    have g_inverse_lipschitz : ∑ k, (combined_map_first_component k (a * (β k).2.1.1 - (β k).2.1.1 * a) + combined_map_normalized_theta_component k (a * (β k).2.2.1)) = 0 := by
      have h1 : ∀ v : is_product_function g r ℚ, a * v = ∑ γ ∈ s₀, t₀ γ • (coord_is_special ℚ (π γ) * v - v) := fun v => by
        conv_lhs => rw [height_zero_one_bound_2]
        simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      simp only [h_height_bound_25, h1, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ _ => by rw [← Finset.smul_sum, (hd γ).2.2, smul_zero]
    have eventually_property_c_at_top := fun k => bracket_formula m1 (c := 0) (v := x) (S := S) (c' := (β k).1) (a' := (β k).2.1.1) (v' := (β k).2.2.1)
      (S' := (β k).2.2.2) ha (β k).2.1.2
    simp only [hY, eventually_property_c_at_top]
    rw [hψ', ← add_zero (0 : ℚ), ← add_zero (0 + 0 : ℚ)]
    refine Eq.trans ?_ (congrArg₂ _ (congrArg₂ _ e1 e2) g_inverse_lipschitz)
    simp only [LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, equals_symmetric_maps_and_von_mangoldt_structure, mulLeftLinearMap_apply, smul_eq_mul, map_one, conjugate_by_gamma_group_action_analytic_solution,
      inv_one, norm_one_group_action_estimates, Matrix.one_mul, Matrix.mul_one]
    ring
  obtain ⟨t, ht⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 key
  refine ⟨t.support, t, fun Z ⟨one_point_weighted_sum_probabilistic_independence_bounds, c₀, hc₀⟩ => ?_⟩
  obtain ⟨a', v', S', h1, -, rfl⟩ := ((m1 g r).2.1 ℚ Z (-c₀)).1 ⟨one_point_weighted_sum_probabilistic_independence_bounds, by simpa only [neg_neg] using hc₀⟩
  have hD : (LinearMap.mulLeft ℚ (submodule_of_sub 0 a x S) - LinearMap.mulRight ℚ (submodule_of_sub 0 a x S)) ∘ₗ Y =
      ∑ γ ∈ t.support, t γ • (LinearMap.mulRight ℚ (G γ)⁻¹ ∘ₗ LinearMap.mulLeft ℚ (G γ) - LinearMap.id) ∘ₗ Y :=
    β.ext fun k => by
      have h2 := congrFun ht k
      rw [Finsupp.sum, Finset.sum_apply] at h2
      rw [LinearMap.sum_apply]
      exact h2.symm
  have h3 := LinearMap.congr_fun hD (-c₀, ⟨a', h1⟩, v', S')
  rw [LinearMap.sum_apply] at h3
  simp only [← hG]
  exact h3

open scoped MatrixOrder ComplexOrder in
theorem fixed_point_implication_holds_symmetric_maps_and_von_mangoldt_structure : fixed_point_implication := by
  intro l1 le_H_plus_one_times_pi g r 𝔫 τ N x hn hN
  obtain ⟨hcc, -, hQ, differentiability_of_matrix_determinant, -⟩ := (l1 g).1 τ hn.1
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have ht : ∀ z : matrix_over g ℝ, (real_cast_bound_at_level z)ᴴ = real_cast_bound_at_level zᵀ := fun z => by ext i j; simp [real_cast_bound_at_level]
  have hQ' : real_cast_bound_at_level (neg_j_times_tau τ) = (real_cast_bound_at_level P)ᴴ * real_cast_bound_at_level P := by rw [ht, ← complexify_preserves_matrix_mul, hP]; rfl
  have h_ih_result_6 : ∀ z : is_product_function g r ℂ, (zᴴ * (real_cast_bound_at_level (neg_j_times_tau τ) * z)).trace = 0 → z = 0 := fun z hz => by
    rw [hQ', Matrix.mul_assoc, ← Matrix.mul_assoc zᴴ, ← conjTranspose_mul, trace_conjTranspose_mul_self_eq_zero_iff] at hz
    have h1 : real_cast_bound_at_level (neg_j_times_tau τ)⁻¹ * real_cast_bound_at_level (neg_j_times_tau τ) = 1 := by
      rw [← complexify_preserves_matrix_mul, Matrix.nonsing_inv_mul _ (by rw [differentiability_of_matrix_determinant]; exact isUnit_one)]
      exact Matrix.map_one _ ofReal_zero ofReal_one
    rw [← Matrix.one_mul z, ← h1, hQ', Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]
  have hadj : ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, ∃ a' ∈ theta_series_lie_algebra.cons_bit 𝔫, aᴴ * real_cast_bound_at_level (neg_j_times_tau τ) = real_cast_bound_at_level (neg_j_times_tau τ) * a' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A, hA, rfl⟩ := hz
      refine ⟨_, real_lie_element_mem_complex_span ((le_H_plus_one_times_pi g 𝔫 τ hn).1 _ (cast_mem_extend_scalars_iff (U := 𝔫.toSubmodule) hA)), ?_⟩
      have exists_integer_valued_element_sharing_kernel := eq_neg_of_add_eq_zero_left (antisymmetric_map (Rat.castHom ℝ).toAddMonoidHom (hn.2.1 A hA))
      change (A.map (Rat.cast : ℚ → ℝ))ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * A.map (Rat.cast : ℚ → ℝ)) at exists_integer_valued_element_sharing_kernel
      rw [theta_series_lie_algebra.toC, ← map_rat_cast_idempotent, ht, ← complexify_preserves_matrix_mul, ← complexify_preserves_matrix_mul, neg_j_times_tau, Matrix.mul_neg, ← Matrix.mul_assoc, exists_integer_valued_element_sharing_kernel, Matrix.neg_mul,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc (cast_to_complex τ), Matrix.mul_assoc _ (cast_to_complex τ), ← Matrix.mul_assoc (cast_to_complex τ) (cast_to_complex τ),
        hcc, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', h1, h2⟩ := hy
      obtain ⟨z', h3, h4⟩ := hz
      exact ⟨_, add_mem h1 h3, by rw [conjTranspose_add, Matrix.add_mul, h2, h4, Matrix.mul_add]⟩
    | smul t y _ hy =>
      obtain ⟨y', h1, h2⟩ := hy
      exact ⟨star t • y', Submodule.smul_mem _ _ h1, by rw [conjTranspose_smul, Matrix.smul_mul, h2, Matrix.mul_smul]⟩
  let β : LinearMap.BilinForm ℝ (is_product_function g r ℂ) := LinearMap.mk₂ ℝ (fun u w => (wᴴ * (real_cast_bound_at_level (neg_j_times_tau τ) * u)).trace.re)
    (fun _ _ _ => by simp only [Matrix.mul_add, trace_add, add_re])
    (fun _ _ _ => by simp only [Matrix.mul_smul, trace_smul, smul_re])
    (fun _ _ _ => by simp only [conjTranspose_add, Matrix.add_mul, trace_add, add_re])
    (fun _ _ _ => by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, smul_re])
  have hβ : ∀ u w, β u w = (wᴴ * (real_cast_bound_at_level (neg_j_times_tau τ) * u)).trace.re := fun _ _ => rfl
  have hrefl : β.IsRefl := fun u w h => by
    rw [hβ] at h ⊢
    rw [← h, ← conj_re, ← star_def, ← trace_conjTranspose, hQ']
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h_trace_zero : ∀ y ∈ β.orthogonal (N.restrictScalars ℝ), ∀ z ∈ N, (yᴴ * (real_cast_bound_at_level (neg_j_times_tau τ) * z)).trace = 0 := by
    intro y hy z hz
    have h1 : β z y = 0 := hy z hz
    have h2 : β (I • z) y = 0 := hy _ (N.smul_mem I hz)
    rw [hβ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h2
    exact Complex.ext h1 h2
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := N.restrictScalars ℝ) hrefl).2
    (Submodule.disjoint_def.2 fun z h1 h2 => h_ih_result_6 z (h_trace_zero z h2 z h1))
  obtain ⟨n, hn', y, hy, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  refine ⟨y, by rwa [add_sub_cancel_right], fun a ha => h_ih_result_6 _ ?_⟩
  obtain ⟨a', h1, h2⟩ := hadj a ha
  have h3 : a * y ∈ N := by
    have := N.sub_mem (hN a ha).1 ((hN a ha).2 n hn')
    rwa [Matrix.mul_add, add_sub_cancel_left] at this
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, h2, Matrix.mul_assoc]
  exact h_trace_zero y hy _ ((hN a' h1).2 _ h3)

theorem lie_nilpotent_trace_decomposition (le_H_plus_one_times_pi : gram_matrix_determinant) {𝔫 : Lie g} {τ : triplet_structure g} (hn : matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 τ) :
    (∀ Y ∈ theta_series_lie_algebra.cons_bit 𝔫, (∀ Z ∈ theta_series_lie_algebra.cons_bit 𝔫, (Z * Y).trace = 0) → Y = 0) ∧ ∃ p : matrix_over g ℂ →ₗ[ℂ] matrix_over g ℂ,
      ∀ Y, p Y ∈ theta_series_lie_algebra.cons_bit 𝔫 ∧ ∀ Z ∈ theta_series_lie_algebra.cons_bit 𝔫, (Z * (Y - p Y)).trace = 0 := by
  have h1 : ∀ Y ∈ theta_series_lie_algebra.cons_bit 𝔫, (∀ Z ∈ theta_series_lie_algebra.cons_bit 𝔫, (Z * Y).trace = 0) → Y = 0 := fun Y hY h =>
    (Submodule.mem_bot ℂ).1 (submodule_membership_via_rat_maps ⊥ Y fun l => by
      have h2 := (le_H_plus_one_times_pi g 𝔫 τ hn).2.1 _ (cast_mem_extend_scalars_iff (U := 𝔫.toSubmodule) (map_le_map_mulVecLin hY l)) fun Z one_point_weighted_sum_probabilistic_independence_bounds =>
        span_le_of_cast_in_submodule (U := 𝔫.toSubmodule) (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ
          LinearMap.mulLeft ℝ ((Y.map l).map Rat.cast))) (fun A hA => by
            change ((Y.map l).map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ)).trace = 0
            have h3 : (Y.map l * A).trace = 0 := by
              rw [trace_mul_comm, ← map_l_commutes_with_rat_matrix_mul, ← AddMonoidHom.map_trace l]
              exact (congrArg l (h _ (toC_mem_complex_span hA))).trans (map_zero l)
            rw [← int_matrix_map_mul_gaussian_theta_transformations]
            exact (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm.trans (by rw [h3, map_zero])) one_point_weighted_sum_probabilistic_independence_bounds
      rw [← map_rat_cast_idempotent, h2]
      exact (Submodule.mem_bot ℂ).2 (Matrix.map_zero _ ofReal_zero))
  let β : LinearMap.BilinForm ℂ (matrix_over g ℂ) := (LinearMap.mul ℂ (matrix_over g ℂ)).compr₂ (Matrix.traceLinearMap _ ℂ ℂ)
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := β) (W := theta_series_lie_algebra.cons_bit 𝔫)
    fun u w h => (trace_mul_comm w u).trans h).2 (Submodule.disjoint_def.2 fun z h2 h3 => h1 z h2 h3)
  refine ⟨h1, (theta_series_lie_algebra.cons_bit 𝔫).projection _ hc, fun Y => ⟨Submodule.projection_apply_mem hc Y, ?_⟩⟩
  refine (Submodule.projection_apply_eq_zero_iff hc).1 ?_
  rw [map_sub, Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc Y), sub_self]

theorem exists_omega_conjugation {𝔫 : Lie g} {a : matrix_over g ℂ}
    (h : ∀ z : matrix_over g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * theta_series_lie_algebra.toC z = theta_series_lie_algebra.toC z * a) (z : matrix_over g ℂ)
    (hz : ∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, z * b = b * z) : a * z = z * a :=
  mem_iff_ad_zero.1 (submodule_membership_via_rat_maps (exists_commute a) z fun l => mem_iff_ad_zero.2 (h _ fun b hb => by
    rw [← map_l_commutes_with_rat_matrix_mul_right, ← map_l_commutes_with_rat_matrix_mul]
    exact congrArg (fun x : matrix_over g ℂ => x.map l) (hz _ (toC_mem_complex_span hb))))

theorem prop_hypothesis_chain_h_holds : central_element_decomposition_hypothesis_chain := by
  intro _ le_H_plus_one_times_pi g 𝔫 τ a hn ha h1 h2
  obtain ⟨nd, p, hp⟩ := lie_nilpotent_trace_decomposition le_H_plus_one_times_pi hn
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := hp a
  generalize p a = n at matrix_right_inverse matrix_left_inverse
  have s1 : anti_commutes_with_J (a - n) := (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℂ).sub_mem ha (complex_span_elements_integral hn.2.1 matrix_right_inverse)
  have c1 : ∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, (a - n) * b = b * (a - n) := fun b hb => by
    refine sub_eq_zero.1 (nd _ ?_ fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_)
    · convert (theta_series_lie_algebra.cons_bit 𝔫).sub_mem (h2 b hb) (bilinear_on_spans matrix_right_inverse hb) using 1
      noncomm_ring
    · rw [← matrix_left_inverse _ (bilinear_on_spans hb one_point_weighted_sum_probabilistic_independence_bounds)]
      generalize a - n = ζ
      simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
      rw [trace_mul_comm b, Matrix.mul_assoc]
  have c2 : ∀ z : matrix_over g ℂ, (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, z * b = b * z) → (a - n) * z = z * (a - n) := fun z hz => by
    rw [Matrix.sub_mul, Matrix.mul_sub, exists_omega_conjugation h1 z hz, hz n matrix_right_inverse]
  refine ⟨a - n, by rwa [sub_sub_cancel], s1, ?_, c1, c2, fun y hy => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := (le_H_plus_one_times_pi g 𝔫 τ hn).2.2.2.2.1
    have h3 := c2 (real_cast_bound_at_level (cast_to_complex τ - A)) fun b hb => mem_iff_ad_zero.1 (span_le_iff (exists_commute _) (fun B hB => mem_iff_ad_zero.2 (by
      rw [theta_series_lie_algebra.toC, ← map_rat_cast_idempotent, ← complexify_preserves_matrix_mul, ← complexify_preserves_matrix_mul, (hA' _ (cast_mem_extend_scalars_iff (U := 𝔫.toSubmodule) hB)).1])) hb)
    rw [map_sub_distributive, Matrix.mul_sub (a - n), Matrix.sub_mul _ _ (a - n), c1 _ (real_lie_element_mem_complex_span hA)] at h3
    exact sub_left_injective h3
  · have e : ∀ b : matrix_over g ℂ, anti_commutes_with_J b → b * (vecMulVec y y * J (Fin g) ℂ) - vecMulVec y y * J (Fin g) ℂ * b =
        (vecMulVec (b *ᵥ y) y + vecMulVec y (b *ᵥ y)) * J (Fin g) ℂ := fun b hb => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hb, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul y y bᵀ, vecMul_transpose, Matrix.add_mul]
    have h3 := c2 (vecMulVec y y * J (Fin g) ℂ) fun b hb => (sub_eq_zero.1 (by
      rw [e b (complex_span_elements_integral hn.2.1 hb), hy b hb]; simp)).symm
    rw [← sub_eq_zero, e _ s1] at h3
    have h4 := congrArg (fun X : matrix_over g ℂ => X * J (Fin g) ℂ) h3
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at h4
    by_cases h0 : y = 0
    · rw [h0, mulVec_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    generalize (a - n) *ᵥ y = u at h4
    have h5 : ∀ i, u i * y j + y i * u j = 0 := fun i => congrFun (congrFun h4 i) j
    have reduction_coordinate_height_dichotomy : u j = 0 := (mul_eq_zero.1 (show u j * y j = 0 by linear_combination h5 j / 2)).resolve_right hj
    ext i
    exact (mul_eq_zero.1 (show u i * y j = 0 by linear_combination h5 i - y i * reduction_coordinate_height_dichotomy)).resolve_right hj

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
