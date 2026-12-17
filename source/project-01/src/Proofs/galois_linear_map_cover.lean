import Proofs.linear_map_eval_compatibility

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : analytic_cover_structure g q m C Γ} {Y' : analytic_cover_structure g q m' C' Γ}
  {S : Set (C × C')}

private theorem nonvanishing_eventually_near_zero {Q : MvPolynomial (Fin m) ℂ} (h : eval (Y.variable_inclusion_map_substitution_polynomial_construction 0) Q ≠ 0) :
    ∀ᶠ a in 𝓝 0, eval (Y.variable_inclusion_map_substitution_polynomial_construction a) Q ≠ 0 := by
  have c : Continuous Y.variable_inclusion_map_substitution_polynomial_construction := continuous_pi fun i =>
    (structure_differentiable_at_zero.continuous_2 (Y.spanning_property_scaled.isTheta i).1).comp (continuous_const_smul 16)
  exact ((MvPolynomial.continuous_eval Q).comp c).continuousAt.eventually_ne h

private theorem scalar_nonzero_from_nonzero_component {ι : Type} {x y : ι → ℂ} {c : ℂ} (h : ∀ i, x i = c * y i) {i} (k : x i ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact k (by rw [h, zero_mul])

private theorem galois_action_scales_homogeneous_eval {σ : Γ} {a b : V (Fin g)} (k : Y.action σ (Y.cover.map a) = Y.cover.map b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d →
      σ.1 (eval (Y.variable_inclusion_map_substitution_polynomial_construction a) Q) = c * eval (Y.variable_inclusion_map_substitution_polynomial_construction b) (map (σ.1 : ℂ →+* ℂ) Q) := by
  obtain ⟨c, hc⟩ := analytic_cover_structure.action_cover_map_proportional_iff.1 k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (analytic_cover_structure.coordinate_vector_nonzero (Y := Y) a)
  refine ⟨c ^ d, pow_ne_zero _ (scalar_nonzero_from_nonzero_component hc (i := i) ((map_ne_zero σ.1).2 hi)), fun Q hQ => ?_⟩
  rw [← eval_homogeneous_scaling_matrix_quadratic_forms_3 (hQ.map _), ← funext hc]
  exact map_eval (σ.1 : ℂ →+* ℂ) (Y.variable_inclusion_map_substitution_polynomial_construction a) Q

private theorem inner_product_preservation (h : Y.analytic_slice_structure Y' d S) {G} (hG : Y.equivariant_ratio_condition Y' d S G) (σ : Γ) :
    Y.equivariant_ratio_condition Y' d S fun i => map (σ.1 : ℂ →+* ℂ) (G i) := by
  refine ⟨fun i => (hG.1 i).map _, ?_, fun a a' ha => ?_⟩
  · obtain ⟨i, hi⟩ := hG.2.1
    obtain ⟨c, -, hc⟩ := galois_action_scales_homogeneous_eval (Y := Y) (d := d) (σ := σ) (a := 0) (b := 0) (by simp)
    refine ⟨i, fun k => hi ?_⟩
    rw [← map_eq_zero σ.1, hc _ (hG.1 i), k, mul_zero]
  · have hs := h.E_element_sum_zero σ⁻¹ _ ha
    obtain ⟨b, hb⟩ := Y.cover.surjective (Y.action σ⁻¹ (Y.cover.map a))
    obtain ⟨b', hb'⟩ := Y'.cover.surjective (Y'.action σ⁻¹ (Y'.cover.map a'))
    rw [← hb, ← hb'] at hs
    obtain ⟨c, hc⟩ := hG.2.2 b b' hs
    obtain ⟨c₁, h₀, h₁⟩ := galois_action_scales_homogeneous_eval (Y := Y) (d := d) (σ := σ) (a := b) (b := a)
      (by rw [hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    obtain ⟨c₂, h₂⟩ := (analytic_cover_structure.action_cover_map_proportional_iff (Y := Y') (σ := σ) (a := b') (b := a')).1
      (by rw [hb', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    refine ⟨c₁⁻¹ * (σ.1 c * c₂), fun i => ?_⟩
    rw [mul_assoc, mul_assoc, ← h₂, ← map_mul, ← hc, h₁ _ (hG.1 i), inv_mul_cancel_left₀ h₀]

private theorem as_determinant (h : Y.analytic_slice_structure Y' d S) {G H} (hG : Y.equivariant_ratio_condition Y' d S G) (hH : Y.equivariant_ratio_condition Y' d S H) (a i j) :
    eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (G i) * eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (H j) =
      eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (G j) * eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (H i) := by
  have := h.dense (d + d) (by unfold degree_bound_formula_matrix_quadratic_forms_3; omega) (G i * H j - G j * H i)
    (((hG.1 i).mul (hH.1 j)).sub ((hG.1 j).mul (hH.1 i))) (fun b ⟨p, hp, e⟩ => ?_) a
  · simpa only [map_sub, map_mul, sub_eq_zero] using this
  · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
    have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
    obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
    obtain ⟨c', hc'⟩ := hH.2.2 b b' hp'
    simp only [map_sub, map_mul, hc, hc']
    ring

private theorem linear_maps_agree_on_cover (h : Y.analytic_slice_structure Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.equivariant_ratio_condition Y' d S G) (hH : Y.equivariant_ratio_condition Y' d S H) (ideal_restriction : Y.equivariant_ratio_condition Y' d (Y.unit_graph_submodule Y' U) G)
    (scaled_k_pow8 : Y.equivariant_ratio_condition Y' d (Y.unit_graph_submodule Y' W) H) (a) : Y'.cover.map (U a) = Y'.cover.map (W a) := by
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  refine DFunLike.congr_fun (add_hom_eq_of_eventually_eq (u := Y'.cover.map.comp U.toAddMonoidHom)
    (v := Y'.cover.map.comp W.toAddMonoidHom) ?_) a
  filter_upwards [nonvanishing_eventually_near_zero hi, nonvanishing_eventually_near_zero hj] with b hb hb'
  change Y'.cover.map (U b) = Y'.cover.map (W b)
  obtain ⟨c, hc⟩ := ideal_restriction.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := scaled_k_pow8.2.2 b (W b) ⟨b, rfl⟩
  refine analytic_cover_structure.cover_map_proportional_iff.2 ((proportional_iff_cross_product_zero (analytic_cover_structure.coordinate_vector_nonzero _)).2 fun r s => ?_)
  have := as_determinant h hG hH b r s
  rw [hc, hc, hc', hc'] at this
  apply mul_left_cancel₀ (mul_ne_zero (scalar_nonzero_from_nonzero_component hc hb) (scalar_nonzero_from_nonzero_component hc' hb'))
  linear_combination this

theorem analytic_cover_structure.analytic_slice_structure.existence_of_linear_map_and_family (h : Y.analytic_slice_structure Y' d S) :
    ∃ U G, Y.linear_map_compatibility_dense_set_cover_map Y' U ∧ Y.equivariant_ratio_condition Y' d S G ∧ Y.equivariant_ratio_condition Y' d (Y.unit_graph_submodule Y' U) G := by
  obtain ⟨G, hG⟩ := h.decomposition_mono
  obtain ⟨U, lin, ker, hU⟩ := h.lattice_linear_equiv hG
  refine ⟨U, G, ⟨lin, ker, fun σ n a a' _ _ k => ?_⟩, hG, hU⟩
  obtain ⟨W, -, -, hW⟩ := h.lattice_linear_equiv (inner_product_preservation h hG σ)
  have e := linear_maps_agree_on_cover h hG (inner_product_preservation h hG σ) hU hW
  let Φ : C →+ C' := Y.cover.map.liftOfSurjective Y.cover.surjective
    ⟨Y'.cover.map.comp U.toAddMonoidHom, fun x hx => ker x hx⟩
  have hΦ : ∀ x, Φ (Y.cover.map x) = Y'.cover.map (U x) := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨i, hi⟩ := hG.2.1
  rw [← hΦ a', ← k]
  refine DFunLike.congr_fun (add_hom_eq_of_eventually_eq
    (u := (Y'.action σ).toAddMonoidHom.comp (Y'.cover.map.comp U.toAddMonoidHom))
    (v := Φ.comp ((Y.action σ).toAddMonoidHom.comp Y.cover.map)) ?_) a
  filter_upwards [nonvanishing_eventually_near_zero hi] with b hb
  obtain ⟨b', hb'⟩ := Y.cover.surjective (Y.action σ (Y.cover.map b))
  change Y'.action σ (Y'.cover.map (U b)) = Φ (Y.action σ (Y.cover.map b))
  rw [← hb', hΦ, e b']
  obtain ⟨c, hc⟩ := hU.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hW.2.2 b' (W b') ⟨b', rfl⟩
  obtain ⟨c₁, -, h₁⟩ := galois_action_scales_homogeneous_eval (d := d) hb'.symm
  have c₀ : σ.1 c ≠ 0 := (map_ne_zero σ.1).2 (scalar_nonzero_from_nonzero_component hc hb)
  refine analytic_cover_structure.action_cover_map_proportional_iff.2 ⟨(σ.1 c)⁻¹ * (c₁ * c'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hc', ← h₁ _ (hG.1 j), hc, map_mul, inv_mul_cancel_left₀ c₀]

private theorem linear_map_zero_from_cover {W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ a, Y.cover.map (W a) = 0) :
    W = 0 := by
  have key : ∀ x : ℝ, (∀ t : ℝ, ∃ z : ℤ, t * x = z) → x = 0 := by
    intro x hx
    by_contra x₀
    obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by rw [← hz]; field_simp
      exact_mod_cast this
    omega
  refine LinearMap.ext fun a => Prod.ext (funext fun i => key _ fun t => ?_) (funext fun i => key _ fun t => ?_)
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.1 i, by simpa [lattice_span] using congrArg (fun v => v.1 i) hl⟩
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.2 i, by simpa [lattice_span] using congrArg (fun v => v.2 i) hl⟩

private theorem composition_is_identity_matrix_quadratic_forms_2 (h : Y.analytic_slice_structure Y' d S) {G H} {U W : V (Fin g) →ₗ[ℝ] V (Fin g)}
    (hG : Y.equivariant_ratio_condition Y' d S G) (hH : Y'.equivariant_ratio_condition Y d (Prod.swap ⁻¹' S) H) (ideal_restriction : Y.equivariant_ratio_condition Y' d (Y.unit_graph_submodule Y' U) G)
    (scaled_k_pow8 : Y'.equivariant_ratio_condition Y d (Y'.unit_graph_submodule Y W) H) : W ∘ₗ U = LinearMap.id := by
  have ev : ∀ (x : Fin m → ℂ) i, eval x (aeval G (H i)) = eval (fun j => eval x (G j)) (H i) := fun x i => by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ ..
  have minor : ∀ a i j, eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (aeval G (H i)) * Y.variable_inclusion_map_substitution_polynomial_construction a j =
      eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (aeval G (H j)) * Y.variable_inclusion_map_substitution_polynomial_construction a i := fun a i j => by
    have := h.dense (d * d + 1) (by unfold degree_bound_formula_matrix_quadratic_forms_3; omega) (aeval G (H i) * X j - aeval G (H j) * X i)
      ((((hH.1 i).aeval G hG.1).mul (isHomogeneous_X _ j)).sub (((hH.1 j).aeval G hG.1).mul (isHomogeneous_X _ i)))
      (fun b ⟨p, hp, e⟩ => ?_) a
    · simpa only [map_sub, map_mul, sub_eq_zero, eval_X] using this
    · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
      have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
      obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
      obtain ⟨c', hc'⟩ := hH.2.2 b' b hp'
      simp only [map_sub, map_mul, eval_X, ev, hc, eval_homogeneous_scaling_matrix_quadratic_forms_3 (hH.1 _), hc']
      ring
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  have h₀ : eval (Y.variable_inclusion_map_substitution_polynomial_construction 0) (aeval G (H j)) ≠ 0 := by
    obtain ⟨c, hc⟩ := ideal_restriction.2.2 0 (U 0) ⟨0, rfl⟩
    simp only [ev, hc, eval_homogeneous_scaling_matrix_quadratic_forms_3 (hH.1 _), map_zero]
    exact mul_ne_zero (pow_ne_zero _ (scalar_nonzero_from_nonzero_component hc hi)) hj
  have e : Y.cover.map.comp (W ∘ₗ U).toAddMonoidHom = Y.cover.map := by
    refine add_hom_eq_of_eventually_eq ?_
    filter_upwards [nonvanishing_eventually_near_zero h₀] with b hb
    obtain ⟨c, hc⟩ := ideal_restriction.2.2 b (U b) ⟨b, rfl⟩
    obtain ⟨c', hc'⟩ := scaled_k_pow8.2.2 (U b) (W (U b)) ⟨U b, rfl⟩
    have ratio_le_sum_cross : ∀ r, eval (Y.variable_inclusion_map_substitution_polynomial_construction b) (aeval G (H r)) = c ^ d * c' * Y.variable_inclusion_map_substitution_polynomial_construction (W (U b)) r := fun r => by
      simp only [ev, hc, eval_homogeneous_scaling_matrix_quadratic_forms_3 (hH.1 _), hc', mul_assoc]
    refine analytic_cover_structure.cover_map_proportional_iff.2 ((proportional_iff_cross_product_zero (analytic_cover_structure.coordinate_vector_nonzero _)).2 fun r s => ?_)
    have := minor b r s
    rw [ratio_le_sum_cross, ratio_le_sum_cross, mul_assoc, mul_assoc _ _ (Y.variable_inclusion_map_substitution_polynomial_construction b r)] at this
    exact mul_left_cancel₀ (scalar_nonzero_from_nonzero_component ratio_le_sum_cross hb) this
  rw [← sub_eq_zero]
  refine linear_map_zero_from_cover (Y := Y) fun a => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun e a

theorem analytic_cover_structure.analytic_slice_structure.lift_equiv_from_images (h : Y.analytic_slice_structure Y' d S) (h' : Y'.analytic_slice_structure Y d (Prod.swap ⁻¹' S)) :
    ∃ U : V (Fin g) ≃ₗ[ℝ] V (Fin g), Y.linear_map_compatibility_dense_set_cover_map Y' U ∧ Y'.linear_map_compatibility_dense_set_cover_map Y U.symm := by
  obtain ⟨U, G, hU, hG, ideal_restriction⟩ := h.existence_of_linear_map_and_family
  obtain ⟨W, H, hW, hH, scaled_k_pow8⟩ := h'.existence_of_linear_map_and_family
  exact ⟨LinearEquiv.ofLinearMap U W (composition_is_identity_matrix_quadratic_forms_2 h' hH hG scaled_k_pow8 ideal_restriction) (composition_is_identity_matrix_quadratic_forms_2 h hG hH ideal_restriction scaled_k_pow8), hU, hW⟩

end matrix_quadratic_forms_2
