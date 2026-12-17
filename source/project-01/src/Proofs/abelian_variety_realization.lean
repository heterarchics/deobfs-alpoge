import Proofs.matrix_quadratic_forms_height
import Proofs.integral_points_abelian_variety
import Proofs.lattice_basis_function
import Proofs.algebraic_ratio_transfer
import Proofs.lattice_quotient_interpolation

namespace matrix_quadratic_forms_2

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix ring_automorphism_lifting.K

section
open vanishing_ideal_cone_geometry galois_stabilizer_arithmetic axiom_bundle

private theorem number_field_realization {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : complex_analytic_structure e Λ f) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∃ (K : field_structure_def) (_ : NumberField K) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c u : _), (∀ i, y i ∈ K) ∧ surjective_lattice_quotient_structure e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := finite_set_ring_automorphism_fixed_points (product_closure_under_multiplication h)
  let S : Set algebraic_closure_Q_galois_stabilizer_arithmetic := (s ∪ Finset.univ.image y : Finset algebraic_closure_Q_galois_stabilizer_arithmetic)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.existence_with_galois_condition (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', sigma_equiv_mod_lattice f σ z w ∧ sigma_equiv_mod_lattice f σ z' w' ∧ sigma_equiv_mod_lattice f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (prod_proportional_iff_pointwise (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine sigma_equiv_induced_homomorphism h (Q := sigma_equiv_mod_lattice f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [sigma_equiv_lattice_coset h k, add_sub_add_comm]
    exact add_mem ((sigma_equiv_lattice_coset h a').1 a) ((sigma_equiv_lattice_coset h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem dense_orbit_preimage_cover {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : affine_cover_data_vanishing_ideal_cone_geometry Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (mvpoly_eq_sum_monomials_from_support : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.tale_point_data (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (h_valuation_subring_6 : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := main_conclusion σ Y Set.univ O isClosed_univ O.2 (by simpa using h_valuation_subring_6)
  obtain ⟨w, rfl⟩ := mvpoly_eq_sum_monomials_from_support P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.regular_add_scalar b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (homogeneous_injective_system.ev_nonzero (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((homogeneous_injective_system.ev_nonzero hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open galois_stabilizer_spec

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem lattice_element_from_index (h : symmetric_positive_definite_imaginary Ω) {a : V (Fin g)} (k : affine_transform Ω a ∈ lattice_from_period_matrix_abelian_variety_classification Ω) : ∃ l, a = lattice_span l := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨v, ratio_le_sum_cross⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← ratio_le_sum_cross]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [affine_transform, lattice_span, cast_to_complex, mulVec, dotProduct, one_apply]

private theorem scaling_identity_matrix_quadratic_forms_2 (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) : to_int_finsupp N Ω a = evaluation_2 N Ω ((N : ℝ) • a) :=
  funext fun b => (theta_shift_identity_matrix_quadratic_forms_2 h _ b).symm

private theorem entropy_realization_from_number_field (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L} (hy : residue_pair_def i y (evaluation_2 N Ω 0)) : vanishing_ideal_cone_geometry.complex_analytic_structure e (lattice_from_period_matrix_abelian_variety_classification Ω) (discrete_gaussian_lattice N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := module_property_of_basis_function h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := lattice_element_from_index h k
  have alg (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : IsAlgebraic ℚ (evaluate_quadratic_form 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : scaled_y0 b' = scaled_y0 b := by
      ext i <;> simp only [b', scaled_y0, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : evaluate_quadratic_form 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [theta_shift_identity_matrix_quadratic_forms_2 h, evaluate_quadratic_form, sqrt_eight_lambda_eta, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => algebraic_element_in_image_matrix_quadratic_forms e (algebraicity_of_normalized_lattice_values h infinite_place_coefficient_data alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : main_result_degree_four (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [main_result_degree_four, approximation_hypotheses_valuation_definitions.embed_int_smul, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), hP, ← h.gaussian_power_formula, scaling_identity_matrix_quadratic_forms_2 h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ infinite_place_coefficient_data]

private theorem diophantine_approximation_data_matrix_quadratic_forms.exists_nonempty_level {L : Type} [Field L] [NumberField L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : field_structure_def) (_ : NumberField K) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : _) (m : ℕ)
      (_ : abelian_variety_structure_matrix_quadratic_forms A σ g 1 N m) (P : valuation_ring_structure A (RingHom.id K)), ample_line_bundle P := by
  have h := o.symm_implies
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  have tor := entropy_realization_from_number_field h N₀ hN e (by simpa using o.polarization_condition_dual_rational_subgroup 0)
  choose y hy using fun b => algebraic_element_in_image_matrix_quadratic_forms e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := number_field_realization tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := existence_of_structured_decomposition_matrix_quadratic_forms ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ lattice_from_period_matrix_abelian_variety_classification o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.tale_point_data (u (affine_transform o.Ω x)).additive_spec_hom_left_component (to_int_finsupp N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), h.gaussian_power_formula N x⟩
  have system_eval_scaled (j : ℕ) : to_int_finsupp N o.Ω (j • (N : ℝ)⁻¹ • o.a) = evaluation_2 N o.Ω (j • o.a) := by
    rw [scaling_identity_matrix_quadratic_forms_2 h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := o.polarization_condition_dual_rational_subgroup 1
  obtain ⟨Q, -, hQ⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma c (RingHom.id K) (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
    (P := (u (affine_transform o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ infinite_place_coefficient_data)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), system_eval_scaled, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (extended_index_type_sieve_bilinear_intersection_axioms (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.regular_add_scalar _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => to_int_finsupp N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O h_valuation_subring_6 => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.gaussian_power_formula N a) _⟩
  · obtain ⟨n, rfl⟩ := lattice_element_from_index h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [sqrt_eight_lambda_eta, h.gaussian_even_power_shift even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← approximation_hypotheses_valuation_definitions.ex_additive_law, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry]
    convert one_mul _
    convert approximation_hypotheses_valuation_definitions.ex_zero
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, scaling_identity_matrix_quadratic_forms_2 h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := dense_orbit_preimage_cover c (u := fun x => (u (affine_transform o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => scaling_identity_matrix_quadratic_forms_2 h x ▸ o.dense G n hG (fun j => system_eval_scaled j ▸ k j) _) h_valuation_subring_6
  have e₁ : axiom_bundle.valuation_ring_structure.map A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (RingHom.comp_id _) Q = u (affine_transform o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    axiom_bundle.valuation_ring_structure.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (axiom_bundle.valuation_ring_structure.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (spec_map_of_ring_hom_abelian_variety_classification (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem existence_base_case_instance : existence_base_case := by
  intro N N₀ hN
  have z_sub_x_ne_zero : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := number_field_with_property_exists N₀ z_sub_x_ne_zero
  exact o.exists_nonempty_level N₀ z_sub_x_ne_zero

end matrix_quadratic_forms_2
