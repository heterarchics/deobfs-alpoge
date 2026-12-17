import Proofs.homogeneous_vanishing_height_3
import Proofs.galois_closure_degree_bound
import Proofs.polynomial_vanishing_density

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_spec Module

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem exists_solution_of_nonzero {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (lattice_reindexing_linear_maps.K.ring_hom_row_transfer.linear_independence_transfer_ring_hom_row_transfer i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem exists_int_matrix_lift {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => ring_automorphism_lifting.K.fixed_point_in_subfield 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => exists_solution_of_nonzero i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem linear_form_as_homogeneous_polynomial (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace abelian_variety_structure_matrix_quadratic_forms

variable (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m)

private def coeff_in_W_of_sum_mem : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) :=
  let c := X.lift_coefficient_tuple
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem exists_unit_inverse {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.lift_coefficient_tuple.lifts_to P y) {x}
    (e : (X.exp (X.linear *ᵥ affine_transform X.Ω x)).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map X.coeff_in_W_of_sum_mem ψ h)).1 (e ▸ X.variable_inclusion_map_substitution_polynomial_construction x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem exponential_vanishes_on_real_scalars (l) : X.exp (X.linear *ᵥ affine_transform X.Ω ((k : ℝ) • lattice_span l)) = 0 := by
  rw [omega_form_smul, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem homogeneous_poly_theta_eval_weighted (l) : periodic_eigenform_structure (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.complex_analytic_subalgebra_discriminant_fiber_algebra l, fun v => X.periodic l _ (by
    rw [← X.exponential_vanishes_on_real_scalars (2 • v)]
    congr 3
    ext <;> simp [lattice_span] <;> ring)⟩

omit [NumberField K] in
private theorem linear_dot_form_satisfies_condition (w : Fin m → ℂ) : periodic_eigenform_structure (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := linear_form_as_homogeneous_polynomial w
  simpa only [e, one_mul] using periodic_eigenform_structure.homogeneous_poly_eval X.homogeneous_poly_theta_eval_weighted hQ

omit [NumberField K] in
private theorem polynomial_as_exponential_image (Q : valuation_ring_structure A σ) : ∃ x, X.exp (X.linear *ᵥ affine_transform X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.schematization_data_2.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem eval_zero_iff_homogeneous {P : valuation_ring_structure A (RingHom.id K)} (dense : ample_line_bundle P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ affine_transform X.Ω (n • a))).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification σ ≫ (n • P).additive_spec_hom_left_component) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.complex_analytic_subalgebra_discriminant_fiber_algebra
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (affine_transform X.Ω x))) :=
    ⟨_, complex_exp_ne_zero_complex_exponential_fundamentals _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.lift_coefficient_tuple.lifts_to (X.exp v).additive_spec_hom_left_component fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, infinite_place_coefficient_data, q⟩ := value x
    exact (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem (X.variable_inclusion_map_substitution_polynomial_construction x)).2 ⟨(Units.mk0 κ infinite_place_coefficient_data)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ]
  refine mul_eq_zero_of_right _ (homogeneous_polynomial_vanishing_spread (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.schematization_data_2.1, X.schematization_data_2.2, X.schematization_data_2.3, X.schematization_data_2.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (affine_transform X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul X.coeff_in_W_of_sum_mem (co v)).1 (p ▸ vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map X.coeff_in_W_of_sum_mem (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, infinite_place_coefficient_data, q⟩ := value (n • a)
    have := zero n
    rw [q, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ infinite_place_coefficient_data)

end abelian_variety_structure_matrix_quadratic_forms

theorem abelian_variety_structure_matrix_quadratic_forms.galois_extension_construction (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m) (N₀ : N ≠ 0) (z_sub_x_ne_zero : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : valuation_ring_structure A (RingHom.id K)} (dense : ample_line_bundle P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.lift_coefficient_tuple.lifts_to (j • P).additive_spec_hom_left_component (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : section_data_structure K L g k N m),
      finrank ℚ L ≤ auxiliary_factorial_bound g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)
  obtain ⟨R, hR⟩ := X.symm_implies.lift_equiv_from_images
  let j : V (Fin g) →+ lattice_reindexing_linear_maps.finite_cover_structure.low_rank_decomposition_circuit_complexity_encoding_3 (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ affine_transform X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • lattice_span l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.exponential_vanishes_on_real_scalars l
  obtain ⟨L, _, _, le, deg, fix⟩ := galois_closure_modular_function_field (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (j := j) ⟨X.dim_eq, X.symm_implies, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact group_action_lifting.T.mem_lattice_iff_exists_index.2 ⟨_, R.injective (by rw [hR, lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (group_action_lifting.T.mem_lattice_iff_exists_index.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.schematization_data_2.1, X.schematization_data_2.2, X.schematization_data_2.3, X.schematization_data_2.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ z_sub_x_ne_zero
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)
  obtain ⟨a, ha⟩ := X.polynomial_as_exponential_image (valuation_ring_structure.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ affine_transform X.Ω (n • a))).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ≫ (n • P).additive_spec_hom_left_component := by
    rw [← hj, map_nsmul, hj]
    exact congrArg galois_stabilizer_spec.valuation_ring_structure.additive_spec_hom_left_component ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ infinite_place_coefficient_data hκ using fun n => X.exists_unit_inverse _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.finite_rank_spanning_set b)
  replace hC (x) : of C *ᵥ (X.form · x) = evaluation_2 N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := exists_int_matrix_lift i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => nonvanishing_of_nonzero_coefficients X.symm_implies hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := periodic_eigenform_structure.proportional_evaluation_maps (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.symm_implies (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.linear_dot_form_satisfies_condition _) (fun b => X.linear_dot_form_satisfies_condition _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (nonvanishing_of_nonzero_coefficients X.symm_implies hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.polynomial_as_exponential_image (lattice_reindexing_linear_maps.finite_cover_structure.conjugate_clm (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.exists_unit_inverse (τ.symm : ℂ →+* ℂ) (X.variable_inclusion_map_substitution_polynomial_construction x) (x := y)
            ((congrArg galois_stabilizer_spec.valuation_ring_structure.additive_spec_hom_left_component hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (infinite_place_coefficient_data n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.symm_implies,
    X.ne_zero, X.homogeneous_poly_theta_eval_weighted, fun n => ⟨_, infinite_place_coefficient_data n, hκ n⟩, fun x b => ?_, fun Q n => X.eval_zero_iff_homogeneous dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := linear_form_as_homogeneous_polynomial (C b - f • i ∘ M b)
  have := X.eval_zero_iff_homogeneous dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end matrix_quadratic_forms_2
