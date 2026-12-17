module
public import Proofs.effective_nullstellensatz_4

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

theorem coeff_bound_rename_subset {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {s : ℕ} (h : ∀ a, |p.coeff a| ≤ s) (a : τ →₀ ℕ) :
    |(rename f p).coeff a| ≤ s := by
  classical
  by_cases ha : a ∈ (rename f p).support
  · rw [support_rename_of_injective hf] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rw [coeff_rename_mapDomain f hf]
    exact h b
  · rw [mem_support_iff, not_not] at ha
    rw [ha]
    simp

namespace implicit_function_data_gaussian_theta_transformations

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem dependent_set_equiv_membership (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def dependent_set_equiv_reindex (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.dependent_set_equiv_membership e i).1 i.2⟩
  invFun j := ⟨e j, (V.dependent_set_equiv_membership e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def system_renamed_by_equiv (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) : implicit_function_data_gaussian_theta_transformations β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.dependent_set_equiv_reindex e i))
  Δ := rename e V.Δ
  det_divides_delta := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.dependent_set_equiv_reindex e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.dependent_set_equiv_reindex e) (V.dependent_set_equiv_reindex e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.det_divides_delta

theorem renamed_eqn_compatibility (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) (x : V.dependent) :
    (V.system_renamed_by_equiv e).eqn ⟨e x, (V.dependent_set_equiv_membership e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.dependent_set_equiv_reindex e _)) = _
  congr 2
  ext
  simp [dependent_set_equiv_reindex]

theorem ideal_span_preserved_under_rename (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.system_renamed_by_equiv e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.renamed_eqn_compatibility e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem vars_of_rename_preimage (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (boolean_component_weight : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p boolean_component_weight

theorem property_preserved_under_rename_elimination_data_jacobi_presentation (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) (hV : V.separating_element_data) :
    (V.system_renamed_by_equiv e).separating_element_data := by
  obtain ⟨d⟩ := hV
  have not_indep_x : ∀ u, e u ∈ (V.system_renamed_by_equiv e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have h_const_apply := V.renamed_eqn_compatibility e ⟨d.sub_fin_succ, d.sequence_membership⟩
  refine ⟨{
    sub_fin_succ := e d.sub_fin_succ
    sequence_membership := (not_indep_x _).2 d.sequence_membership
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    eqn_decomp := by
      rw [h_const_apply, d.eqn_decomp]
      simp
    remainder_degree_lt := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.remainder_degree_lt
    var_not_dependent := by
      intro v boolean_component_weight
      rw [h_const_apply] at boolean_component_weight
      obtain ⟨u, hu, rfl⟩ := vars_of_rename_preimage e boolean_component_weight
      rcases d.var_not_dependent u hu with h | h
      · exact Or.inl (by rwa [not_indep_x])
      · exact Or.inr (by rw [h])
    h_vars_indep := by
      intro v boolean_component_weight
      obtain ⟨u, hu, rfl⟩ := vars_of_rename_preimage e boolean_component_weight
      rw [not_indep_x]
      exact d.h_vars_indep u hu
    denominator := rename e d.denominator
    non_dependent_vars := by
      intro v boolean_component_weight
      obtain ⟨u, hu, rfl⟩ := vars_of_rename_preimage e boolean_component_weight
      rw [not_indep_x]
      exact d.non_dependent_vars u hu
    cramer_vector := fun x => rename e (d.cramer_vector (e.symm x))
    cramer_vars_bound := by
      intro x hx kernel_nonzero v boolean_component_weight
      obtain ⟨u, hu, rfl⟩ := vars_of_rename_preimage e boolean_component_weight
      have hx' : e.symm x ∈ V.dependent := by rwa [← not_indep_x, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.sub_fin_succ := fun h => kernel_nonzero (by rw [← h, e.apply_symm_apply])
      rcases d.cramer_vars_bound _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [not_indep_x])
      · exact Or.inr (by rw [h])
    h_elimination := by
      intro x kernel_nonzero
      have hne' : ((V.dependent_set_equiv_reindex e x : V.dependent) : α) ≠ d.sub_fin_succ := fun h =>
        kernel_nonzero (by rw [← h]; simp [dependent_set_equiv_reindex])
      change rename e (V.eqn (V.dependent_set_equiv_reindex e x)) = _
      rw [d.h_elimination _ hne']
      simp [dependent_set_equiv_reindex]
    discriminant := rename e d.discriminant
    vars_not_dependent := by
      intro v boolean_component_weight
      obtain ⟨u, hu, rfl⟩ := vars_of_rename_preimage e boolean_component_weight
      rw [not_indep_x]
      exact d.vars_not_dependent u hu
    bezout_coeff_a_bezout_coefficients_and_padic_valuation := rename e d.bezout_coeff_a_bezout_coefficients_and_padic_valuation
    bezout_coeff_b_bezout_coefficients_and_padic_valuation := rename e d.bezout_coeff_b_bezout_coefficients_and_padic_valuation
    bezout_identity_for_norm_derivative := by
      rw [h_const_apply, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.bezout_identity_for_norm_derivative]
    leading_dvd_discriminant := map_dvd _ d.leading_dvd_discriminant
    denominator_divides_discriminant := map_dvd _ d.denominator_divides_discriminant
    disc_dvd_delta := map_dvd _ d.disc_dvd_delta }⟩

theorem measure_preserved_under_equiv [Fintype α] [Fintype β] (V : implicit_function_data_gaussian_theta_transformations α) (e : α ≃ β) {s : ℕ}
    (h : V.bounded_size_condition s) : (V.system_renamed_by_equiv e).bounded_size_condition s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact coeff_bound_rename_subset e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact coeff_bound_rename_subset e.injective h4

end implicit_function_data_gaussian_theta_transformations

def implicit_function_data_gaussian_theta_transformations.option_measure_instance (ι : Type) [DecidableEq ι] : implicit_function_data_gaussian_theta_transformations (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  det_divides_delta := dvd_zero _

theorem implicit_function_data_gaussian_theta_transformations.option_measure_satisfies_property (ι : Type) [DecidableEq ι] :
    (implicit_function_data_gaussian_theta_transformations.option_measure_instance ι).separating_element_data :=
  ⟨{sub_fin_succ := none
    sequence_membership := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    eqn_decomp := by simp [implicit_function_data_gaussian_theta_transformations.option_measure_instance]
    remainder_degree_lt := by simp
    var_not_dependent := by
      intro v boolean_component_weight
      right
      simpa [implicit_function_data_gaussian_theta_transformations.option_measure_instance, vars_X] using boolean_component_weight
    h_vars_indep := by simp
    denominator := 1
    non_dependent_vars := by simp
    cramer_vector := fun _ => 0
    cramer_vars_bound := by
      intro x hx kernel_nonzero
      exact absurd (Finset.mem_singleton.1 hx) kernel_nonzero
    h_elimination := by
      rintro ⟨x, hx⟩ kernel_nonzero
      exact absurd (Finset.mem_singleton.1 hx) kernel_nonzero
    discriminant := 1
    vars_not_dependent := by simp
    bezout_coeff_a_bezout_coefficients_and_padic_valuation := 0
    bezout_coeff_b_bezout_coefficients_and_padic_valuation := 1
    bezout_identity_for_norm_derivative := by simp [implicit_function_data_gaussian_theta_transformations.option_measure_instance]
    leading_dvd_discriminant := dvd_zero _
    denominator_divides_discriminant := dvd_zero _
    disc_dvd_delta := dvd_zero _ }⟩

theorem implicit_function_data_gaussian_theta_transformations.option_measure_large_s (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (implicit_function_data_gaussian_theta_transformations.option_measure_instance ι).bounded_size_condition s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [implicit_function_data_gaussian_theta_transformations.option_measure_instance],
    fun a => by simp [implicit_function_data_gaussian_theta_transformations.option_measure_instance]⟩
  · simp only [implicit_function_data_gaussian_theta_transformations.option_measure_instance, totalDegree_X]
    omega
  · simp only [implicit_function_data_gaussian_theta_transformations.option_measure_instance, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end bounded_height_framework.gaussian_theta_transformations
