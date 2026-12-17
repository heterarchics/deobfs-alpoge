import Proofs.theta_function_properties

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

namespace action_total_on_pairs

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ}

noncomputable def ideal_generator_map (X : shimura_data_matrix_quadratic_forms g k Γ) (r : ℕ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if lattice_rationality_condition X.lattice r (project_to_tail b) then embed_option_sigma X.Ω r (project_to_tail b) else 0

theorem theta_section_is_modular_form (hr : Even r) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (r * k)) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) (ideal_generator_map X r b) := by
  unfold ideal_generator_map
  split_ifs with h
  · exact lattice_function_congruence_even hr h
  · exact (eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)).zero_mem

theorem modular_form_theta_span (r₀ : r ≠ 0) (hr : Even r) (F : eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)) :
    ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨ideal_generator_map X r b, theta_section_is_modular_form hr b⟩ : eigenvalue_eigenspace_submodule _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := theta_series_decomposition_even r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • ideal_generator_map X r b
  unfold ideal_generator_map
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem base_fibre_nonzero (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients X.symm_implies hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : pair_of_rational_vectors (Fin g) := (r : ℚ)⁻¹ • pair_to_element_conversion w
  have ht : lattice_rationality_condition X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := pairing_is_integer_on_lattice_matrix_quadratic_forms (pair_maps_into_lattice w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← pairing_smul_left_nat, smul_inv_smul_2 r₀]
  have h_replace_form_eq : replace_form t = scaled_y0 b := by
    ext i <;> simp [t, w, replace_form, scaled_y0, pair_to_element_conversion, div_eq_inv_mul]
  refine ⟨embed_option_sigma X.Ω r t, lattice_function_congruence_even hr ht, ?_⟩
  rw [embed_option_sigma, h_replace_form_eq]
  rwa [theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies] at hb

theorem span_preserved_under_linear_action {ρ : Γ →* AddMonoid.End (eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem evaluation_proportional_via_lattice (E : theta_structure_matrix_quadratic_forms f Λ) (hΛ : ∀ a, affine_transform X.Ω a ∈ Λ ↔ a ∈ X.lattice_from_period_matrix_abelian_variety_classification)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (affine_transform X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (16 ^ 2) (ψ' j))
    (n_complement : ∀ j, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F → is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F' →
        conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, bounded_implies_contdiff_2, hρ⟩ := X.galois_representative_exists r₀ hr
  let G : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (r * k) → eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2) := fun b => ⟨ideal_generator_map X r b, theta_section_is_modular_form hr b⟩
  have span : ∀ F, ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := modular_form_theta_span r₀ hr
  have span_preserved := span_preserved_under_linear_action hρ span σ
  have val {ι : Type} [Fintype ι] {H : eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, lie_algebra_slice_axioms_bundle⟩ := base_fibre_nonzero r₀ hr x
    obtain ⟨c, hc⟩ := span_preserved ⟨F, hF⟩
    by_contra! h
    exact lie_algebra_slice_axioms_bundle (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, lie_algebra_slice_axioms_bundle⟩ := base_fibre_nonzero r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact lie_algebra_slice_axioms_bundle (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := bounded_point_existence (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' n_complement
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => bounded_implies_contdiff_2 σ (G b)) ne' a
  obtain ⟨j₀, sieve_bound⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (affine_transform X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (affine_transform X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero infinite_place_coefficient_data hj
  have h_sigma_nonzero : σ.1 (ψ j₀ a) ≠ 0 := by simpa using sieve_bound
  have perm_on_fin : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero h_sigma_nonzero perm_on_fin (by rw [this, ← mul_assoc, o, zero_mul])
    · exact h_sigma_nonzero o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := equivariant_target_uniqueness_theta_series_lattice_action_3 hF' (ρ σ ⟨F, hF⟩).2 cF (bounded_implies_contdiff_2 σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end action_total_on_pairs

open action_total_on_pairs in
theorem main_implication_height_approximation_main : has_finite_rank_span_condition → action_total_on_pairs := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, bounded_implies_contdiff_2, hρ⟩ := X.galois_representative_exists (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have span_by_psi : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => span_by_psi (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => span_preserved_under_linear_action hρ span_by_psi σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := evaluation_proportional_via_lattice (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => bounded_implies_contdiff_2 σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, infinite_place_coefficient_data, h_step_result_2⟩ := step r r₀ hr
  have parameter_c_is_nonzero : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', h_kappa_prop_3, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (affine_transform X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero h_kappa_prop_3 hj h₃
  have diff_in_lattice : u - u₀ ∈ X.lattice_from_period_matrix_abelian_variety_classification := proportional_vectors_differ_by_lattice E hΛ hκ hD hC parameter_c_is_nonzero (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 diff_in_lattice
  obtain ⟨e, e₀, he⟩ := action_total_on_pairs.theta_quasi_periodicity_theta_function_lattice_and_modular_properties (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero infinite_place_coefficient_data e₀, fun F F' hF hF' cF => ?_⟩
  rw [h_step_result_2 F F' hF hF' cF, show u = u₀ + replace_form l by rw [el]; abel, he F' hF', mul_assoc]

end matrix_quadratic_forms_2.height_approximation_main
