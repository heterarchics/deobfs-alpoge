module
public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K}

namespace geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules

variable (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (y : R →+* A)

private theorem measure_additive_on_divisors (ω ω' : 𝒟.triple_from_pair) :
    μ.eval_variable_type y (ω + ω') = μ.eval_variable_type y ω + μ.eval_variable_type y ω' := by
  ext l; simp [eval_variable_type]

private theorem mu_map_smul (t : R) (ω : 𝒟.triple_from_pair) : μ.eval_variable_type y (t • ω) = y t • μ.eval_variable_type y ω := by
  ext l; simp [eval_variable_type]

private theorem mu_map_finset_sum {κ : Type} (s : Finset κ) (ω : κ → 𝒟.triple_from_pair) :
    μ.eval_variable_type y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.eval_variable_type y (ω i) := by
  ext l; simp [eval_variable_type]

end geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules

private theorem frobenius_congruence_expansion [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_frame_nonvanishing_2 : frobenius_splitting_identities) (hT : matrix_power_module_relation) {f' : σ → B} {W' : B}
    (F' : kaehler_derivation_splitting ℤ f' W') {δ : B → R} {cone_vectors : Fin g → 𝒟.triple_from_pair} {h_param_14 : σ → Fin g → 𝒟.triple_from_pair}
    (hδ : p_derivative_structure p 𝒟.base 1 δ) (hF' : 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F' δ cone_vectors h_param_14) {ε : R} {j : B → R}
    {cone_plus_vector : Fin g → 𝒟.triple_from_pair} (hj : p_derivative_structure p 𝒟.base ε j) (h_frobenius_split : 𝒟.frobenius_splitting_condition p ε j cone_plus_vector) (a : Fin g) :
    ∃ z : 𝒟.degree_submodule n, 𝒟.base W' ^ p • cone_plus_vector a =
      ε • cone_vectors a + ∑ s, j (f' s) • h_param_14 s a + 𝒟.derivation_map_descent_data_morphisms_pole_submodules z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_frobenius_defect_eq⟩ := h_frame_nonvanishing_2 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.Le_refl 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.frobenius_defect p 𝒟.base δ) (F'.frobenius_part_power p 𝒟.base))
    (Option.elim · cone_vectors h_param_14) ε j cone_plus_vector (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_frobenius_split.Le_refl
    (by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, Fintype.sum_option] using
        h_frobenius_defect_eq R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules] at hz
  simpa [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem main_conjunction_implies_char_p_invariance_descent_data_frobenius_lifting_3 : main_conjunction_implies_char_p_invariance_descent_data_frobenius_lifting_2 := by
  intro h_frame_nonvanishing_2 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    chosen_elem cone_vectors ϖ h_param_14 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, valuation_bound_estimate_discriminant_solution_decomposition, -, -, h_frobenius_defect_eq⟩ := h_frame_nonvanishing_2 p B R σ f W F 𝒟.base δ hδ
  have hd := h_frobenius_defect_eq A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.submatrix_deletion y β γ (fun a => t • v a) = t ^ g * μ.submatrix_deletion y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.polynomial_eval_compat, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.polynomial_eval_compat, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := frobenius_congruence_expansion h_frame_nonvanishing_2 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => frobenius_congruence_expansion h_frame_nonvanishing_2 hT F' hδ hF' (valuation_bound_estimate_discriminant_solution_decomposition i) (hF.2 i) a
  have hv₀ := congrArg (μ.eval_variable_type y) hz₀
  have boolean_component_weight := fun i => congrArg (μ.eval_variable_type y) (hz i)
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.measure_additive_on_divisors, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.mu_map_smul, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.mu_map_finset_sum,
    map_pow, zero_smul, zero_add] at hv₀ boolean_component_weight
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.eval_variable_type y (h_param_14 s a) =
      ∑ s, y (F.frobenius_defect p 𝒟.base δ (f' s)) • μ.eval_variable_type y (h_param_14 s a) +
        ∑ i, η (f i) • ∑ s, y (F.frobenius_part_power p 𝒟.base i (f' s)) • μ.eval_variable_type y (h_param_14 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.eval_variable_type y (chosen_elem a) + ∑ s, η (f s) • μ.eval_variable_type y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.eval_variable_type y (cone_vectors a) + ∑ s, η (f' s) • μ.eval_variable_type y (h_param_14 s a)) =
      μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z₀) + ∑ i, η (f i) • μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), boolean_component_weight, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
