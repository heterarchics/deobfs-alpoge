module
public import Proofs.valuation_torsion_annihilation
public import Proofs.galois_valuation_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.master_implication_to
open MvPolynomial valuation_subring_approximation_4

theorem aeval_torsion_membership (S : number_field_setup) (h_smul_collinear : close_integral_pairs) (h_reg_cond : local_ring_condition)
    {O : ValuationSubring S.E}
    (cone_satisfaction : S.nonarchimedean_absolute_value_condition O) {p : ℕ} (hp : p.Prime) (h_selector_def : O.valuation (p : S.E) < 1) (R : integral_retraction_data_structure S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_card_avoidance : fixed_value_set_finite O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (frac_ring_lift : ∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.congruent_mod_lattice_matrix_quadratic_forms_3 O (Polynomial.aeval
        (S.base_tag_true σ) Φ₀ u) 0)
    {A : Set (S.G.pointed_stalk_hom S.E)} (h_nonzero_3 : ∀ x ∈ A, S.base_tag_true σ x ∈ A) (opaque_X_property_from_group_data : ∀ τ ∈ I, ∀ x ∈ A,
        S.base_tag_true τ x - x ∈ R.S₀)
    {x x' : S.G.pointed_stalk_hom S.E} (hx : x ∈ A) (hx' : x' ∈ A) (bound_helper : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.base_tag_true σ) ((R.n * p ^ h_card_avoidance.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := h_smul_collinear S O cone_satisfaction
  set y := Polynomial.aeval (S.base_tag_true σ) Φ₀ (x' - x) with hy
  have hyc : S.congruent_mod_lattice_matrix_quadratic_forms_3 O y 0 := frac_ring_lift _ bound_helper
  have specialization_transfer_preservation_polynomial_evaluation_and_n : IsOfFinAddOrder y := by
    obtain ⟨m, hm, h_convolution_2⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 bound_helper
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, h_convolution_2, map_zero]⟩
  obtain ⟨a, ha⟩ := galois_valuation_integrality_preservation.torsion_element_has_p_power_annihilator S hp h_selector_def (h_reg_cond S O cone_satisfaction).2 hH₁
      ((hH₁ y).2 hyc)
    specialization_transfer_preservation_polynomial_evaluation_and_n.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have a_pow_n_minus_one_bound : ∀ j : ℕ, ∀ t ∈ A, (S.base_tag_true σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_nonzero_3 t ht)
  have homogeneous_component_preserved_under_move : ∀ τ ∈ I, S.base_tag_true τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.pointed_stalk_hom S.E) :=
      R.S₀.comap (S.base_tag_true τ - 1 : Module.End ℤ (S.G.pointed_stalk_hom S.E)).toAddMonoidHom
    have h_mem_iff : ∀ z, z ∈ M ↔ S.base_tag_true τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have y_is_n_smul_x : ∀ i : ℕ, ((S.base_tag_true σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [h_mem_iff, map_sub, map_sub, show ∀ a b : S.G.pointed_stalk_hom S.E, S.base_tag_true τ a - S.base_tag_true τ b - (a - b) =
        (S.base_tag_true τ a - a) - (S.base_tag_true τ b - b) from fun a b => by abel]
      exact sub_mem (opaque_X_property_from_group_data τ hτ _ (a_pow_n_minus_one_bound i _ hx')) (opaque_X_property_from_group_data τ hτ _ (a_pow_n_minus_one_bound i _ hx))
    have boolean_component_weight : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (y_is_n_smul_x i) _
    exact (h_mem_iff _).1 boolean_component_weight
  have h := valuation_torsion_annihilation R hunit p hp h_selector_def I hI h_card_avoidance y a (by rw [hG₀]; trivial)
    (filtration_data_structure_submodule_filtration_floor_decomposition.torsion_element_is_unit_valued R.tofiltration_data_structure_submodule_filtration_floor_decomposition hyc) ha homogeneous_component_preserved_under_move
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end valuation_height_bounds_4.derivation_height_main.master_implication_to
