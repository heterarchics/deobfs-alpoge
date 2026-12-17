import Proofs.fiber_nonvanishing_bounds
import Proofs.divisibility_height_bound_2

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open multivariable_power_series_bounds Filter Topology

private theorem exists_equiv_data {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, congruent_mod_lattice_matrix_quadratic_forms_2 L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → equivalence_transform_data (Fin g)), (∀ s, (δ s).twist_surjectivity) ∧
      ∀ γ : equivalence_transform_data (Fin g), γ.twist_surjectivity → ∃ s, ∀ Ω, symmetric_positive_definite_imaginary Ω → ∀ x, γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 Ω (p x) none = (δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 Ω (p x) none := by
  let Φ (γ : equivalence_transform_data (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_imaginary Ω}) : ℂ := γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 Ω (p x) none
  have fin : (Φ '' {γ | γ.twist_surjectivity}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : connected_decomposition_group_action (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_imaginary Ω}) => q.2 * truncation_submodule Ω.1 (scaled_base_point q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.gamma_eigenvalue_decomposition theta_quasi_periodicity_holds hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω sym_implies x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.twist_surjectivity})).2 x) ⟨Ω, sym_implies⟩).symm

private theorem equivalence_transform_data.perm_preserves_agreement_sets.nonvanishing_scalar_proportionality {γ : equivalence_transform_data (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.perm_preserves_agreement_sets Ω W)
    (hW : symmetric_positive_definite_imaginary W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, gaussian_lattice_product Ω a = c * γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, equivalence_transform_data.phase_weighted_matrix_entry_matrix_quadratic_forms_2, (theta_quasi_periodicity_holds g W hW _).1, mul_assoc]⟩

private theorem equivalence_proportionality_matrix_quadratic_forms {γ δ : equivalence_transform_data (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.perm_preserves_agreement_sets Ω W)
    (hW : symmetric_positive_definite_imaginary W) (h' : δ.perm_preserves_agreement_sets Ω Z) (morphism_evaluation_at_points : symmetric_positive_definite_imaginary Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 W a none = c * δ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 Z a none := by
  obtain ⟨c, hc, e⟩ := h.nonvanishing_scalar_proportionality hW
  obtain ⟨d, hd, e'⟩ := h'.nonvanishing_scalar_proportionality morphism_evaluation_at_points
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem equivalence_transform_data.unit_norm_proportionality (γ : equivalence_transform_data (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : connected_decomposition_group_action (Fin g) M) :
    ∃ (a : connected_decomposition_group_action (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, symmetric_positive_definite_imaginary Ω → γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 Ω (scaled_base_point a) none = η * gaussian_lattice_product Ω (scaled_base_point b) := by
  obtain ⟨a, ha⟩ := γ.congruence_even_map_quotient hM h₂ (base_point_in_lattice hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.unit_eta_phase_factor theta_quasi_periodicity_holds
  exact ⟨a, γ.phase (scaled_base_point a) * η, by rw [norm_mul, γ.phase_norm_one, hη, one_mul], fun Ω sym_implies => by
    rw [equivalence_transform_data.phase_weighted_matrix_entry_matrix_quadratic_forms_2, h Ω sym_implies, (theta_quasi_periodicity_holds g Ω sym_implies _).1, mul_assoc]⟩

private theorem equivalence_transform_data.bounded_evaluation_existence (γ : equivalence_transform_data (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : congruent_mod_lattice_matrix_quadratic_forms_2 L a 0) : ∃ B, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix L ξ)} B fun ξ => γ.phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.gamma_eigenvalue_decomposition theta_quasi_periodicity_holds hL h₂ ha
  refine ⟨_, ((tangent_approximation_property_main g L b none).bounded_mul_const (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem equivalence_transform_data.vanishing_order_existence (γ : equivalence_transform_data (Fin g)) {χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M} (hχ : covering_condition_matrix_quadratic_forms_2 χ) :
    ∃ c, congruent_mod_lattice_matrix_quadratic_forms_2 2 (γ.map (scaled_base_point (χ c))) (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0))) <| (γ.congruence_iff_mapped _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (congruence_zero_iff_lattice.2 ⟨_, rfl⟩).trans (γ.map_zero.action_relation_divisor four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.congruence_iff_mapped _ _ _).2 hc⟩

theorem divisibility_evaluation_relation (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : connected_decomposition_group_action (Fin g) (M * k)) :
    algebraic_dependence_over_set {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | symmetric_positive_definite_imaginary d.1} (fun d a => d.2 * evaluate_quadratic_form M d.1 a)
      fun d => d.2 * evaluate_quadratic_form (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have relative_measure_of_cell_submodule : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : connected_decomposition_group_action (Fin g) M) : congruent_mod_lattice_matrix_quadratic_forms_2 (M * k) (scaled_base_point a) 0 := base_point_in_lattice relative_measure_of_cell_submodule (dvd_mul_right M k) a
  have p₂ (b : connected_decomposition_group_action (Fin g) (M * k)) : congruent_mod_lattice_matrix_quadratic_forms_2 (M * k) (scaled_base_point b) 0 := base_point_in_lattice relative_measure_of_cell_submodule dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := exists_equiv_data (p := Sum.elim scaled_base_point scaled_base_point) relative_measure_of_cell_submodule l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, witt_polynomial_data Ω → imaginary_part_lower_bound_matrix_quadratic_forms (2 / R) Ω := hR ▸ (matrix_set_nonempty g).imaginary_part_bound
  let X : reduction_data_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) (M * k)) S 1 :=
    { domain := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix (M * k) ξ)}
      reduced := {ξ | witt_polynomial_data (scaled_symmetric_matrix (M * k) ξ)}
      null := fun s ξ a => (δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix (M * k) ξ) (scaled_base_point a) none
      form := fun s ξ b => (δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix (M * k) ξ) (scaled_base_point b) none
      size := fun ξ => trace_imaginary (scaled_symmetric_matrix (M * k) ξ)
      isOpen := positive_def_set_is_open
      isPreconnected := positive_def_set_is_preconnected
      h_reduced_subset := fun ξ hξ => witt_polynomial_data.symm_implies hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positive_def_preserved_under_imag_shift hξ ht
      null_bound_property := fun s a => (δ s).bounded_evaluation_existence relative_measure_of_cell_submodule l₂ (p₁ a)
      scaled_bounded := fun s b => (δ s).bounded_evaluation_existence relative_measure_of_cell_submodule l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective relative_measure_of_cell_submodule k₁.1
        obtain ⟨c, hc, e⟩ := equivalence_proportionality_matrix_quadratic_forms h₃ hξ k₃ k₁
        exact ⟨index_map_x, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_scaling_with_height_bound h₁
        obtain ⟨γ, k₃, k₄⟩ := reduction_implies_equivalence_holds g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective relative_measure_of_cell_submodule k₁.symm
        obtain ⟨c, hc, e⟩ := equivalence_proportionality_matrix_quadratic_forms h₃ hξ k₄ k₁.symm_implies
        refine ⟨t, index_map_x, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.symm_implies (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.symm_implies (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) (scaled_symmetric_matrix (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have mollified_bound (a) : ‖(δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [equivalence_transform_data.phase_weighted_matrix_entry_matrix_quadratic_forms_2, norm_mul, (δ s).phase_norm_one, one_mul]
          exact derivation_nilpotence_bounded_matrix_quadratic_forms g R _ mv_poly_ring_weighted_homogeneity_frobenius_approximation hξ _ _
        exact ⟨fun a => mollified_bound _, fun b => mollified_bound _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := witt_polynomial_data.exists_bounded_evaluation hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).unit_norm_proportionality hM h₂ b
        exact ⟨a, by rwa [e _ (witt_polynomial_data.symm_implies hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_3 relative_measure_of_cell_submodule (symm_matrix_set_isCompact g t), fun ξ hξ => hξ.1.symm_implies,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reduced_bound := fun s ξ hξ u v hd => by
        refine sym2_to_matrix_injective relative_measure_of_cell_submodule (witt_polynomial_data.symmetric_perturbation_is_zero hξ hL (operator_symmetry v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).unit_norm_proportionality hM h₂ b
        have eta_pos : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have of_target : ∀ᶠ t : ℂ in 𝓝 0, symmetric_positive_definite_imaginary (scaled_symmetric_matrix (M * k) (ξ + t • v)) :=
          line.eventually (positive_def_set_is_open.mem_nhds (by simpa using witt_polynomial_data.symm_implies hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (witt_polynomial_data.symm_implies hξ), mul_left_comm u, inv_mul_cancel_left₀ eta_pos] at k
        refine k.congr_of_eventuallyEq (of_target.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ eta_pos, ← operator_linearity_matrix_quadratic_forms] }
  by_cases sym_implies : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imaginary Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (sym_implies ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, sym_implies⟩ := sym_implies
  obtain ⟨γ, hγ, -⟩ := reduction_implies_equivalence_holds g Ω Ω sym_implies .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (sym_implies : symmetric_positive_definite_imaginary Ω) : ∃ ξ, symmetric_positive_definite_imaginary (scaled_symmetric_matrix (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, gaussian_lattice_product Ω a = c * (δ s).phase_weighted_matrix_entry_matrix_quadratic_forms_2 (scaled_symmetric_matrix (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω sym_implies
    obtain ⟨ξ, rfl⟩ := sym2_to_matrix_surjective relative_measure_of_cell_submodule hW.1
    exact ⟨ξ, hW, h.nonvanishing_scalar_proportionality hW⟩
  obtain ⟨χ, hχ, chi_zero_eq_y⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ sym_implies
  have decay : X.coeff_bounded_by_q_pow χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).vanishing_order_existence hχ
    refine ⟨c, le_trans (le_of_eq ?_) (witt_polynomial_data.norm_bound_exponential_decay hξ hc)⟩
    change ‖(δ t).phase_weighted_matrix_entry_matrix_quadratic_forms_2 _ _ none‖ = _
    rw [equivalence_transform_data.phase_weighted_matrix_entry_matrix_quadratic_forms_2, norm_mul, (δ t).phase_norm_one, one_mul, (theta_quasi_periodicity_holds g _ (witt_polynomial_data.symm_implies hξ) _).1]
  refine (X.form_degree_k_nonvanishing one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω sym_implies
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ chi_zero_eq_y a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, evaluate_quadratic_form, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, evaluate_quadratic_form, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end matrix_quadratic_forms
