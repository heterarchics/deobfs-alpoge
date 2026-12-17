import Proofs.quasi_periodic_modular_forms

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ}

namespace shimura_data_matrix_quadratic_forms

variable (X σ q) in
def eigenform_submodule_theta_series_lattice_action : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', periodicity_and_invariance X.Ω X.lattice q F' ∧ conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, is_periodic_function_matrix_quadratic_forms.periodicity_implies_invariance (eigenvalue_eigenspace_submodule _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem membership_preserved_under_translation (h : F ∈ X.eigenform_submodule_theta_series_lattice_action q σ) (t : pair_of_rational_vectors (Fin g)) : alg_ev_map q (replace_form t) F ∈ X.eigenform_submodule_theta_series_lattice_action q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.exists_nonscalar_multiple_in_X_lattice t
  obtain ⟨t', m⟩ := exists_equiv_data (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, theta_transform_preserves_class h t', theta_transform_equivariance_with_periodicity N₀ e c n₀ ht m⟩

theorem scaling_preserves_modular_space {s : ℕ} (h : F ∈ X.eigenform_submodule_theta_series_lattice_action (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.eigenform_submodule_theta_series_lattice_action (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.loc_scale r s₀ (by push_cast; field_simp), c.loc_scale r s₀⟩

theorem theta_series_in_modular_space_theta_series_lattice_action (σ : Γ) (r : ℕ) (t : pair_of_rational_vectors (Fin g)) : embed_option_sigma X.Ω r t ∈ X.eigenform_submodule_theta_series_lattice_action (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := scaling_preserves_modular_space ⟨F', h'.periodicity_implies_invariance, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := kernel_span_coefficient_lift (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ growth_bound_scaling h.1 _, fun l hl => by rw [e, operator_scaling_compatibility, ← eval_smul_nat, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : embed_option_sigma X.Ω (2 * s) (scaled_rational_vector_pair b) ∈ X.eigenform_submodule_theta_series_lattice_action ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (membership_preserved_under_translation m _)
  have m₂ := membership_preserved_under_translation m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - scaled_rational_vector_pair b))
  rw [operator_theta_evaluation_formula, Submodule.smul_mem_iff _ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), smul_inv_smul_2 s₁, sub_add_cancel] at m₂
  convert scaling_preserves_modular_space m₂ s₁ r using 2 with x
  rw [embed_option_sigma, embed_option_sigma, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem image_decomposition_any_s (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F) :
    ∃ F', is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F' ∧ conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := kernel_span_coefficient_lift r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.eigenform_submodule_theta_series_lattice_action (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (theta_series_in_modular_space_theta_series_lattice_action σ r _)
  exact ⟨F', equivariant_target_transfer_to h h' c, c⟩

variable (X) in
theorem existence_of_compatible_homomorphism (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)),
      (∀ σ F, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)) : ∃ F' : eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2),
      conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F.1 F'.1 := (image_decomposition_any_s σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : eigenvalue_eigenspace_submodule X.Ω X.lattice (r ^ 2)) (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (equivariant_target_uniqueness_theta_series_lattice_action_3 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (identity_equivariance F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (equivariance_composition (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem theta_series_eigenvalue_existence (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, lattice_rationality_condition X.lattice r t →
      conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (embed_option_sigma X.Ω r t) (d • embed_option_sigma X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := image_decomposition_any_s σ r₀ hr
    (lattice_function_congruence_even (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [alternating_dot_product]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := theta_transform_equivariance_automorphic (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      smul_inv_smul_2 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := eigenfunction_is_theta_scalar X.symm_implies r₀ h.1 fun a ha => by
    have c' := move a (divisor_preserves_lattice_membership_matrix_quadratic_forms (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := mem_lattice_iff_exists_pair.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, pair_to_element_conversion, dotProduct]
    rw [theta_series_scaled_inner_product X.symm_implies ha, show alternating_dot_product 0 (r • a) = 0 by simp [alternating_dot_product], mul_zero, add_zero, e, approximation_hypotheses_valuation_definitions.ex_two_mul_int_eq_one] at c'
    rw [e, approximation_hypotheses_valuation_definitions.ex_two_mul_int_eq_one]
    exact equivariant_target_uniqueness_theta_series_lattice_action_2 (theta_transform_preserves_class h.periodicity_implies_invariance a) (h.periodicity_implies_invariance.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => theta_nonvanishing_matrix_quadratic_forms_2 X.symm_implies r₀ 0 (vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies
    (lattice_function_congruence_even (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [alternating_dot_product]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := exists_equiv_data (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ integer_lattice_vanishing_ideal_cone_geometry _ := lattice_membership_via_pairing fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [pairing_antisymm_matrix_quadratic_forms_2, pairing_smul_left_nat, Int.cast_neg, ← hz, pairing_smul_right_nat, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, smul_inv_smul_2 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : alg_ev_map (r ^ 2 : ℕ) (replace_form ((r : ℚ)⁻¹ • t)) (embed_option_sigma X.Ω r 0) = embed_option_sigma X.Ω r t := by
      rw [operator_theta_evaluation_formula, smul_inv_smul_2 r₀, add_zero, show alternating_dot_product 0 t = 0 by simp [alternating_dot_product], Rat.cast_zero, approximation_hypotheses_valuation_definitions.ex_zero,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [alg_ev_map, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end shimura_data_matrix_quadratic_forms

end matrix_quadratic_forms
