import Proofs.lattice_eigenvalue_theta

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (pair_of_rational_vectors (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ τ : Γ} {a a' t t' : pair_of_rational_vectors (Fin g)}

def periodicity_and_invariance (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (pair_of_rational_vectors (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  structure_differentiable_at_zero Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, sqrt_eight_lambda_eta q (replace_form (N • l)) F = F

theorem is_periodic_function_matrix_quadratic_forms.periodicity_implies_invariance (h : is_periodic_function_matrix_quadratic_forms Ω L q F) : periodicity_and_invariance Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem periodicity_and_invariance.smul (h : periodicity_and_invariance Ω L q F) (c : ℂ) : periodicity_and_invariance Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [sqrt_eight_lambda_eta, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem periodicity_and_invariance.add (h : periodicity_and_invariance Ω L q F) (h' : periodicity_and_invariance Ω L q G) : periodicity_and_invariance Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [sqrt_eight_lambda_eta, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem periodicity_and_invariance.loc_scale (h : periodicity_and_invariance Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : periodicity_and_invariance Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ growth_bound_scaling h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, operator_scaling_compatibility, mul_smul, eval_smul_nat, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← eval_smul_nat, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ L)}

theorem conjugation_compatibility_matrix_quadratic_forms.both (c : conjugation_compatibility_matrix_quadratic_forms s u F F') (c' : conjugation_compatibility_matrix_quadratic_forms s u G G') (a : pair_of_rational_vectors (Fin g)) :
    ∃ n ≠ 0, ∀ a', row_op_closed_property u n a a' → s (F (replace_form a)) = F' (replace_form a') ∧ s (G (replace_form a)) = G' (replace_form a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem conjugation_compatibility_matrix_quadratic_forms.add (c : conjugation_compatibility_matrix_quadratic_forms s u F F') (c' : conjugation_compatibility_matrix_quadratic_forms s u G G') :
    conjugation_compatibility_matrix_quadratic_forms s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem conjugation_compatibility_matrix_quadratic_forms.smul (c : conjugation_compatibility_matrix_quadratic_forms s u F F') (z : ℂ) : conjugation_compatibility_matrix_quadratic_forms s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem conjugation_compatibility_matrix_quadratic_forms.loc_scale (h : conjugation_compatibility_matrix_quadratic_forms s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    conjugation_compatibility_matrix_quadratic_forms s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [eval_smul_nat, eval_smul_rat, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.approx_rational_inverse.approx_nsmul c)

end

namespace shimura_data_matrix_quadratic_forms

theorem equiv_pair_mul_theta_series_lattice_action_2 (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) G G') :
    conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem theta_periodicity_and_symmetry (hN : ∀ l ∈ X.lattice, sqrt_eight_lambda_eta q (replace_form (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : sqrt_eight_lambda_eta q (replace_form (t + (2 * n * N) • l)) F = sqrt_eight_lambda_eta q (replace_form t) F ∧
      ex ((q : ℝ) * sym (replace_form t) (replace_form ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := pairing_is_integer_on_lattice_matrix_quadratic_forms ht hl
  have e : sym (replace_form t) (replace_form ((2 * n * N) • l)) = 2 * N * z := by
    rw [pairing_smul_left_nat] at hz
    rw [sym_via_eval, pairing_smul_right_nat]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (q * N * z) (by rw [e]; push_cast; ring)).trans approximation_hypotheses_valuation_definitions.ex_zero⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), gaussian_shift_composition, smul_smul, mul_comm N, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry, e]
  rw [approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (-(q * N * z)) (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero, one_smul, eval_additive_on_positive_definite_manifold]

theorem theta_transform_preserves_class (h : periodicity_and_invariance X.Ω X.lattice q F) (t : pair_of_rational_vectors (Fin g)) :
    periodicity_and_invariance X.Ω X.lattice q (sqrt_eight_lambda_eta q (replace_form t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.bounded_element_in_closure t
  refine ⟨h.1.sqrt_eight_lambda_eta X.symm_implies _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [gaussian_shift_composition, (theta_periodicity_and_symmetry e ht hl).2, one_smul, add_comm, ← eval_additive_on_positive_definite_manifold, (theta_periodicity_and_symmetry e ht hl).1]

theorem equivariance_from_lattice_invariance (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, sqrt_eight_lambda_eta q (replace_form (N • l)) F' = F')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : row_op_closed_property (X.action σ) (2 * n * N) a a') : σ.1 (F (replace_form a)) = F' (replace_form a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_equiv_data (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.torsion_bound_p_ne_3 (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [sqrt_eight_lambda_eta, sym, approximation_hypotheses_valuation_definitions.ex_zero] using congrFun (theta_periodicity_and_symmetry hN (h.approx_scalar_transfer n₁ ha) hl).1 0

theorem equivariance_from_automorphic (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F') (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : row_op_closed_property (X.action σ) (2 * n) a a') : σ.1 (F (replace_form a)) = F' (replace_form a') :=
  equivariance_from_lattice_invariance one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem theta_transform_equivariance_with_periodicity (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, sqrt_eight_lambda_eta q (replace_form (N • l)) F' = F')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : row_op_closed_property (X.action σ) (2 * n * N) t t') : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (sqrt_eight_lambda_eta q (replace_form t) F) (sqrt_eight_lambda_eta q (replace_form t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.bounded_element_in_closure a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_equiv_data (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.torsion_bound_p_ne_3 (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := divisor_preserves_lattice_membership_matrix_quadratic_forms ha (dvd_mul_left m n)
  have ht' := divisor_preserves_lattice_membership_matrix_quadratic_forms ht (dvd_mul_right n m)
  have p := action_relation_ex_compatibility (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).approx_nsmul q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (theta_periodicity_and_symmetry hN (h.approx_scalar_transfer n₁ ht) hl).1, ← e, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, map_mul, ← eval_additive_on_positive_definite_manifold, ← eval_additive_on_positive_definite_manifold,
    equivariance_from_lattice_invariance N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [sym_via_eval, pairing_smul_left_nat, -nsmul_eq_mul] using Or.inl p

theorem theta_transform_equivariance_automorphic (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F') (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : row_op_closed_property (X.action σ) (2 * n) t t') :
    conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (sqrt_eight_lambda_eta q (replace_form t) F) (sqrt_eight_lambda_eta q (replace_form t') F') :=
  theta_transform_equivariance_with_periodicity one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem equivariant_target_uniqueness_theta_series_lattice_action_2 (h' : periodicity_and_invariance X.Ω X.lattice q F') (h'' : periodicity_and_invariance X.Ω X.lattice q F'')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.bounded_element_in_closure a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := action_relation_lattice_preservation (X := X) σ n₁ a'
  simp [← equivariance_from_lattice_invariance N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← equivariance_from_lattice_invariance M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem equivariant_target_uniqueness_theta_series_lattice_action_3 (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F') (h'' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F'')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F'') : F' = F'' :=
  equivariant_target_uniqueness_theta_series_lattice_action_2 h'.periodicity_implies_invariance h''.periodicity_implies_invariance c c'

theorem equivariant_target_transfer_to (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) (h' : periodicity_and_invariance X.Ω X.lattice q F')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := action_relation_lattice_preservation (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := theta_transform_equivariance_with_periodicity N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact equivariant_target_uniqueness_theta_series_lattice_action_2 (theta_transform_preserves_class h' l') h' c' c

theorem identity_equivariance (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) : conjugation_compatibility_matrix_quadratic_forms (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.bounded_element_in_closure a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := row_op_closed_property.torsion_bound_p_ne_3 (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [sqrt_eight_lambda_eta, sym, approximation_hypotheses_valuation_definitions.ex_zero] using congrFun (theta_periodicity_and_symmetry (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem equivariance_composition (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F') (h'' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F'')
    (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : conjugation_compatibility_matrix_quadratic_forms τ.1 (X.action τ) F' F'') :
    conjugation_compatibility_matrix_quadratic_forms (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.bounded_element_in_closure a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := exists_equiv_data (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← equivariance_from_automorphic h'' c' n₀ (h.approx_scalar_transfer n₁ ha) (e.val_mul_cancel h), ← equivariance_from_automorphic h' c n₀ ha h]
  rfl

end shimura_data_matrix_quadratic_forms

end matrix_quadratic_forms_2
