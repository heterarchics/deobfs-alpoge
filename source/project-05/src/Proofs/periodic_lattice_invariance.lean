import Proofs.rational_symplectic_cast

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (rational_pair_type (Fin g))}
    {F F' F'' G G' : phase_space_pair (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {σ τ : Γ} {a a' t t' : rational_pair_type (Fin g)}

def periodic_function_condition (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (rational_pair_type (Fin g))) (q : ℕ)
    (F : phase_space_pair (Fin g) → ℂ) : Prop :=
  oscillatory_integrand_class Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    gauss_kernel_twist q (cast_rat_to_real_pair (N • l)) F = F

theorem is_modular_form_condition.periodicity_implies_invariance (h : is_modular_form_condition Ω L q F) : periodic_function_condition Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem periodic_function_condition.smul (h : periodic_function_condition Ω L q F) (c : ℂ) : periodic_function_condition Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem periodic_function_condition.add (h : periodic_function_condition Ω L q F) (h' : periodic_function_condition Ω L q G) :
    periodic_function_condition Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [gauss_kernel_twist, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem periodic_function_condition.loc_scale (h : periodic_function_condition Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : periodic_function_condition Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ analytic_condition_scaling h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, scaling_identity_matrix_quadratic_forms_4, mul_smul, map_natural_smul, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← map_natural_smul, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (rational_pair_type (Fin g) ⧸ L)}

theorem equivariant_function_pair_matrix_quadratic_forms.both (c : equivariant_function_pair_matrix_quadratic_forms s u F F') (c' : equivariant_function_pair_matrix_quadratic_forms s u G G')
    (a : rational_pair_type (Fin g)) :
    ∃ n ≠ 0, ∀ a', row_op_closed_property u n a a' → s (F (cast_rat_to_real_pair a)) = F' (cast_rat_to_real_pair a') ∧
      s (G (cast_rat_to_real_pair a)) = G' (cast_rat_to_real_pair a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem equivariant_function_pair_matrix_quadratic_forms.add (c : equivariant_function_pair_matrix_quadratic_forms s u F F') (c' : equivariant_function_pair_matrix_quadratic_forms s u G G') :
    equivariant_function_pair_matrix_quadratic_forms s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem equivariant_function_pair_matrix_quadratic_forms.smul (c : equivariant_function_pair_matrix_quadratic_forms s u F F') (z : ℂ) :
    equivariant_function_pair_matrix_quadratic_forms s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem equivariant_function_pair_matrix_quadratic_forms.loc_scale (h : equivariant_function_pair_matrix_quadratic_forms s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    equivariant_function_pair_matrix_quadratic_forms s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [map_natural_smul, map_rational_smul_matrix_quadratic_forms, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.approx_rational_inverse.le_integer_shift c)

end

namespace abelian_scheme_data

theorem equiv_pair_mul_theta_series_lattice_action_3 (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : equivariant_function_pair_matrix_quadratic_forms σ.1
    (X.action σ) G G') :
    equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem theta_periodicity_and_pairing (hN : ∀ l ∈ X.lattice,
    gauss_kernel_twist q (cast_rat_to_real_pair (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      gauss_kernel_twist q (cast_rat_to_real_pair (t + (2 * n * N) • l)) F = gauss_kernel_twist q
      (cast_rat_to_real_pair t) F ∧
      complex_exponential_factor ((q : ℝ) * symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair t) (cast_rat_to_real_pair ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := lattice_pairing_is_integer ht hl
  have e : symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair t) (cast_rat_to_real_pair ((2 * n * N) • l)) = 2 * N * z := by
    rw [bilinear_form_nsmul_left] at hz
    rw [bilinear_form_compatibility_matrix_quadratic_forms, pairing_smul_right_matrix_quadratic_forms_3]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (periodic_mod_two (q * N * z) (by rw [e]; push_cast; ring)).trans complex_exp_zero⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), gaussian_integral_composition, smul_smul,
    mul_comm N, bilinear_antisymmetric, e]
  rw [periodic_mod_two (t := 0) (-(q * N * z)) (by push_cast; ring), complex_exp_zero, one_smul, map_additive_matrix_quadratic_forms]

theorem theta_shift_preserves_modular (h : periodic_function_condition X.Ω X.lattice q F) (t : rational_pair_type (Fin g)) :
    periodic_function_condition X.Ω X.lattice q (gauss_kernel_twist q (cast_rat_to_real_pair t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.subgroup_index_finite_torsion t
  refine ⟨h.1.gauss_kernel_twist X.symmetric_implies _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [gaussian_integral_composition, (abelian_scheme_data.theta_periodicity_and_pairing e ht hl).2, one_smul,
    add_comm, ← map_additive_matrix_quadratic_forms, (abelian_scheme_data.theta_periodicity_and_pairing e ht hl).1]

private theorem equivariant_eval_at_lattice_point (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    gauss_kernel_twist q (cast_rat_to_real_pair (N • l)) F' = F')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : row_op_closed_property (X.action σ) (2 * n * N) a a') :
      σ.1 (F (cast_rat_to_real_pair a)) = F' (cast_rat_to_real_pair a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_equiv_data (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.subgroup_membership_from_norm (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero] using congrFun
    (abelian_scheme_data.theta_periodicity_and_pairing hN (h.relation_preserves_lattice_multiples n₁ ha) hl).1 0

theorem equivariant_eval_at_lattice_point_simplified (h' : is_modular_form_condition X.Ω X.lattice q F') (c : equivariant_function_pair_matrix_quadratic_forms σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : row_op_closed_property (X.action σ) (2 * n) a a') :
      σ.1 (F (cast_rat_to_real_pair a)) = F' (cast_rat_to_real_pair a') :=
  equivariant_eval_at_lattice_point one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem equivariant_theta_shift (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    gauss_kernel_twist q (cast_rat_to_real_pair (N • l)) F' = F')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : row_op_closed_property (X.action σ) (2 * n * N) t t') :
      equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (gauss_kernel_twist q (cast_rat_to_real_pair t) F)
      (gauss_kernel_twist q (cast_rat_to_real_pair t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.subgroup_index_finite_torsion a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_equiv_data (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.subgroup_membership_from_norm (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := divisor_preserves_lattice_membership_matrix_quadratic_forms ha (dvd_mul_left m n)
  have ht' := divisor_preserves_lattice_membership_matrix_quadratic_forms ht (dvd_mul_right n m)
  have p := pairing_invariance_under_action (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).le_integer_shift q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (abelian_scheme_data.theta_periodicity_and_pairing hN (h.relation_preserves_lattice_multiples n₁ ht) hl).1, ← e, gauss_kernel_twist,
    gauss_kernel_twist, map_mul, ← map_additive_matrix_quadratic_forms, ← map_additive_matrix_quadratic_forms,
    equivariant_eval_at_lattice_point N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [bilinear_form_compatibility_matrix_quadratic_forms, bilinear_form_nsmul_left, -nsmul_eq_mul] using Or.inl p

theorem equivariant_theta_shift_simplified (h' : is_modular_form_condition X.Ω X.lattice q F') (c : equivariant_function_pair_matrix_quadratic_forms σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : row_op_closed_property (X.action σ) (2 * n) t t') :
    equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (gauss_kernel_twist q (cast_rat_to_real_pair t) F)
      (gauss_kernel_twist q (cast_rat_to_real_pair t') F') :=
  equivariant_theta_shift one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem equivariant_target_unique_modular (h' : periodic_function_condition X.Ω X.lattice q F')
    (h'' : periodic_function_condition X.Ω X.lattice q F'')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine analytic_vanishing_implies_zero X.symmetric_implies (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.subgroup_index_finite_torsion a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := action_relation_preimage_lattice_preservation (X := X) σ n₁ a'
  simp [← equivariant_eval_at_lattice_point N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← equivariant_eval_at_lattice_point M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem equivariant_target_unique_weak (h' : is_modular_form_condition X.Ω X.lattice q F')
    (h'' : is_modular_form_condition X.Ω X.lattice q F'')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F'') :
      F' = F'' :=
  equivariant_target_unique_modular h'.periodicity_implies_invariance h''.periodicity_implies_invariance c c'

theorem equivariant_transfer_modular (h : is_modular_form_condition X.Ω X.lattice q F)
    (h' : periodic_function_condition X.Ω X.lattice q F')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') : is_modular_form_condition X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := action_relation_preimage_lattice_preservation (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := equivariant_theta_shift N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact equivariant_target_unique_modular (theta_shift_preserves_modular h' l') h' c' c

theorem equivariant_identity (h : is_modular_form_condition X.Ω X.lattice q F) :
    equivariant_function_pair_matrix_quadratic_forms (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.subgroup_index_finite_torsion a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := row_op_closed_property.subgroup_membership_from_norm (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero] using congrFun
    (abelian_scheme_data.theta_periodicity_and_pairing (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem equivariant_composition (h' : is_modular_form_condition X.Ω X.lattice q F')
    (h'' : is_modular_form_condition X.Ω X.lattice q F'')
    (c : equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F') (c' : equivariant_function_pair_matrix_quadratic_forms τ.1 (X.action τ) F' F'') :
    equivariant_function_pair_matrix_quadratic_forms (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.subgroup_index_finite_torsion a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := exists_equiv_data (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← equivariant_eval_at_lattice_point_simplified h'' c' n₀ (h.relation_preserves_lattice_multiples n₁ ha) (e.almost_leq_of_scaled h), ← equivariant_eval_at_lattice_point_simplified h' c n₀ ha h]
  rfl

end abelian_scheme_data

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k q r : ℕ} {F : phase_space_pair (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_scheme_data g k Γ} {σ : Γ}

namespace abelian_scheme_data

variable (X σ q) in
def modular_forms_submodule : Submodule ℂ (phase_space_pair (Fin g) → ℂ) where
  carrier := {F | ∃ F', periodic_function_condition X.Ω X.lattice q F' ∧ equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, is_modular_form_condition.periodicity_implies_invariance (analytic_submodule _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem equivariant_submodule_theta_closed (h : F ∈ X.modular_forms_submodule q σ) (t : rational_pair_type (Fin g)) :
    gauss_kernel_twist q (cast_rat_to_real_pair t) F ∈ X.modular_forms_submodule q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.subgroup_index_finite_torsion t
  obtain ⟨t', m⟩ := exists_equiv_data (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, theta_shift_preserves_modular h t', equivariant_theta_shift N₀ e c n₀ ht m⟩

private theorem scaling_preserves_modular_form_space {s : ℕ} (h : F ∈ X.modular_forms_submodule (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.modular_forms_submodule (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.loc_scale r s₀ (by push_cast; field_simp), c.loc_scale r s₀⟩

theorem eisenstein_series_in_modular_form_space (σ : Γ) (r : ℕ) (t : rational_pair_type (Fin g)) :
    embed_option_sigma X.Ω r t ∈ X.modular_forms_submodule (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := scaling_preserves_modular_form_space ⟨F', h'.periodicity_implies_invariance, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    modular_form_decomposition (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ analytic_condition_scaling h.1 _, fun l hl => by
      rw [e, scaling_identity_matrix_quadratic_forms_4, ← map_natural_smul, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : embed_option_sigma X.Ω (2 * s) (scale_lattice_point_rat b) ∈ X.modular_forms_submodule ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (abelian_scheme_data.equivariant_submodule_theta_closed m _)
  have m₂ := abelian_scheme_data.equivariant_submodule_theta_closed m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - scale_lattice_point_rat b))
  rw [theta_shift_identity_matrix_quadratic_forms_3, Submodule.smul_mem_iff _ (complex_exp_never_zero _), smul_inv_smul_cancel_matrix_quadratic_forms_3 s₁,
    sub_add_cancel] at m₂
  convert scaling_preserves_modular_form_space m₂ s₁ r using 2 with x
  rw [embed_option_sigma, embed_option_sigma, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem image_decomposition_any_s (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : is_modular_form_condition X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', is_modular_form_condition X.Ω X.lattice (r ^ 2) F' ∧ equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := modular_form_decomposition r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.modular_forms_submodule (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (eisenstein_series_in_modular_form_space σ r _)
  exact ⟨F', equivariant_transfer_modular h h' c, c⟩

variable (X) in
theorem module_endomorphism_existence (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (analytic_submodule X.Ω X.lattice (r ^ 2)),
      (∀ σ F, equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : analytic_submodule X.Ω X.lattice (r ^ 2)) : ∃ F' : analytic_submodule X.Ω X.lattice (r ^ 2),
      equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) F.1 F'.1 :=
        (image_decomposition_any_s σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : analytic_submodule X.Ω X.lattice (r ^ 2)) (c : equivariant_function_pair_matrix_quadratic_forms σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (equivariant_target_unique_weak (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (equivariant_identity F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (equivariant_composition (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem eisenstein_series_scaling_factor (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, lattice_integrality_condition X.lattice r t →
      equivariant_function_pair_matrix_quadratic_forms σ.1 (X.action σ) (embed_option_sigma X.Ω r t) (d • embed_option_sigma X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := image_decomposition_any_s σ r₀ hr
    (theta_is_modular_form_even (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [rational_symplectic_form]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := equivariant_theta_shift_simplified (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      smul_inv_smul_cancel_matrix_quadratic_forms_3 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := theta_eigenvalue_implies_proportional X.symmetric_implies r₀ h.1 fun a ha => by
    have c' := move a (divisor_preserves_lattice_membership_matrix_quadratic_forms (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := mem_lattice_iff_pair_exists.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, lattice_pair_to_module, dotProduct]
    rw [theta_shift_with_inner_product X.symmetric_implies ha, show rational_symplectic_form 0 (r • a) = 0 by
      simp [rational_symplectic_form], mul_zero, add_zero, e, integer_power_neg_one] at c'
    rw [e, integer_power_neg_one]
    exact equivariant_target_unique_modular (theta_shift_preserves_modular h.periodicity_implies_invariance a)
      (h.periodicity_implies_invariance.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => theta_nonvanishing_matrix_quadratic_forms_5 X.symmetric_implies r₀ 0 (analytic_vanishing_implies_zero X.symmetric_implies
    (theta_is_modular_form_even (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [rational_symplectic_form]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := exists_equiv_data (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ integer_lattice_subgroup _ :=
      pairing_integer_implies_lattice fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [pairing_antisymm_matrix_quadratic_forms_3, bilinear_form_nsmul_left, Int.cast_neg, ← hz, pairing_smul_right_matrix_quadratic_forms_3, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_3 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair ((r : ℚ)⁻¹ • t))
      (embed_option_sigma X.Ω r 0) = embed_option_sigma X.Ω r t := by
      rw [theta_shift_identity_matrix_quadratic_forms_3, smul_inv_smul_cancel_matrix_quadratic_forms_3 r₀, add_zero, show rational_symplectic_form 0 t = 0 by
        simp [rational_symplectic_form], Rat.cast_zero, complex_exp_zero,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end abelian_scheme_data

end matrix_quadratic_forms

end
