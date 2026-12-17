import Proofs.lattice_dual_pairing
import Proofs.periodic_quadratic_forms
import Proofs.schmidt_evertse_height_bound

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (rational_pair_type (Fin g))} {a a' a'' b b' l t : rational_pair_type (Fin g)}

theorem map_additive_matrix_quadratic_forms (a b : rational_pair_type (Fin g)) :
    cast_rat_to_real_pair (a + b) = cast_rat_to_real_pair a + cast_rat_to_real_pair b := by ext <;> simp [cast_rat_to_real_pair]

theorem map_preserves_zero_matrix_quadratic_forms : cast_rat_to_real_pair (0 : rational_pair_type (Fin g)) = 0 := by ext <;> simp [cast_rat_to_real_pair]

theorem map_rational_smul_matrix_quadratic_forms (c : ℚ) (a : rational_pair_type (Fin g)) :
    cast_rat_to_real_pair (c • a) = (c : ℝ) • cast_rat_to_real_pair a := by ext <;> simp [cast_rat_to_real_pair]

theorem map_natural_smul (c : ℕ) (a : rational_pair_type (Fin g)) :
    cast_rat_to_real_pair (c • a) = (c : ℝ) • cast_rat_to_real_pair a := by ext <;> simp [cast_rat_to_real_pair]

theorem map_compatible_with_embedding (b : pair_of_fin_functions (Fin g) m) :
    cast_rat_to_real_pair (scale_lattice_point_rat b) = scale_lattice_point b := by
      ext <;> simp [cast_rat_to_real_pair, scale_lattice_point_rat, scale_lattice_point]

theorem bilinear_form_compatibility_matrix_quadratic_forms (a b : rational_pair_type (Fin g)) :
    symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) = rational_symplectic_form a b := by
      simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]

private theorem bilinear_form_add_left_matrix_quadratic_forms (a a' b : rational_pair_type (Fin g)) :
    rational_symplectic_form (a + a') b = rational_symplectic_form a b + rational_symplectic_form a' b := by
      simp [rational_symplectic_form]; ring

private theorem bilinear_form_add_right_matrix_quadratic_forms (a b b' : rational_pair_type (Fin g)) :
    rational_symplectic_form a (b + b') = rational_symplectic_form a b + rational_symplectic_form a b' := by
      simp [rational_symplectic_form]; ring

private theorem bilinear_form_smul_left_matrix_quadratic_forms (c : ℚ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form (c • a) b = c * rational_symplectic_form a b := by simp [rational_symplectic_form]; ring

private theorem bilinear_form_smul_right_matrix_quadratic_forms (c : ℚ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form a (c • b) = c * rational_symplectic_form a b := by simp [rational_symplectic_form]; ring

theorem bilinear_form_nsmul_left (c : ℕ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form (c • a) b = c * rational_symplectic_form a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_left_matrix_quadratic_forms]

theorem pairing_smul_right_matrix_quadratic_forms_3 (c : ℕ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form a (c • b) = c * rational_symplectic_form a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_right_matrix_quadratic_forms]

theorem pairing_antisymm_matrix_quadratic_forms_3 (a b : rational_pair_type (Fin g)) : rational_symplectic_form a b = -rational_symplectic_form b a := by
  simp [rational_symplectic_form, dotProduct_comm]

theorem smul_inv_smul_cancel_matrix_quadratic_forms_3 (n₀ : n ≠ 0) (a : rational_pair_type (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def lattice_pair_to_module (l : (Fin g → ℤ) × (Fin g → ℤ)) : rational_pair_type (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem projection_roundtrip (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    cast_rat_to_real_pair (lattice_pair_to_module l) = cast_integer_to_real_pair l := by
  ext <;> simp [cast_rat_to_real_pair, cast_integer_to_real_pair, lattice_pair_to_module]

theorem mem_lattice_iff_pair_exists : a ∈ integer_lattice_subgroup (Fin g) ↔ ∃ l, a = lattice_pair_to_module l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [lattice_pair_to_module, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [lattice_pair_to_module]⟩, fun i _ => ⟨l.2 i, by simp [lattice_pair_to_module]⟩⟩

theorem lattice_pair_mem_lattice (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    lattice_pair_to_module l ∈ integer_lattice_subgroup (Fin g) :=
  mem_lattice_iff_pair_exists.2 ⟨l, rfl⟩

theorem projection_injective : Function.Injective (cast_rat_to_real_pair : rational_pair_type (Fin g) → phase_space_pair (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem lattice_pairing_is_integer (ha : a ∈ integer_lattice_subgroup (Fin g)) (hb : b ∈ integer_lattice_subgroup (Fin g)) :
    ∃ z : ℤ, rational_symplectic_form a b = z := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_pair_exists.1 ha
  obtain ⟨l', rfl⟩ := mem_lattice_iff_pair_exists.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [rational_symplectic_form, lattice_pair_to_module, dotProduct]⟩

theorem pairing_integer_implies_lattice (h : ∀ l ∈ integer_lattice_subgroup (Fin g), ∃ z : ℤ, rational_symplectic_form l a = z) :
    a ∈ integer_lattice_subgroup (Fin g) := by
  obtain ⟨l, e⟩ :=
    integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 (x := cast_rat_to_real_pair a) fun l =>
    (h _ (lattice_pair_mem_lattice l)).imp fun z hz => by
    rw [← projection_roundtrip, bilinear_form_compatibility_matrix_quadratic_forms, hz, Rat.cast_intCast]
  exact mem_lattice_iff_pair_exists.2 ⟨l, projection_injective (by rw [e, projection_roundtrip])⟩

theorem integral_element_has_preimage {x : phase_space_pair (Fin g)} (h : rational_phase_space_point x) :
    ∃ a, cast_rat_to_real_pair a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • lattice_pair_to_module l, by
    rw [map_rational_smul_matrix_quadratic_forms, projection_roundtrip, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_3 (a : rational_pair_type (Fin g)) :
    ∃ n ≠ 0, n • a ∈ integer_lattice_subgroup (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem divisor_preserves_lattice_membership_matrix_quadratic_forms (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace row_op_closed_property

variable {u v : AddMonoid.End (rational_pair_type (Fin g) ⧸ L)}

theorem add (h : row_op_closed_property u n a a') (h' : row_op_closed_property u n b b') : row_op_closed_property u n (a + b) (a' + b') := by
  rw [row_op_closed_property, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem le_integer_shift (h : row_op_closed_property u n a a') (c : ℕ) : row_op_closed_property u n (c • a) (c • a') := by
  rw [row_op_closed_property, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem approx_rational_inverse (h : row_op_closed_property u (n * m) a a') : row_op_closed_property u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [row_op_closed_property, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : row_op_closed_property u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : row_op_closed_property u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [smul_inv_smul_cancel_matrix_quadratic_forms_3 (right_ne_zero_of_mul n₀)] using h.approx_rational_inverse.le_integer_shift c

theorem subgroup_membership_from_norm (h : row_op_closed_property u n a a') (h' : row_op_closed_property u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, smul_inv_smul_cancel_matrix_quadratic_forms_3 n₀, smul_inv_smul_cancel_matrix_quadratic_forms_3 n₀, add_neg_cancel_left]⟩

theorem relation_preserves_lattice_multiples (h : row_op_closed_property u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).le_integer_shift m
  rw [row_op_closed_property, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem almost_leq_of_scaled (h : row_op_closed_property (v * u) n a a'') (h' : row_op_closed_property u n a a') : row_op_closed_property v n a' a'' := by
  rw [row_op_closed_property, ← h', ← h]
  rfl

end row_op_closed_property

namespace abelian_scheme_data

variable {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {σ : Γ}

variable (X) in
theorem subgroup_index_finite_torsion (a : rational_pair_type (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_3 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem lattice_pairing_is_integer (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, rational_symplectic_form a b = z :=
  matrix_quadratic_forms.lattice_pairing_is_integer (X.le ha) (X.le hb)

theorem exists_equiv_data (σ : Γ) (n₀ : n ≠ 0) (a : rational_pair_type (Fin g)) :
    ∃ a', row_op_closed_property (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : rational_pair_type (Fin g)))
  exact ⟨n • y, by rw [row_op_closed_property, smul_comm, smul_inv_smul_cancel_matrix_quadratic_forms_3 n₀, hy]⟩

theorem row_op_closed_property.congruence_divisibility_trans {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : row_op_closed_property (X.action σ) n a a') :
    row_op_closed_property (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem action_relation_inverse_symmetry (h : row_op_closed_property (X.action σ) n a a') : row_op_closed_property (X.action σ⁻¹) n a' a :=
  row_op_closed_property.almost_leq_of_scaled (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem action_relation_preimage_lattice_preservation (σ : Γ) (n₀ : n ≠ 0) (a' : rational_pair_type (Fin g)) :
    ∃ a, row_op_closed_property (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (exists_equiv_data σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using action_relation_inverse_symmetry h, fun _ => h.relation_preserves_lattice_multiples n₀⟩

theorem pairing_invariance_under_action {b b' : rational_pair_type (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : row_op_closed_property (X.action σ) (2 * n) a a') (h' : row_op_closed_property (X.action σ) (2 * n) b b') :
    σ.1 (complex_exponential_factor (rational_symplectic_form a b : ℚ)) = complex_exponential_factor (rational_symplectic_form a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_equiv_data (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := exists_equiv_data (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.subgroup_membership_from_norm (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.subgroup_membership_from_norm (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := lattice_pairing_is_integer (h.relation_preserves_lattice_multiples n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := lattice_pairing_is_integer hl (h'.relation_preserves_lattice_multiples n₁ hb)
  obtain ⟨z₃, h₃⟩ := lattice_pairing_is_integer hl hl'
  refine periodic_mod_two (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [bilinear_form_nsmul_left] at h₁
  rw [pairing_smul_right_matrix_quadratic_forms_3] at h₂
  simp only [bilinear_form_add_left_matrix_quadratic_forms, bilinear_form_add_right_matrix_quadratic_forms, bilinear_form_nsmul_left, pairing_smul_right_matrix_quadratic_forms_3, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end abelian_scheme_data

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (rational_pair_type (Fin g))}
    {F F' F'' G G' : phase_space_pair (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {σ τ : Γ} {a a' t t' : rational_pair_type (Fin g)}

def lattice_integrality_condition (L : AddSubgroup (rational_pair_type (Fin g))) (q : ℕ) (t : rational_pair_type (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * rational_symplectic_form t l = z

def analytic_submodule (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (rational_pair_type (Fin g))) (q : ℕ) :
    Submodule ℂ (phase_space_pair (Fin g) → ℂ) where
  carrier := {F | is_modular_form_condition Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem is_modular_form_condition.mul (h : is_modular_form_condition Ω L q F) (h' : is_modular_form_condition Ω L q' G) :
    is_modular_form_condition Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, is_additive_to_multiplicative]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [gauss_kernel_twist, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, is_additive_to_multiplicative]
    ring

theorem is_modular_form_condition.torsion_theta_value (sym_implies : valid_kahler_potential Ω) (h : is_modular_form_condition Ω L q F)
    (ht : lattice_integrality_condition L q t) :
    is_modular_form_condition Ω L q (gauss_kernel_twist q (cast_rat_to_real_pair t) F) := by
  refine ⟨h.1.gauss_kernel_twist sym_implies _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [gaussian_integral_composition, gaussian_integral_composition, add_comm,
    bilinear_form_compatibility_matrix_quadratic_forms, bilinear_form_compatibility_matrix_quadratic_forms, pairing_antisymm_matrix_quadratic_forms_3 l]
  refine congrArg (· • _) (periodic_mod_two z ?_)
  have : (q : ℂ) * (rational_symplectic_form t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem analytic_vanishing_implies_zero (h_valid_potential : valid_kahler_potential Ω) {c : ℝ} (h : oscillatory_integrand_class Ω c F)
    (z : ∀ a, F (cast_rat_to_real_pair a) = 0) : F = 0 := by
  exact h.gaussian_integral_continuous.ext_on dense_nonvanishing_set continuous_zero fun x hx =>
    (integral_element_has_preimage hx).elim fun a e => e ▸ z a

theorem theta_nonvanishing_matrix_quadratic_forms_5 (sym_implies : valid_kahler_potential Ω) (r₀ : r ≠ 0) (t : rational_pair_type (Fin g)) :
    embed_option_sigma Ω r t ≠ 0 := by
  refine fun e => sym_implies.theta_nonzero_gaussian_sum_identities (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - cast_rat_to_real_pair t))
  rw [embed_option_sigma, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), gauss_kernel_twist, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (complex_exp_never_zero _)

theorem analytic_condition_scaling {c : ℝ} (h : oscillatory_integrand_class Ω c F) (s : ℝ) :
    oscillatory_integrand_class Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : embed_real_to_complex_gaussian_sum_identities (s • v) = (s : ℂ) • embed_real_to_complex_gaussian_sum_identities v :=
    funext fun i => by simp [embed_real_to_complex_gaussian_sum_identities]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : shifted_momentum Ω (s • x) = (s : ℂ) • shifted_momentum Ω x := by
    simp only [shifted_momentum, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem scaling_identity_matrix_quadratic_forms_4 (c s : ℝ) (b : phase_space_pair (Fin g)) (F : phase_space_pair (Fin g) → ℂ) :
    (gauss_kernel_twist (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      gauss_kernel_twist c (s • b) F (s • x) := by
  funext x
  rw [gauss_kernel_twist, gauss_kernel_twist, smul_add, bilinear_smul_left, bilinear_smul_right]
  congr 2
  push_cast
  ring

private theorem integer_scaling_identity (a : rational_pair_type (Fin g)) (G : phase_space_pair (Fin g) → ℂ) :
    (gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair a) fun x => G ((r : ℝ) • x)) = fun x =>
      gauss_kernel_twist 1 (cast_rat_to_real_pair (r • a)) G ((r : ℝ) • x) := by
  rw [map_natural_smul, ← scaling_identity_matrix_quadratic_forms_4, mul_one, Nat.cast_pow]

private theorem analytic_factorization_through_scaling (r₀ : r ≠ 0) (h : oscillatory_integrand_class Ω (r ^ 2 : ℕ) F) :
    ∃ G, oscillatory_integrand_class Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using analytic_condition_scaling h (r : ℝ)⁻¹

private theorem eq_of_eq_on_smul_nonzero (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem theta_shift_identity_matrix_quadratic_forms_3 (a t : rational_pair_type (Fin g)) :
    gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair a) (embed_option_sigma Ω r t) =
    complex_exponential_factor (rational_symplectic_form t (r • a) : ℚ) • embed_option_sigma Ω r (r • a + t) := by
  refine (integer_scaling_identity a _).trans (funext fun x => ?_)
  simp [gaussian_integral_composition, bilinear_form_compatibility_matrix_quadratic_forms, embed_option_sigma, map_additive_matrix_quadratic_forms]

theorem theta_eigenvalue_implies_proportional (sym_implies : valid_kahler_potential Ω) (r₀ : r ≠ 0) (h : oscillatory_integrand_class Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ integer_lattice_subgroup _ →
    gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair a) F = complex_exponential_factor ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • embed_option_sigma Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := analytic_factorization_through_scaling r₀ h
  refine (sym_implies.theta_one_span_characterization hG fun l => eq_of_eq_on_smul_nonzero r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, embed_option_sigma, gauss_kernel_twist, map_preserves_zero_matrix_quadratic_forms, symplectic_form_gaussian_sum_identities, complex_exponential_factor]
  have := e ((r : ℚ)⁻¹ • lattice_pair_to_module l) ((smul_inv_smul_cancel_matrix_quadratic_forms_3 r₀ _).symm ▸ lattice_pair_mem_lattice l)
  rw [integer_scaling_identity, smul_inv_smul_cancel_matrix_quadratic_forms_3 r₀, projection_roundtrip] at this
  rw [this, ← integer_power_neg_one]
  exact congrArg (complex_exponential_factor · • _) (by simp [lattice_pair_to_module, dotProduct])

theorem theta_shift_with_inner_product (sym_implies : valid_kahler_potential Ω) (ha : r • a ∈ integer_lattice_subgroup _)
    (t : rational_pair_type (Fin g)) : gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair a) (embed_option_sigma Ω r t) =
    complex_exponential_factor ((r • a).1 ⬝ᵥ (r • a).2 + 2 * rational_symplectic_form t (r • a) : ℚ) • embed_option_sigma Ω r t := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_pair_exists.1 ha
  have := gaussian_integral_composition 1 (cast_rat_to_real_pair t) (cast_rat_to_real_pair (lattice_pair_to_module l))
    (gauss_sum_shifted Ω)
  rw [projection_roundtrip, sym_implies.theta_shift_sign, ← projection_roundtrip,
    translation_smul_compat, ← integer_power_neg_one, add_comm, ← map_additive_matrix_quadratic_forms,
    bilinear_form_compatibility_matrix_quadratic_forms, pairing_antisymm_matrix_quadratic_forms_3] at this
  rw [theta_shift_identity_matrix_quadratic_forms_3, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, embed_option_sigma] at e ⊢
  rw [Rat.cast_add, is_additive_to_multiplicative, show (((lattice_pair_to_module l).1 ⬝ᵥ (lattice_pair_to_module l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [lattice_pair_to_module, dotProduct], mul_right_comm, e, mul_right_comm, ← is_additive_to_multiplicative]
  congr 2
  push_cast
  ring

private theorem theta_shift_even_r (sym_implies : valid_kahler_potential Ω) (hr : Even r)
    (ha : a ∈ integer_lattice_subgroup _) (t : rational_pair_type (Fin g)) :
    gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair a) (embed_option_sigma Ω r t) = complex_exponential_factor
      ((2 * (r * rational_symplectic_form t a : ℚ) : ℝ) : ℂ) • embed_option_sigma Ω r t := by
  rw [theta_shift_with_inner_product sym_implies (nsmul_mem ha r), pairing_smul_right_matrix_quadratic_forms_3]
  obtain ⟨l, rfl⟩ := mem_lattice_iff_pair_exists.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (periodic_mod_two (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((lattice_pair_to_module l).1 ⬝ᵥ (lattice_pair_to_module l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [lattice_pair_to_module, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace abelian_scheme_data

theorem theta_is_modular_form_even (hr : Even r) (ht : lattice_integrality_condition X.lattice r t) :
    is_modular_form_condition X.Ω X.lattice (r ^ 2) (embed_option_sigma X.Ω r t) := by
  have := analytic_condition_scaling (X.symmetric_implies.theta_analytic_one.gauss_kernel_twist X.symmetric_implies
    (cast_rat_to_real_pair t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [theta_shift_even_r X.symmetric_implies hr (X.le hl), hz, periodic_mod_two (t := 0) z (by simp)]
  simp [complex_exponential_factor]

private theorem fourier_coeff_of_modular_form (r₀ : r ≠ 0) (h : is_modular_form_condition X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    gauss_kernel_twist 1 (((r * k : ℕ) : ℝ) • cast_integer_to_real_pair l) G = G := eq_of_eq_on_smul_nonzero r₀ (by
  rw [← h.2 _ (X.exponent _ (lattice_pair_mem_lattice l)), integer_scaling_identity, smul_smul, map_natural_smul,
    projection_roundtrip])

theorem modular_form_decomposition (r₀ : r ≠ 0) (hr : Even r) (h : is_modular_form_condition X.Ω X.lattice (r ^ 2) F) :
    ∃ c : pair_of_fin_functions (Fin g) (r * k) → ℂ, (∀ b, ¬ lattice_integrality_condition X.lattice r (scale_lattice_point_rat b) →
      c b = 0) ∧
      F = ∑ b, c b • embed_option_sigma X.Ω r (scale_lattice_point_rat b) ∧ ∀ b,
        ∃ u : pair_of_fin_functions (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        embed_option_sigma X.Ω r (scale_lattice_point_rat b) = ∑ l,
          complex_exponential_factor (u l) • gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair (k • scale_lattice_point_rat l)) F := by
  obtain ⟨G, hG, rfl⟩ := analytic_factorization_through_scaling r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using twisted_sum_is_scalar_times_transformed X.symmetric_implies (hr.mul_right k) hG (fourier_coeff_of_modular_form r₀ h)
  have card : Fintype.card (pair_of_fin_functions (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : pair_of_fin_functions (Fin g) (r * k)) :
    r • k • scale_lattice_point_rat l = lattice_pair_to_module (pair_nat_to_int_cast l) := projection_injective (by
    rw [smul_smul, map_natural_smul, map_compatible_with_embedding,
      canonical_rep_formula, smul_inv_smul₀ (NeZero.ne _), projection_roundtrip])
  have part (b) :
    ∃ u : pair_of_fin_functions (Fin g) (r * k) → ℚ, c b • embed_option_sigma X.Ω r (scale_lattice_point_rat b) =
      ∑ l, complex_exponential_factor (u l) • gauss_kernel_twist (r ^ 2 : ℕ) (cast_rat_to_real_pair (k • scale_lattice_point_rat l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * rational_symplectic_form (scale_lattice_point_rat b) (lattice_pair_to_module (pair_nat_to_int_cast l)) +
      ((pair_nat_to_int_cast l).1 ⬝ᵥ (pair_nat_to_int_cast l).2 : ℤ), funext fun x =>
      (map_compatible_with_embedding b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [twisted_sum_over_cosets, twisted_translation_def, integer_scaling_identity, vector, ← projection_roundtrip,
      ← map_compatible_with_embedding, bilinear_form_compatibility_matrix_quadratic_forms, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, is_additive_to_multiplicative, Rat.cast_intCast, integer_power_neg_one, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : embed_option_sigma X.Ω r (scale_lattice_point_rat b) ∈ analytic_submodule X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.torsion_theta_value X.symmetric_implies fun y hy => by
        obtain ⟨z, hz⟩ := matrix_quadratic_forms.lattice_pairing_is_integer (lattice_pair_mem_lattice (pair_nat_to_int_cast a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, bilinear_form_nsmul_left r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      unit_character_implies_integer (smul_left_injective ℂ (theta_nonvanishing_matrix_quadratic_forms_5 X.symmetric_implies r₀
      (scale_lattice_point_rat b))
      (((theta_shift_even_r X.symmetric_implies hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (sum_twisted_cosets_equals_cardinality (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embed_option_sigma,
      map_compatible_with_embedding, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem vanishing_modular_form_theta_galois_modular (r₀ : r ≠ 0) (hr : Even r) (h : is_modular_form_condition X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (cast_rat_to_real_pair a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := analytic_factorization_through_scaling r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      periodic_function_structure.nonzero_at_lattice_point_divisibility (k := 1) ⟨by simpa using hG, by simpa using fourier_coeff_of_modular_form r₀ h⟩
      X.symmetric_implies (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • lattice_pair_to_module l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_3 r₀, smul_inv_smul_cancel_matrix_quadratic_forms_3 m₀]
      exact X.exponent _ (lattice_pair_mem_lattice l))
    beta_reduce at this
    rw [← map_natural_smul, smul_inv_smul_cancel_matrix_quadratic_forms_3 r₀, map_rational_smul_matrix_quadratic_forms, projection_roundtrip, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end abelian_scheme_data

end matrix_quadratic_forms

end
