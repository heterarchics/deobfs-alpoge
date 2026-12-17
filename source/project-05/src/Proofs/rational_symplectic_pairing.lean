import Proofs.gauss_sum_theta_transfer
import Proofs.gaussian_dual_basis
import Proofs.periodic_lattice_invariance
import Proofs.block_diagonal_decomposition

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : phase_space_pair (Fin g) →
    ℂ} {a a' l t : rational_pair_type (Fin g)} {n : ℕ}

abbrev quotient_module_matrix_quadratic_forms (g : ℕ) : Type := rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g)

def perm_preserves_agreement_sets (σ : RingAut ℂ) (u : AddMonoid.End (quotient_module_matrix_quadratic_forms g)) (F F' : phase_space_pair (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ integer_lattice_subgroup _ → row_op_closed_property u (2 * n) a a' →
    σ (F (cast_rat_to_real_pair a)) = F' (cast_rat_to_real_pair a')

def pairing_compatibility (σ : RingAut ℂ) (u : AddMonoid.End (quotient_module_matrix_quadratic_forms g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ integer_lattice_subgroup _ → n • b ∈ integer_lattice_subgroup _ →
    row_op_closed_property u (2 * n) a a' → row_op_closed_property u (2 * n) b b' →
    σ (complex_exponential_factor (rational_symplectic_form a b : ℚ)) = complex_exponential_factor (rational_symplectic_form a' b' : ℚ)

theorem row_op_closed_property.torsion_membership_preserved {u : AddMonoid.End (quotient_module_matrix_quadratic_forms g)} {m : ℕ} (h : row_op_closed_property u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ integer_lattice_subgroup _) : n • a' ∈ integer_lattice_subgroup _ := by
  have k : ∀ x : rational_pair_type (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : rational_pair_type (Fin g)) : quotient_module_matrix_quadratic_forms g) =
    (n • x : rational_pair_type (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem exists_torsion_preimage (u : AddMonoid.End (quotient_module_matrix_quadratic_forms g)) (n₀ : n ≠ 0) (a : rational_pair_type (Fin g)) :
    ∃ a', row_op_closed_property u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : rational_pair_type (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [row_op_closed_property, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem real_inner_cast_eq_rational_pairing (a b : rational_pair_type (Fin g)) :
    ((symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) : ℝ) : ℂ) = (rational_symplectic_form a b : ℚ) := by
  simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]

private theorem two_smul_commutes_with_map (a : rational_pair_type (Fin g)) :
    ((2 : ℕ) : ℝ) • cast_rat_to_real_pair a = cast_rat_to_real_pair (2 • a) := by
  ext <;> simp [cast_rat_to_real_pair]

private theorem pairing_smul_bilinear (c d : ℕ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form (c • a) (d • b) = c * d * rational_symplectic_form a b := by
  simp only [rational_symplectic_form, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem even_shift_invariant {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : complex_exponential_factor x = complex_exponential_factor y := by
  rw [h, Rat.cast_add, is_additive_to_multiplicative, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, complex_exp_even_integer, mul_one]

private theorem shift_composition_law_matrix_quadratic_forms (a b : rational_pair_type (Fin g)) (F : phase_space_pair (Fin g) → ℂ) :
    gauss_kernel_twist 1 (cast_rat_to_real_pair a) (gauss_kernel_twist 1 (cast_rat_to_real_pair b) F) = complex_exponential_factor
      (rational_symplectic_form b a : ℚ) • gauss_kernel_twist 1 (cast_rat_to_real_pair (a + b)) F := by
  rw [gaussian_integral_composition, embedding_additive_gaussian_sum_identities, real_inner_cast_eq_rational_pairing,
    Complex.ofReal_one, one_mul]

private theorem shift_double_lattice_trivial (h : is_compatible_with_lattice Ω (integer_lattice_subgroup _) F)
    (hl : l ∈ integer_lattice_subgroup _) : gauss_kernel_twist 1 (cast_rat_to_real_pair (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : gauss_kernel_twist 1 (cast_rat_to_real_pair l) (ε • F) = ε • gauss_kernel_twist 1 (cast_rat_to_real_pair l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : rational_symplectic_form l l = 0 := by linarith [pairing_antisymm_matrix_quadratic_forms_3 l l]
  rw [two_nsmul, ← one_smul ℂ (gauss_kernel_twist _ _ _), ← complex_exp_zero, ← Rat.cast_zero, ← z,
    ← shift_composition_law_matrix_quadratic_forms, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem shift_scaling_identity (sym_implies : valid_kahler_potential Ω) (h : is_compatible_with_lattice Ω
    (integer_lattice_subgroup _) F) (ht : 2 • t ∈ integer_lattice_subgroup _) :
    is_modular_form_condition Ω (integer_lattice_subgroup _) (2 ^ 2) fun x =>
      gauss_kernel_twist 1 (cast_rat_to_real_pair t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.gauss_kernel_twist sym_implies (cast_rat_to_real_pair t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, embed_real_to_complex_gaussian_sum_identities (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • embed_real_to_complex_gaussian_sum_identities y :=
      fun y => funext fun i => by simp [embed_real_to_complex_gaussian_sum_identities]
    have p : shifted_momentum Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • shifted_momentum Ω x := by
      rw [shifted_momentum, shifted_momentum, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := lattice_pair_bilinear_integer ht hl
    have : gauss_kernel_twist 1 (cast_rat_to_real_pair (2 • l)) (gauss_kernel_twist 1 (cast_rat_to_real_pair t) F) =
      gauss_kernel_twist 1 (cast_rat_to_real_pair t) F := by
      conv_rhs => rw [← shift_double_lattice_trivial h hl]
      rw [shift_composition_law_matrix_quadratic_forms, shift_composition_law_matrix_quadratic_forms, add_comm, even_shift_invariant s]
      have a := pairing_smul_bilinear 2 1 t l
      have b := pairing_smul_bilinear 1 2 t l
      rw [one_smul] at a b
      rw [pairing_antisymm_matrix_quadratic_forms_3 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [gauss_kernel_twist, gauss_kernel_twist, gauss_kernel_twist, gauss_kernel_twist, smul_add, two_smul_commutes_with_map]
    congr 2
    rw [← two_smul_commutes_with_map]
    simp only [symplectic_form_gaussian_sum_identities, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem cone_covering_from_tower (U : ℕ → rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)) (hU : ∀ N,
    ∀ l ∈ integer_lattice_subgroup _, U N l ∈ integer_lattice_subgroup _) :
    ∃ u : AddMonoid.End (quotient_module_matrix_quadratic_forms g), ∀ n ≠ 0, ∀ a a', row_op_closed_property u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ integer_lattice_subgroup _, a' = U N a + n • l := by
  let W (N) : quotient_module_matrix_quadratic_forms g →+ quotient_module_matrix_quadratic_forms g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : quotient_module_matrix_quadratic_forms g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (torsion_subgroup_finite_bound (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : rational_pair_type (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem ring_aut_extension_modular (sym_implies : valid_kahler_potential Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, valid_kahler_potential Ω' ∧ pairing_compatibility σ u ∧ ∀ t, 2 • t ∈ integer_lattice_subgroup _ →
    ∃ F', is_modular_form_condition Ω' (integer_lattice_subgroup _) (2 ^ 2) F' ∧ perm_preserves_agreement_sets σ u (embed_option_sigma Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := ring_aut_extension_via_linear_map sym_implies σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := cone_covering_from_tower U keep
  have deep : ∀ a : rational_pair_type (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ integer_lattice_subgroup _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ integer_lattice_subgroup _ → l ∈ integer_lattice_subgroup _ → ∃ z : ℤ,
    rational_symplectic_form ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := lattice_pair_bilinear_integer hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), pairing_smul_bilinear, one_smul, ← one_smul ℕ l, pairing_smul_bilinear,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := lattice_pair_bilinear_integer hl hm
    have w := pairing_smul_bilinear (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine even_shift_invariant (x - y + 2 * n * n * z) ?_
    rw [pairing_antisymm_matrix_quadratic_forms_3] at hy
    simp only [lattice_form_coerces_to_bilinear, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := exists_torsion_preimage u (n := 2 * 2) (by decide) t
  have form := shift_scaling_identity s sec (p.torsion_membership_preserved (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (cast_rat_to_real_pair (U N a))
  rw [gauss_kernel_twist, real_inner_cast_eq_rational_pairing, hy,
    show complex_exponential_factor (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg complex_exponential_factor (by push_cast; ring)).trans (complex_exp_even_integer (4 * y)), one_mul,
      ← embedding_additive_gaussian_sum_identities] at shift
  have move := shift_composition_law_matrix_quadratic_forms (U N t) ((2 * 2) • l) F
  rw [even_shift_invariant (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, complex_exp_zero, one_smul,
    mul_smul,
    shift_double_lattice_trivial sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, embed_option_sigma, two_smul_commutes_with_map, two_smul_commutes_with_map, gauss_kernel_twist, gauss_kernel_twist,
    real_inner_cast_eq_rational_pairing, real_inner_cast_eq_rational_pairing, Complex.ofReal_one, one_mul,
    one_mul,
    ← embedding_additive_gaussian_sum_identities, ← embedding_additive_gaussian_sum_identities, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (quotient_module_matrix_quadratic_forms g)}
    {F G H : phase_space_pair (Fin g) → ℂ}
  {a a' a'' : rational_pair_type (Fin g)}

private theorem row_op_closed_property.right (h : row_op_closed_property (v * u) n a a'') (k : row_op_closed_property u n a a') : row_op_closed_property v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem row_op_closed_property.inverse_symm (h : row_op_closed_property v n a a') (one : u * v = 1) : row_op_closed_property u n a' a :=
  row_op_closed_property.right (one ▸ rfl) h

private theorem perm_preserves_agreement_sets.mul (h : perm_preserves_agreement_sets τ v G H) (k : perm_preserves_agreement_sets σ u F G) :
    perm_preserves_agreement_sets (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := exists_torsion_preimage u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.torsion_membership_preserved (by
    positivity) ha) (p.right q)]

private theorem perm_preserves_agreement_sets.mem_inv_x (h : perm_preserves_agreement_sets σ u F G) (one : u * v = 1) : perm_preserves_agreement_sets σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.torsion_membership_preserved (by positivity) ha) (p.inverse_symm one)]
  exact σ.symm_apply_apply _

private theorem pairing_compatibility.mul (h : pairing_compatibility τ v) (k : pairing_compatibility σ u) :
    pairing_compatibility (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := exists_torsion_preimage u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := exists_torsion_preimage u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.torsion_membership_preserved (by
    positivity) ha)
    (q'.torsion_membership_preserved (by positivity) hb) (p.right q) (p'.right q')]

private theorem pairing_compatibility.mem_inv_x (h : pairing_compatibility σ u) (one : u * v = 1) : pairing_compatibility σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.torsion_membership_preserved (by positivity) ha) (p'.torsion_membership_preserved (by
    positivity) hb) (p.inverse_symm one) (p'.inverse_symm one)]
  exact σ.symm_apply_apply _

theorem pairing_compatibility.unit_is_two_sided_invertible (h : pairing_compatibility σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := lattice_scaling_exists a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := exists_torsion_preimage u m₀ a
    have k : ∀ x : rational_pair_type (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : rational_pair_type (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ integer_lattice_subgroup _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ integer_lattice_subgroup _, rational_symplectic_form a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := exists_torsion_preimage u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        lattice_pair_bilinear_integer mem (one_smul ℕ b' ▸ q.torsion_membership_preserved m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show complex_exponential_factor ((rational_symplectic_form a b : ℚ) + (rational_symplectic_form a b : ℚ)) =
        1 from σ.injective (by
        rw [is_additive_to_multiplicative, map_mul, e, hs, ← is_additive_to_multiplicative, ← two_mul, Rat.cast_intCast,
          complex_exp_even_integer, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [rational_symplectic_form] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [rational_symplectic_form] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have surjective_cover : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := lattice_scaling_exists a
    exact (((torsion_subgroup_finite_bound (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : quotient_module_matrix_quadratic_forms g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, surjective_cover⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem add_to_prod_homomorphism {I : Type} (s : Finset I) (x : I → ℚ) :
    complex_exponential_factor (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, complex_exponential_factor (x i) := by
  simp only [complex_exponential_factor, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem equivariant_solution_cardinality_bound {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (sym_implies : ∀ i, valid_kahler_potential (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (quotient_module_matrix_quadratic_forms g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, pairing_compatibility σ (m σ i))
    {F : I → phase_space_pair (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      is_modular_form_condition (Ω i) (integer_lattice_subgroup _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, is_modular_form_condition (Ω i) (integer_lattice_subgroup _) (2 ^ 2) G ∧
      perm_preserves_agreement_sets σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : abelian_scheme_data h 1 ⊤,
      {y : I → quotient_module_matrix_quadratic_forms g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.greedy_fix.encard := by
  obtain ⟨Q, hQ⟩ := quotient_ring_equiv_pi ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (quotient_module_matrix_quadratic_forms h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => quotient_module_matrix_quadratic_forms g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have sieve_swap_invariance : ∀ {σ n a a'}, row_op_closed_property (A σ) n a a' → ∀ i,
      row_op_closed_property (m σ i) n (slice_pair ε (σ⁻¹ • i) a) (slice_pair ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : rational_pair_type (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ integer_lattice_subgroup (Fin h) → ∀ i,
    n • slice_pair ε i a ∈ integer_lattice_subgroup (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨block_diagonal_submatrix_matrix_quadratic_forms_3 ε Ω, integer_lattice_subgroup _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      block_diag_preserves_property_matrix_quadratic_forms_3 ε sym_implies, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, product_nonzero_matrix_quadratic_forms ε F₀, _,
      product_function_bound ε form, product_function_bound ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := lattice_scaling_exists a
    obtain ⟨k, k₀, hb⟩ := lattice_scaling_exists b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [bilinear_form_decomposition_matrix_quadratic_forms_3 ε, bilinear_form_decomposition_matrix_quadratic_forms_3 ε, add_to_prod_homomorphism, add_to_prod_homomorphism, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (sieve_swap_invariance p i) (sieve_swap_invariance q i)
  · obtain ⟨n, n₀, ha⟩ := lattice_scaling_exists a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (sieve_swap_invariance p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem fixed_points_monotone_in_index_matrix_quadratic_forms_4 : fixed_points_monotone_in_index_matrix_quadratic_forms_3 := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = integer_lattice_subgroup _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : abelian_scheme_data g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u sym_implies pair coord using fun i : RingAut ℂ ⧸ Γ => ring_aut_extension_modular s₀ i.out
  choose v right left using fun i => (pair i).unit_is_two_sided_invertible
  have transport : ∀ i F, is_modular_form_condition Ω₀ (integer_lattice_subgroup _) (2 ^ 2) F →
      ∃ G, is_modular_form_condition (Ω i) (integer_lattice_subgroup _) (2 ^ 2) G ∧ perm_preserves_agreement_sets i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.modular_form_decomposition two_ne_zero even_two hF
    choose G hG carry using fun b : pair_of_fin_functions (Fin g) (2 * 1) =>
      coord i (scale_lattice_point_rat b) (scalar_mul_mem_sublattice two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (analytic_submodule _ _ _).sum_mem fun b _ =>
      (analytic_submodule _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.module_endomorphism_existence two_ne_zero even_two
  have base : is_modular_form_condition Ω₀ (integer_lattice_subgroup _) (2 ^ 2) (embed_option_sigma Ω₀ 2 0) :=
    X.theta_is_modular_form_even even_two fun l _ => ⟨0, by simp [rational_symplectic_form]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := equivariant_solution_cardinality_bound (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) sym_implies (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (pairing_compatibility · _) (split σ i)).mp ((pair i).mul (pairing_compatibility.mul
      (fun _ n₀ _ _ _ _ => X.pairing_invariance_under_action n₀) ((pair _).mem_inv_x (right _)))))
    (fun i z => theta_nonvanishing_matrix_quadratic_forms_5 s₀ two_ne_zero 0 (analytic_vanishing_implies_zero s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := lattice_scaling_exists a
      obtain ⟨a', p⟩ := exists_torsion_preimage (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (perm_preserves_agreement_sets · _ _ _) (split σ i)).mp
      (k.2.mul (perm_preserves_agreement_sets.mul (fun _ n₀ _ _ => X.equivariant_eval_at_lattice_point_simplified (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).mem_inv_x (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end matrix_quadratic_forms

end
