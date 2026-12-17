import Proofs.periodic_lattice_invariance
import Proofs.lattice_projection_isometry

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def period_annihilator_subgroup {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S,
    (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by
      simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : phase_space_pair (Fin g) → ℂ}

theorem periodic_function_structure.loc_scale (h : periodic_function_structure N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    periodic_function_structure (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.gaussians_is_gaussian
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a =>
    ?_⟩
  · simp only [f₂, bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [gauss_kernel_twist, smul_add, bilinear_smul_left, bilinear_smul_right,
      smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem periodic_function_structure.convolution_of_modular_forms (h : valid_kahler_potential Ω) (hF : periodic_function_structure N Ω q F)
    (hG : periodic_function_structure N Ω q G) (x : phase_space_pair (Fin g)) :
    periodic_function_structure N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : oscillatory_integrand_class Ω q F) : periodic_function_structure 0 Ω q F :=
    ⟨hF, fun l => funext fun a => by simp [gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exponential_factor]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.gaussians_is_gaussian.gauss_kernel_twist h x)).mul (zero (hG.gaussians_is_gaussian.gauss_kernel_twist h (-x)))).gaussians_is_gaussian
      using 2 with a
    simp only [Pi.mul_apply, gauss_kernel_twist, add_comm a]
    rw [mul_mul_mul_comm, ← is_additive_to_multiplicative, bilinear_neg_left]
    simp [complex_exp_zero]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [gauss_kernel_twist, add_assoc]
    rw [mul_mul_mul_comm, ← is_additive_to_multiplicative, bilinear_add_right_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities,
      bilinear_antisymmetric _ (-x), bilinear_neg_left, bilinear_antisymmetric x]
    push_cast
    congr 2
    ring

theorem periodic_function_structure.exists_spectral_decomp (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0)
    (hF : periodic_function_structure N Ω 1 F) (x y : phase_space_pair (Fin g)) :
    ∃ u : phase_space_pair (Fin g) → ℂ, u y ≠ 0 ∧ periodic_function_structure (2 * N) Ω 1 fun a =>
      F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => lift_to_away_den N Ω (-x + (2 : ℝ)⁻¹ • a) b * lift_to_away_den N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using periodic_function_structure.loc_scale (r := 2)
    ((hF.convolution_of_modular_forms h (is_periodic h hN b) x).mul ((is_periodic h hN c).pow 2))
      two_ne_zero

def rational_to_complex_embedding_matrix_quadratic_forms : rational_pair_type (Fin g) →ₗ[ℚ] phase_space_pair (Fin g) where
  toFun := cast_rat_to_real_pair
  map_add' a b := by ext <;> simp [cast_rat_to_real_pair]
  map_smul' t a := by ext <;> simp [cast_rat_to_real_pair, Rat.smul_def]

theorem rational_lift_of_real_linear_map {e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} (h : ∀ l,
    rational_phase_space_point (e (cast_integer_to_real_pair l))) :
    ∃ p : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g), ∀ a,
      cast_rat_to_real_pair (p a) = e (cast_rat_to_real_pair a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ rational_to_complex_embedding_matrix_quadratic_forms) a ∈ LinearMap.range rational_to_complex_embedding_matrix_quadratic_forms := by
    obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists a
    obtain ⟨l, hl⟩ := lattice_membership_via_embedding.1 hm
    obtain ⟨b, hb⟩ := surjectivity_onto_positive_definite (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul,
      Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective rational_to_complex_embedding_matrix_quadratic_forms embedding_injective_gaussian_sum_identities_2).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := rational_to_complex_embedding_matrix_quadratic_forms) (h := embedding_injective_gaussian_sum_identities_2) _⟩

variable {L : AddSubgroup (rational_pair_type (Fin g))}

theorem is_modular_form_condition.negation_preserves_modular_form (h : is_modular_form_condition Ω L q F) : is_modular_form_condition Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a =>
    ?_⟩
  · simp only [f₂, bilinear_form_neg, Prod.fst_neg, complex_map_neg, neg_dotProduct, dotProduct_neg,
      neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _,
      show cast_rat_to_real_pair (-l) = -cast_rat_to_real_pair l from map_neg rational_to_complex_embedding_matrix_quadratic_forms l]
    simp only [gauss_kernel_twist, neg_add, bilinear_neg_left, bilinear_antisymmetric _ (-a),
      ← bilinear_antisymmetric]

namespace abelian_scheme_data

variable {Γ : Subgroup (RingAut ℂ)} {X : abelian_scheme_data g k Γ} {σ : Γ} {a a' : rational_pair_type (Fin g)}

theorem zero_set_equiv_under_action_theta_series_lattice_action_3 (h' : is_modular_form_condition X.Ω X.lattice q F') (c : equivariant_function_pair_matrix_quadratic_forms σ.1
    (X.action σ) F F')
    (e : X.action σ a = a') : F' (cast_rat_to_real_pair a') = 0 ↔ F (cast_rat_to_real_pair a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.exists_equiv_data σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [row_op_closed_property, e, eq_comm] using row_op_closed_property.congruence_divisibility_trans n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (cast_rat_to_real_pair b),
    gauss_kernel_twist, mul_eq_zero, or_iff_right (complex_exp_never_zero _),
    ← show cast_rat_to_real_pair _ = cast_rat_to_real_pair _ + cast_rat_to_real_pair _ from map_add rational_to_complex_embedding_matrix_quadratic_forms _ _,
      add_neg_cancel_left]

variable (X) in
def kernel_subgroup_of_action : AddSubgroup (rational_pair_type (Fin g)) where
  carrier := {a | (a : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def modular_form_annihilator_subgroup : AddSubgroup (rational_pair_type (Fin g)) :=
  period_annihilator_subgroup (S := (· ∘ cast_rat_to_real_pair) '' {F | is_modular_form_condition X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.negation_preserves_modular_form, funext fun a => e ▸ congrArg F (map_neg rational_to_complex_embedding_matrix_quadratic_forms a).symm⟩)
      X.kernel_subgroup_of_action

variable (X q) in
noncomputable def complex_modular_form_annihilator : AddSubgroup (phase_space_pair (Fin g)) :=
  period_annihilator_subgroup (S := {F | is_modular_form_condition X.Ω X.lattice q F}) (fun _ h => h.negation_preserves_modular_form)
    ((X.modular_form_annihilator_subgroup q).map rational_to_complex_embedding_matrix_quadratic_forms.toAddMonoidHom)

theorem embedding_mem_annihilator_iff : cast_rat_to_real_pair a ∈ X.complex_modular_form_annihilator q ↔ a ∈ X.modular_form_annihilator_subgroup q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add rational_to_complex_embedding_matrix_quadratic_forms x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add rational_to_complex_embedding_matrix_quadratic_forms x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem action_preserves_annihilator (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.modular_form_annihilator_subgroup (r ^ 2))
    (e : X.action σ a = a') :
    a' ∈ X.modular_form_annihilator_subgroup (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.module_endomorphism_existence r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : rational_pair_type (Fin g)} (e : X.action σ⁻¹ b' = b) :=
    zero_set_equiv_under_action_theta_series_lattice_action_3 (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' :=
      x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem lattice_function_even_multiple (h : is_modular_form_condition X.Ω X.lattice q F) : periodic_function_structure k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := surjectivity_onto_positive_definite (embedding_satisfies_condition l)
  have e := h.2 _ (X.exponent a (lattice_membership_via_embedding.2 ⟨l, ha⟩))
  rwa [show cast_rat_to_real_pair (k • a) = k • cast_rat_to_real_pair a from map_nsmul rational_to_complex_embedding_matrix_quadratic_forms k a, ha,
    ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end abelian_scheme_data

theorem cut_implies_main_result_matrix_quadratic_forms (cut : main_projection_statement) : computable_special_projection_existence := by
  refine ⟨fun t => tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2, by unfold tower_exponent_bound_matrix_quadratic_forms; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.complex_modular_form_annihilator (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.complex_modular_form_annihilator (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.complex_modular_form_annihilator (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ :=
    cut g (2 * (r * k)) X.Ω H {G | periodic_function_structure _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.symmetric_implies
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.lattice_function_even_multiple hF).loc_scale r₀).exists_spectral_decomp X.symmetric_implies (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show tower_exponent_bound_matrix_quadratic_forms g (2 * (r * k)) ^ 2 ≤
      tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold tower_exponent_bound_matrix_quadratic_forms
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (tower_exponent_bound_matrix_quadratic_forms t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.kernel_subgroup_of_action) : a ∈ X.modular_form_annihilator_subgroup (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.modular_form_annihilator_subgroup (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.modular_form_annihilator_subgroup (r ^ 2)) :
    ∃ l, (c : ℝ) • (cast_rat_to_real_pair a - e (cast_rat_to_real_pair a)) = (k : ℝ) • cast_integer_to_real_pair l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.embedding_mem_annihilator_iff.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, lattice_map_smul_gaussian_sum_identities, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := rational_lift_of_real_linear_map (e := e) fun l => by
    obtain ⟨a, ha⟩ := surjectivity_onto_positive_definite (embedding_satisfies_condition l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (lattice_membership_via_embedding.2 ⟨l, ha⟩)))
    rw [show cast_rat_to_real_pair (k • a) = k • cast_rat_to_real_pair a from map_nsmul rational_to_complex_embedding_matrix_quadratic_forms k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.modular_form_annihilator_subgroup (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := surjectivity_onto_positive_definite (embedding_satisfies_condition l)
    convert X.exponent b (lattice_membership_via_embedding.2 ⟨l, hb⟩) using 1
    refine embedding_injective_gaussian_sum_identities_2 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul rational_to_complex_embedding_matrix_quadratic_forms c _).trans (((congrArg _ (map_sub rational_to_complex_embedding_matrix_quadratic_forms _ _)).trans hl).trans
      (map_nsmul rational_to_complex_embedding_matrix_quadratic_forms k b).symm)
  replace range (a) : p a ∈ X.modular_form_annihilator_subgroup (r ^ 2) := by
    rw [← X.embedding_mem_annihilator_iff, ← mem, hp, ← map_smul]
    exact range _
  have sym_via_eval (a b : rational_pair_type (Fin g)) :
    symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) = rational_symplectic_form a b := by
      simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => embedding_injective_gaussian_sum_identities_2 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_via_eval, ← sym_via_eval, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => analytic_vanishing_implies_zero X.symmetric_implies hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.action_preserves_annihilator r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end matrix_quadratic_forms
