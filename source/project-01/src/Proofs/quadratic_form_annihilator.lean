import Proofs.theta_series_modular_space
import Proofs.spectral_lattice_embedding
import Proofs.integral_lattice_valuation

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry Matrix

def annihilator_subgroup_matrix_quadratic_forms {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S, (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : V (Fin g) → ℂ}

theorem periodic_eigenform_structure.loc_scale (h : periodic_eigenform_structure N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    periodic_eigenform_structure (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.c_prime_is_valid
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [sqrt_eight_lambda_eta, smul_add, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem periodic_eigenform_structure.product_predicate (h : symmetric_positive_definite_imaginary Ω) (hF : periodic_eigenform_structure N Ω q F) (hG : periodic_eigenform_structure N Ω q G) (x : V (Fin g)) :
    periodic_eigenform_structure N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : structure_differentiable_at_zero Ω q F) : periodic_eigenform_structure 0 Ω q F := ⟨hF, fun l => funext fun a => by simp [sqrt_eight_lambda_eta, sym, ex]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.c_prime_is_valid.sqrt_eight_lambda_eta h x)).mul (zero (hG.c_prime_is_valid.sqrt_eight_lambda_eta h (-x)))).c_prime_is_valid using 2 with a
    simp only [Pi.mul_apply, sqrt_eight_lambda_eta, add_comm a]
    rw [mul_mul_mul_comm, ← ex_additive_law, sym_neg_left]
    simp [ex_zero]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [sqrt_eight_lambda_eta, add_assoc]
    rw [mul_mul_mul_comm, ← ex_additive_law, sym_add_right_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_antisymmetric_theta_exponential_symmetry _ (-x), sym_neg_left, sym_antisymmetric_theta_exponential_symmetry x]
    push_cast
    congr 2
    ring

theorem periodic_eigenform_structure.existence_delta_D_K (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : periodic_eigenform_structure N Ω 1 F) (x y : V (Fin g)) :
    ∃ u : V (Fin g) → ℂ, u y ≠ 0 ∧ periodic_eigenform_structure (2 * N) Ω 1 fun a => F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => evaluation_2 N Ω (-x + (2 : ℝ)⁻¹ • a) b * evaluation_2 N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using periodic_eigenform_structure.loc_scale (r := 2)
    ((hF.product_predicate h (theta_weighted_homogeneous h hN b) x).mul ((theta_weighted_homogeneous h hN c).pow 2)) two_ne_zero

def rational_to_vector_embedding_matrix_quadratic_forms : pair_of_rational_vectors (Fin g) →ₗ[ℚ] V (Fin g) where
  toFun := replace_form
  map_add' a b := by ext <;> simp [replace_form]
  map_smul' t a := by ext <;> simp [replace_form, Rat.smul_def]

theorem rational_linear_lift {e : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l, IsRat (e (lattice_span l))) :
    ∃ p : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g), ∀ a, replace_form (p a) = e (replace_form a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ rational_to_vector_embedding_matrix_quadratic_forms) a ∈ LinearMap.range rational_to_vector_embedding_matrix_quadratic_forms := by
    obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨l, hl⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 hm
    obtain ⟨b, hb⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective rational_to_vector_embedding_matrix_quadratic_forms integral_lattice_valuation.injective_integral_lattice_valuation).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := rational_to_vector_embedding_matrix_quadratic_forms) (h := integral_lattice_valuation.injective_integral_lattice_valuation) _⟩

variable {L : AddSubgroup (pair_of_rational_vectors (Fin g))}

theorem is_periodic_function_matrix_quadratic_forms.negation_predicate_preservation (h : is_periodic_function_matrix_quadratic_forms Ω L q F) : is_periodic_function_matrix_quadratic_forms Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · simp only [f₂, omega_form_neg, Prod.fst_neg, real_to_complex_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _, show replace_form (-l) = -replace_form l from map_neg rational_to_vector_embedding_matrix_quadratic_forms l]
    simp only [sqrt_eight_lambda_eta, neg_add, sym_neg_left, sym_antisymmetric_theta_exponential_symmetry _ (-a), ← sym_antisymmetric_theta_exponential_symmetry]

namespace shimura_data_matrix_quadratic_forms

variable {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} {a a' : pair_of_rational_vectors (Fin g)}

theorem zero_set_equiv_under_action_theta_series_lattice_action_2 (h' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F') (c : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F')
    (e : X.action σ a = a') : F' (replace_form a') = 0 ↔ F (replace_form a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.exists_equiv_data σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [row_op_closed_property, e, eq_comm] using row_op_closed_property.val_aeval_dvd n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (replace_form b), sqrt_eight_lambda_eta, mul_eq_zero, or_iff_right (exp_complex_nonzero _),
    ← show replace_form _ = replace_form _ + replace_form _ from map_add rational_to_vector_embedding_matrix_quadratic_forms _ _, add_neg_cancel_left]

variable (X) in
def torsion_subgroup_from_action : AddSubgroup (pair_of_rational_vectors (Fin g)) where
  carrier := {a | (a : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def annihilated_subgroup : AddSubgroup (pair_of_rational_vectors (Fin g)) :=
  annihilator_subgroup_matrix_quadratic_forms (S := (· ∘ replace_form) '' {F | is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.negation_predicate_preservation, funext fun a => e ▸ congrArg F (map_neg rational_to_vector_embedding_matrix_quadratic_forms a).symm⟩) X.torsion_subgroup_from_action

variable (X q) in
noncomputable def pushforward_annihilator_subgroup : AddSubgroup (V (Fin g)) :=
  annihilator_subgroup_matrix_quadratic_forms (S := {F | is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F}) (fun _ h => h.negation_predicate_preservation)
    ((X.annihilated_subgroup q).map rational_to_vector_embedding_matrix_quadratic_forms.toAddMonoidHom)

theorem membership_equivalence_embedding : replace_form a ∈ X.pushforward_annihilator_subgroup q ↔ a ∈ X.annihilated_subgroup q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add rational_to_vector_embedding_matrix_quadratic_forms x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add rational_to_vector_embedding_matrix_quadratic_forms x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem action_preserves_subgroup_theta_series_lattice_action (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.annihilated_subgroup (r ^ 2)) (e : X.action σ a = a') :
    a' ∈ X.annihilated_subgroup (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.galois_representative_exists r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : pair_of_rational_vectors (Fin g)} (e : X.action σ⁻¹ b' = b) := zero_set_equiv_under_action_theta_series_lattice_action_2 (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' := x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem modular_form_even_weight (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) : periodic_eigenform_structure k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (is_rat_theta_exponential_symmetry_2 l)
  have e := h.2 _ (X.exponent a (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, ha⟩))
  rwa [show replace_form (k • a) = k • replace_form a from map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k a, ha, ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end shimura_data_matrix_quadratic_forms

theorem cut_implies_property (cut : main_approximation_statement_matrix_quadratic_forms) : factorial_projection_bound := by
  refine ⟨fun t => tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2, by unfold tower_exponent_bound_matrix_quadratic_forms; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.pushforward_annihilator_subgroup (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.pushforward_annihilator_subgroup (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.pushforward_annihilator_subgroup (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := cut g (2 * (r * k)) X.Ω H {G | periodic_eigenform_structure _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.symm_implies
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.modular_form_even_weight hF).loc_scale r₀).existence_delta_D_K X.symm_implies (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show tower_exponent_bound_matrix_quadratic_forms g (2 * (r * k)) ^ 2 ≤
      tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold tower_exponent_bound_matrix_quadratic_forms
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (tower_exponent_bound_matrix_quadratic_forms t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.torsion_subgroup_from_action) : a ∈ X.annihilated_subgroup (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.annihilated_subgroup (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.annihilated_subgroup (r ^ 2)) : ∃ l, (c : ℝ) • (replace_form a - e (replace_form a)) = (k : ℝ) • lattice_span l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.membership_equivalence_embedding.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, embed_int_smul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := rational_linear_lift (e := e) fun l => by
    obtain ⟨a, ha⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (is_rat_theta_exponential_symmetry_2 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, ha⟩)))
    rw [show replace_form (k • a) = k • replace_form a from map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [isogeny_addition_formula, embed_int_smul, embed_int_smul, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.annihilated_subgroup (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (is_rat_theta_exponential_symmetry_2 l)
    convert X.exponent b (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, hb⟩) using 1
    refine integral_lattice_valuation.injective_integral_lattice_valuation ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul rational_to_vector_embedding_matrix_quadratic_forms c _).trans (((congrArg _ (map_sub rational_to_vector_embedding_matrix_quadratic_forms _ _)).trans hl).trans
      (map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k b).symm)
  replace range (a) : p a ∈ X.annihilated_subgroup (r ^ 2) := by
    rw [← X.membership_equivalence_embedding, ← mem, hp, ← map_smul]
    exact range _
  have sym_via_eval (a b : pair_of_rational_vectors (Fin g)) : sym (replace_form a) (replace_form b) = cross_term_matrix a b := by simp [sym, cross_term_matrix, replace_form, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => integral_lattice_valuation.injective_integral_lattice_valuation ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_via_eval, ← sym_via_eval, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.action_preserves_subgroup_theta_series_lattice_action r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end matrix_quadratic_forms_2
