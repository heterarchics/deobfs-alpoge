import Proofs.quadratic_form_annihilator
import Proofs.auxiliary_growth_bounds
import Proofs.kernel_lattice_approximation

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry Matrix

theorem shimura_data_matrix_quadratic_forms.subgroup_torsion_annihilation {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.vanishing_on_fixed_points r) :
    ∃ p, X.proper_idempotent_structure p (auxiliary_nat_function_t_def t).factorial ∧
      ∀ y ∈ X.greedy_fix, ∃ a, (auxiliary_nat_function_t_def t).factorial • y = (p a : pair_of_rational_vectors (Fin g)) := by
  unfold auxiliary_nat_function_t_def
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.pushforward_annihilator_subgroup (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.pushforward_annihilator_subgroup (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.pushforward_annihilator_subgroup (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := main_approximation_statement_as_theorem g (2 * (r * k)) X.Ω H
    {G | periodic_eigenform_structure _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.symm_implies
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
