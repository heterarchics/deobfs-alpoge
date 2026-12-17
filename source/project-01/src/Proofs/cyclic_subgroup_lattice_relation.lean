import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.subgroup_torsion_annihilation
import Proofs.lattice_projection_symmetry

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

open private periodic_eigenform_structure.integer_multiples_vanish from Proofs.lattice_projection_symmetry

namespace cyclic_subgroup_proportionality

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ)

noncomputable def cyclic_subgroup_join (a : V (Fin g)) : AddSubgroup (V (Fin g)) := AddSubgroup.zmultiples a ⊔ X.lattice_from_period_matrix_abelian_variety_classification

noncomputable def scaled_lattice_subgroup (r : ℕ) (a : V (Fin g)) : AddSubgroup (V (Fin g)) :=
  annihilator_subgroup_matrix_quadratic_forms (S := {F | is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F}) (fun _ h => h.negation_predicate_preservation) (cyclic_subgroup_join X a)

variable {X}

theorem relation_additive_cyclic_subgroup_proportionality (ad : theta_product_factorization_2) {σ : Γ} {u u' v v' : V (Fin g)} (hu : X.equivariant_ratio_condition σ u u') (ratio_le_sum_cross : X.equivariant_ratio_condition σ v v') :
    X.equivariant_ratio_condition σ (u + v) (u' + v') := by
  have h₀ := ad _ _ _ X σ _ _ _ _ ratio_le_sum_cross ratio_le_sum_cross
  have h₁ := ad _ _ _ X σ _ _ _ _ h₀ ratio_le_sum_cross
  simpa using ad _ _ _ X σ _ _ _ _ hu h₁

theorem subfield_fixed_implies (un : lattice_action_equivariance) (ad : theta_product_factorization_2) {a : V (Fin g)} (fa : X.is_g_invariant_measurable a) (σ : Γ) {m : V (Fin g)}
    (hm : m ∈ cyclic_subgroup_join X a) : X.equivariant_ratio_condition σ m m := by
  have h₀ : X.equivariant_ratio_condition σ 0 0 := by simpa using ad _ _ _ X σ _ _ _ _ (fa σ) (fa σ)
  let T : AddSubgroup (V (Fin g)) :=
    { carrier := {u | X.equivariant_ratio_condition σ u u}
      zero_mem' := h₀
      add_mem' := fun hu ratio_le_sum_cross => relation_additive_cyclic_subgroup_proportionality ad hu ratio_le_sum_cross
      neg_mem' := fun hu => by simpa using ad _ _ _ X σ _ _ _ _ h₀ hu }
  have period {x} (hx : x ∈ X.lattice_from_period_matrix_abelian_variety_classification) : x ∈ T :=
    ((un _ _ _ X σ).1 0 0 x x h₀ (by simpa using hx)).2 (by simpa using hx)
  exact (sup_le (AddSubgroup.zmultiples_le.2 (fa σ)) fun _ => period) hm

theorem scaled_subgroup_closed_under_relation (ex : action_total_on_pairs) (un : lattice_action_equivariance) (ad : theta_product_factorization_2) {a : V (Fin g)} (fa : X.is_g_invariant_measurable a)
    (r₀ : r ≠ 0) (hr : Even r) {σ : Γ} {y y' : V (Fin g)} (hy : y ∈ scaled_lattice_subgroup X r a) (h : X.equivariant_ratio_condition σ y y') :
    y' ∈ scaled_lattice_subgroup X r a := by
  intro F hF x hz
  obtain ⟨G, hG, c⟩ := X.image_decomposition_any_s σ⁻¹ r₀ hr hF
  obtain ⟨x', hx⟩ := ex _ _ _ X σ⁻¹ x
  have zero_iff {u u' : V (Fin g)} (h : X.equivariant_ratio_condition σ⁻¹ u u') : F u = 0 ↔ G u' = 0 := by
    obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h r r₀ hr
    rw [← (σ⁻¹ : Γ).1.map_eq_zero_iff, hκ F G hF hG c, mul_eq_zero, or_iff_right infinite_place_coefficient_data]
  refine (zero_iff (relation_additive_cyclic_subgroup_proportionality ad hx ((un _ _ _ X σ).2.2 y y' h))).2 (hy G hG x' fun m hm => ?_)
  exact (zero_iff (relation_additive_cyclic_subgroup_proportionality ad hx (subfield_fixed_implies un ad fa σ⁻¹ hm))).1 (hz m hm)

theorem intersecting_filters_implies_zero {F : V (Fin g) → ℂ} (r₀ : r ≠ 0) (hF : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F) {a : V (Fin g)}
    (z : ∀ j : ℕ, F (j • a) = 0) {m : V (Fin g)} (hm : m ∈ cyclic_subgroup_join X a) : F m = 0 := by
  have h₂ : periodic_eigenform_structure (2 * k) X.Ω (r ^ 2) F := ⟨hF.1, fun l => by
    have e : ((2 * k : ℕ) : ℝ) • lattice_span l = (k : ℝ) • lattice_span ((2 : ℤ) • l) := by
      rw [embed_int_smul, smul_smul]
      push_cast
      ring_nf
    rw [e]
    exact (X.modular_form_even_weight hF).period _⟩
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hm
  have integer_matrix_norm_bound := periodic_eigenform_structure.integer_multiples_vanish X.symm_implies (even_two_mul k) (mul_ne_zero two_ne_zero X.ne_zero) h₂
    (pow_ne_zero 2 r₀) z n
  have t := congrFun (hF.2 b hb) (n • a)
  rw [integer_matrix_norm_bound, sqrt_eight_lambda_eta] at t
  exact (mul_eq_zero.1 t).resolve_left (exp_complex_nonzero _)

end cyclic_subgroup_proportionality

theorem main_implication_3 : action_total_on_pairs → lattice_action_equivariance → theta_product_factorization_2 → cyclic_subgroup_proportionality := by
  intro ex un ad g k Γ X r t a ht r₀ hr fa natural_transform_pullback_morphism
  obtain ⟨F₀, hF₀, z₀, f_nonzero⟩ : ∃ F, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (r ^ 2) F ∧ (∀ j : ℕ, F (j • a) = 0) ∧ F ≠ 0 := by
    simpa [vanishing_on_multiples_implies_zero] using natural_transform_pullback_morphism
  unfold auxiliary_nat_function_t_def
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H₀ := cyclic_subgroup_proportionality.scaled_lattice_subgroup X r a
  let H := H₀.comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (b) : (2 * r : ℝ) • b ∈ H ↔ b ∈ H₀ := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • b ∈ H₀ ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := main_approximation_statement_as_theorem g (2 * (r * k)) X.Ω H
    {G | periodic_eigenform_structure _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.symm_implies
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.modular_form_even_weight hF).loc_scale r₀).existence_delta_D_K X.symm_implies (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun b hb => mul_eq_zero_of_left (hb F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show tower_exponent_bound_matrix_quadratic_forms g (2 * (r * k)) ^ 2 ≤
      tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold tower_exponent_bound_matrix_quadratic_forms
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (tower_exponent_bound_matrix_quadratic_forms t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (tower_exponent_bound_matrix_quadratic_forms t _ ^ 2).factorial = c at hd c₀ ⊢
  have mem_cyclic_join {b} (hb : b ∈ cyclic_subgroup_proportionality.cyclic_subgroup_join X a) : b ∈ H₀ := fun _ _ _ z => z b hb
  have period {b} (hb : b ∈ X.lattice) : replace_form b ∈ H₀ := mem_cyclic_join (AddSubgroup.mem_sup_right ⟨b, hb, rfl⟩)
  replace index {y} (hy : y ∈ H₀) : ∃ l, (c : ℝ) • (y - e y) = (k : ℝ) • lattice_span l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 hy)
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, embed_int_smul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := rational_linear_lift (e := e) fun l => by
    obtain ⟨b, hb⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (is_rat_theta_exponential_symmetry_2 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent b (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, hb⟩)))
    rw [show replace_form (k • b) = k • replace_form b from map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [isogeny_addition_formula, embed_int_smul, embed_int_smul, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  have h_lattice_member {b : pair_of_rational_vectors (Fin g)} (hb : replace_form b ∈ H₀) : c • b - p (c • b) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index hb
    obtain ⟨b', hb'⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (is_rat_theta_exponential_symmetry_2 l)
    convert X.exponent b' (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, hb'⟩) using 1
    refine integral_lattice_valuation.injective_integral_lattice_valuation ?_
    rw [← hp, ← hb', Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul rational_to_vector_embedding_matrix_quadratic_forms c _).trans (((congrArg _ (map_sub rational_to_vector_embedding_matrix_quadratic_forms _ _)).trans hl).trans
      (map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k b').symm)
  have range' (x) : e x ∈ H₀ := (mem _).1 (by rw [← map_smul]; exact range _)
  have replace_form_mem (b) : replace_form (p b) ∈ H₀ := by rw [hp]; exact range' _
  have E_element_sum_zero {b b' : pair_of_rational_vectors (Fin g)} (σ : Γ) (hb : replace_form b ∈ H₀) (h : X.action σ b = b') : replace_form b' ∈ H₀ :=
    cyclic_subgroup_proportionality.scaled_subgroup_closed_under_relation ex un ad fa r₀ hr hb ((un _ _ _ X σ).2.1 b b' h)
  have sym_via_eval (b b' : pair_of_rational_vectors (Fin g)) : sym (replace_form b) (replace_form b') = cross_term_matrix b b' := by simp [sym, cross_term_matrix, replace_form, dotProduct]
  refine ⟨p, e, ⟨he.linear.imp fun A hA b => by rw [hp, hA], fun b b' => ?_, fun b => integral_lattice_valuation.injective_integral_lattice_valuation ?_, ?_,
    fun l hl => ?_, fun σ b => ?_⟩, hp, c • a, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_via_eval, ← sym_via_eval, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine f_nonzero (vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies hF₀.1 fun b => ?_)
    simpa using replace_form_mem b F₀ hF₀ 0 fun m hm => by simpa using cyclic_subgroup_proportionality.intersecting_filters_implies_zero r₀ hF₀ z₀ hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (h_lattice_member (period hl))
  · obtain ⟨b₀, hb₀⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • b)))
    refine ⟨c • b₀, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (h_lattice_member (E_element_sum_zero σ (replace_form_mem _) hb₀.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb₀, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨l, hl⟩ := index (mem_cyclic_join (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples a)))
    obtain ⟨b, hb⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (is_rat_theta_exponential_symmetry_2 l)
    refine shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2 ⟨k • b, X.exponent b (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, hb⟩), ?_⟩
    rw [show replace_form (k • b) = k • replace_form b from map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k b, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← hl, map_nsmul,
      smul_sub, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end matrix_quadratic_forms_2.height_approximation_main
