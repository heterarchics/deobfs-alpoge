import Proofs.lie_bound_elimination

set_option autoImplicit false
open fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction (exists_le_A_k_R triangular_action_conditions rho_image_in_adjoin mul_le_pow_add pow_le_pow_mul_master_hypotheses_and_witness_extraction le_self_pow_one evaluate_symmetric_form)
variable {R₀ : ℕ} (B₀ : fast_growing_bounds_algebraic.growth_param_conditions R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.local_data_structure_weight_decomposition_proximity
open Matrix lie_adjoint_and_bilinear_forms
open matrix_quadratic_form_bounds (matrix_over fin_g_coproduct anti_commutes_with_J)
variable {g l : ℕ} [Fact l.Prime]
theorem level9_case1 (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (field_descent_valuation_3 : F.field_descent_valuation) (height_zero_real : real_representation_relations) (r1 : uniform_algebraic_conditions) (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ} (io : Fintype.card (fin_g_coproduct g) ≤ R₀) :
    exists_le_A_k_R 9 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_existence_refined_params_to_D_g D g) := ⟨(Fintype.card (fin_g_coproduct g)).factorial, (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, triangular_action_conditions, o⟩ := property_C_monotone u.re.1.1.2.1 ((field_descent_valuation_3 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (fin_g_coproduct g)).factorial_pos
  generalize (Fintype.card (fin_g_coproduct g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (quadratic_form_bound_span U ρ i m l), (N : ℚ_[l]) • x ∈ p_adic_integer_matrix_subring l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (quadratic_form_bound_span U ρ i m l ∪ positive_valuation_set (quadratic_form_bound_span U ρ i m l)), span_inclusion s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := existence_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd triangular_action_conditions.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := bounded_valuation_data.monomial_two_var ⟨e, by rw [z.log2_color_count m l m0]; exact ⟨_, _, d.quarter_min⟩, s, fun x h => by
      have := scalar_mul_quotient_rule (unit_in_padic_integers c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := reverse_window_sequence (fun l _ => Submonoid.closure (quadratic_form_bound_span U ρ i m l ∪ {x ∈ positive_valuation_set (quadratic_form_bound_span U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) triangular_action_conditions) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact scalar_mul_quotient_rule (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact scalar_mul_quotient_rule (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := bounded_conjugation_integral integer_matrix_one total_scale
  have c := (l1 g).1 τ u.re.2.1
  have p : e7_structure y U ρ i (J (Fin g) ℚ) (matrix_quadratic_form_bounds.cast_to_complex τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [symplectic_form_base_change]; exact c.2.2.1, fun x h => (height_zero_real D g U ρ y τ u.re x h).2⟩, u.un, u.cast_to_complex⟩
  obtain ⟨τ', -, u'⟩ := p.representation_data_extension E
  have q : ∀ (l : ℕ) [Fact l.Prime], quadratic_form_bound_span U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' quadratic_form_bound_span U ρ i m l :=
    fun l _ => scaled_span_commutes_with_algebra_map (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ quadratic_form_bound_span U ρ i m l, digit_weighted_with_piecewise_gamma x = -x := fun l _ x h =>
    symplectic_conjugate_fixed_iff.1 (scaled_span_elements_satisfy_property u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := power_p_minus_one_in_closure l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← digit_weighted_with_piecewise_gamma, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := injective_alg_hom_preimage_in_span _ (E.inj _) h
    exact e _ _ x (power_p_minus_one_in_closure l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (power_p_minus_one_in_closure l _ (Submonoid.subset_closure (.inr ⟨negation_preserves_span (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (mod_p_map ℂ A) (by rw [← E.map]; exact n))⟩
end almost_complex_lattice_automorphic.integer_matrix_properties.local_data_structure_weight_decomposition_proximity
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms Polynomial
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {c c₁ c₂ c₃ : compatible_data y U ρ i}
theorem level8_case (make_model_from_predicate : uniform_isomorphism_existence) (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ} (io : Fintype.card (fin_g_coproduct g) ≤ R₀) : exists_le_A_k_R 8 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.call_finite_fiber_classification_with_D_g D g) :=
  ⟨((Fintype.card (fin_g_coproduct g) + 1) ^ Fintype.card (fin_g_coproduct g) ^ 2) ^ Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y U ρ τ i h z => by
  choose α hα using gamma_in_level3_implies_L_property make_model_from_predicate h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((trivial_at_other_places U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (trivial_at_other_places U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : trivial_at_other_places U ρ i}, x ∈ Subalgebra.center ℚ (trivial_at_other_places U ρ i) ↔ ∀ a ∈ trivial_at_other_places U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := bounded_set_injective_finite_coloring (product_covering_number_bound fun p : fin_g_coproduct g × fin_g_coproduct g => matrix_map_subtype_injective (T := fun x : trivial_at_other_places U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (cons_zero_extend (S := (fun x => semiconj_map ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (fin_g_coproduct g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (semiconj_map ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff embedding_rat_injective] at n
        exact congrArg _ (sub_eq_zero.1 (d.Q_to_B (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((semiconj_map ℂ).toRatAlgHom.comp (trivial_at_other_places U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => semiconj_map ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (embedding_rat_injective e))
  have mem := fun c (p : fin_g_coproduct g × fin_g_coproduct g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (trivial_at_other_places U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (trivial_at_other_places U ρ i).toSubmodule)
    ((trivial_at_other_places U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : trivial_at_other_places U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, shift_two⟩ := d.snoc_extend F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (mem_lie_iff_algebra_map _ _ _ _ _).2 (commutativity_in_opaque_subsets n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (mem_lie_iff_algebra_map _ _ _ _ _).2 ((shift_two _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms Polynomial
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {c c₁ c₂ c₃ : compatible_data y U ρ i}
theorem level9_case2 (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (height_zero_real : real_representation_relations) (r1 : uniform_algebraic_conditions) (make_model_from_predicate : uniform_isomorphism_existence) (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ} (io : Fintype.card (fin_g_coproduct g) ≤ R₀) :
    exists_le_A_k_R 9 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_finite_coloring_units_to_D_g D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := level8_case B₀ make_model_from_predicate D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (fin_g_coproduct g) ^ 2 + 1), (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (fin_g_coproduct g) ^ 2 + 1)) (R := fun c₁ c₂ : compatible_data y U ρ i => ∀ φ, intertwiner_property c₁ c₂ φ →
      semiconj_map ℝ φ * cast_to_complex c₁.τ = cast_to_complex c₂.τ * semiconj_map ℝ φ) semiconj_equivalence fun o => by
    let T := fun j : matrix_over g ℝ => j * j = -1 ∧ intertwiner_property o o (j - cast_to_complex o.τ) ∧
      ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, semiconj_map ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * semiconj_map ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using intertwiner_property.e_is z (submodule_extension_structure.identity_in_set h) ((semiconj_submodule o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := bounded_set_injective_finite_coloring (matrix_map_subtype_injective (T := T) (cons_zero_extend (S := real_to_complex_matrix_algebra_map_integer_matrix_properties '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) real_to_complex_matrix_algebra_map_integer_matrix_properties) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff real_to_complex_matrix_map_injective_integer_matrix_properties] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) real_to_complex_matrix_algebra_map_integer_matrix_properties (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => real_to_complex_matrix_map_injective_integer_matrix_properties e)
    choose! u hu using fun c (p : ∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property o c φ.1) => show ∃ u : (matrix_over g ℝ)ˣ, intertwiner_property o c u.1 from
      p.elim fun φ p => ⟨Units.map (semiconj_map (ι := fin_g_coproduct g) ℝ).toMonoidHom φ, p.semiconj_map ℝ⟩
    have t : ∀ c, (∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property o c φ.1) → T ((u c)⁻¹.1 * cast_to_complex c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).action_preserves_membership.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨intertwining_equiv_over_extension.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (cast_to_complex _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := intertwining_equiv_over_extension.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (height_zero_real _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.ad_real_span_closure c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (height_zero_real _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (block_embed _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * cast_to_complex c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := intertwiner_property.e_is z (submodule_extension_structure.identity_in_set h) (((hu _ q).action_preserves_membership.mul (s.semiconj_map ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (mem_lie_iff_algebra_map (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.intertwining_algebraic_properties
open Matrix lie_adjoint_and_bilinear_forms Topology
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ} {c₁ c₂ c₃ : compatible_data y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : matrix_over g ℚ_[l]}
variable (u : submodule_extension_structure y U ρ τ i) (z : algebraic_conditions U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem bounded_complexity_9 (matrix_int_to_zmod : uniform_algebraic_conditions) (div_p_in_V : valuation_power_of_prime) (index_to_variable : arith_frob_at_existence) (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ} (io : Fintype.card (fin_g_coproduct g) ≤ R₀) : exists_le_A_k_R 9 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_coloring_adic_condition_to_D_g D g) :=
  ⟨Fintype.card (Fin (Fintype.card (fin_g_coproduct g)) → Fin (Fintype.card (fin_g_coproduct g) + 1)) + Fintype.card (fin_g_coproduct g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y U ρ τ i m M G l _ iterated_schwartz_lemma_alg_closed => by
  have u := G.un
  have z := (matrix_int_to_zmod D g).choose_spec y U ρ τ i u
  have e := z.log2_color_count m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := existence_orthogonal_idempotent_decomposition (Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l))
  have L : bounded_valuation_data (quadratic_form_bound_span U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.quarter_min⟩, 0, fun o k =>
    matrix_integral_at_zero_level.2 ((Submonoid.closure_le (S := (p_adic_integer_matrix_subring l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r matrix_entry_bound_conjTranspose c₁ c₂ T φ ⟨χ, a, b, b'⟩ epsilon_M pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.zmod_char_group_homomorphism
    let S : Setoid (compatible_data y U ρ i) := ⟨fun c c' => ∃ χ : (matrix_over g ℚ_[l])ˣ, intertwiner_property c c' χ.1, fun _ => ⟨1, intertwine_refl⟩, fun ⟨_, h⟩ => ⟨_, intertwine_inverse h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, intertwine_mul h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (semiconj_map ℚ_[l]).toMonoidHom φ, intertwine_rational_map k⟩] at h₁ h
    obtain ⟨a, admissible_from_relation, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (trace_JAJA u z G.pos (hχ c₂)) (trace_JAJA u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.option_condition l iterated_schwartz_lemma_alg_closed k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.option_condition l iterated_schwartz_lemma_alg_closed k₂)) (c₂.int l).1.2⟩
    convert intertwine_mul (intertwine_mul (intertwine_inverse h₁) (hχ c₂)) (up ((adjoin_membership_iff_intertwining (c₁ := c₂) u z G.pos).1 admissible_from_relation)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have max_bound_bounded_arithmetic_instances_3_2 := (adjoin_membership_iff_intertwining u z G.pos).2 (bounded_of_succ (intertwine_mul (intertwine_rational_map pr.1) (intertwine_inverse a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.dual_rep (G.option_condition l iterated_schwartz_lemma_alg_closed) max_bound_bounded_arithmetic_instances_3_2 (fun v mv inv_apply_2 => by
    have := existence_of_commuting_projection pr (intertwine_mul (intertwine_inverse a) (up ((adjoin_membership_iff_intertwining (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem inv_apply_2 (c₁.int l).1.2)) b') (epsilon_M.lift_zero_mem _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at max_bound_bounded_arithmetic_instances_3_2 n ⊢
    obtain ⟨P⟩ := (index_to_variable l).1
    have c : Continuous fun x : matrix_over g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := dense_range_linear_functional_approximation (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := integral_element_linear_map (e ▸ max_bound_bounded_arithmetic_instances_3_2) f
    have m₁ := e ▸ integral_element_map_preservation (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.div_p_in_V (G.option_condition l iterated_schwartz_lemma_alg_closed) P j m₁ n₀ fun a k a0 => by
      rw [show (semiconj_map ℚ_[l] (x.map f)).map P.j = semiconj_map ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine div_p_in_V r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (matrix_entry_bound_conjTranspose _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := trace_degree_formula (I.pm j)
    refine ⟨t, (q t _ max_bound_bounded_arithmetic_instances_3_2.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (fin_g_coproduct g))
    (Fintype.card (Fin (Fintype.card (fin_g_coproduct g)) → Fin (Fintype.card (fin_g_coproduct g) + 1))))
  convert scalar_mul_quotient_rule (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [map_commutes_with_nsmul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end almost_complex_lattice_automorphic.integer_matrix_properties.intertwining_algebraic_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.polynomial_bound_lie_element
open Matrix almost_complex_lattice_automorphic.L lie_adjoint_and_bilinear_forms
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem theorem_X_main (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (height_zero_real : real_representation_relations) (r1 : uniform_algebraic_conditions) (D : data_bundle_almost_complex_lattice_automorphic) {g : ℕ}
    (io : Fintype.card (fin_g_coproduct g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (transpose_relation D.L ℤ).det.natAbs ≤ R₀) : exists_le_A_k_R 20 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.h_apply_property_4 D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨C_map_subtype_commutes D.n (Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + Fintype.card (fin_g_coproduct g) ^ 2 * (Fintype.card (fin_g_coproduct g)).factorial + 2 +
    (transpose_relation D.L ℤ).det.natAbs, by
      rw [C_map_subtype_commutes, c_n_le_D_n, c_n_le_D_n, Fintype.card_prod]; exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y U ρ τ i m M N h bounded_of_succ c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ representable_by_polynomial l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    inverse_of_coprime_nat_in_p_adic_ring fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @unit_factor_two (fin_g_coproduct g) _ _ D y U (representable_by_polynomial l) (fun c => galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation a2) le_H_plus_one_times_pi field_descent_valuation_3 h.un.re.1 N bounded_of_succ (inverse_of_coprime_nat_in_p_adic_ring fun d => n (d.mul_left _))
    (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.inverse_det_in_subring (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (rho_preserves_integral_subring l1 height_zero_real h nm) (rho_preserves_integral_subring l1 height_zero_real h nm)
  obtain ⟨π, q⟩ := hf (real_cast_bound_at_level l1 height_zero_real h nm c₁) (real_cast_bound_at_level l1 height_zero_real h nm c₂)
  obtain ⟨b, b', d, bi⟩ := param_matrix (Γ := representable_by_polynomial l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).exponential_growth_bounds_4 p
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := central_invertible_element_in_matrix_algebra d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := q T
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := step_mean d w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => l_fixes_vector_c _ _ (pm_identity x e) (fun a o => mapped_G_satisfies_condition c₁ o e) fun a o => mapped_G_satisfies_condition c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (ev_negation_identity ψ k.1)⟩, ?_⟩
  have t : T ∈ (representable_by_polynomial l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (representable_by_polynomial l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (representable_by_polynomial l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (fin2_to_int_embedding c₂ (d.m' j).1 (bi j).1) (q_bracket_bound t))
      (fin2_to_int_embedding c₁ (Subalgebra.mul_mem _ (d.m' j).2 w_of_WEx_identity) (Subring.mul_mem _ (bi j).2 w_of_EE_identity))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end almost_complex_lattice_automorphic.integer_matrix_properties.polynomial_bound_lie_element
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms Polynomial
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {c c₁ c₂ c₃ : compatible_data y U ρ i}
theorem complexity_transfer_20 (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (component_x : opaque_prop_composite_with_structural_conditions) (r1 : uniform_algebraic_conditions) (double_submodule_via_product : def_radius_doubling) {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {g G : ℕ} (hG : 4 * Fintype.card (fin_g_coproduct g) = G) (g₀ : G ≤ R₀)
    (shifted_finsupp_construction : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_existence_refined_params_to_D_g D g)) (gp : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.h_apply_property_4 D G)) (is : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_finite_coloring_units_to_D_g D G)) (bp : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_coloring_adic_condition_to_D_g D G))
    (matrix_conjugate : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_finite_dim_galois_bound_to_D_g S D G)) (matrix_entry_bound_conjTranspose : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_base G)) (fl : triangular_action_conditions R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.false_elimination_variant_1 G)) : exists_le_A_k_R 20 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_bounded_degree_extension_to_D_g S D g) := by
  classical
  obtain ⟨m, m₀, shifted_finsupp_construction⟩ := shifted_finsupp_construction
  dsimp only [fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.apply_existence_refined_params_to_D_g, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework] at shifted_finsupp_construction
  rw [hG] at shifted_finsupp_construction
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, matrix_conjugate⟩ := matrix_conjugate
  obtain ⟨e, e₀, matrix_entry_bound_conjTranspose⟩ := matrix_entry_bound_conjTranspose
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), fun y k U N ρ τ i r hk un cr bounded_of_succ => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := shifted_finsupp_construction y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) bounded_of_succ.1
  obtain ⟨ρ, τ, i, h, h_coord_valuation⟩ := shifted_finsupp_construction y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, matrix_conjugate⟩ := matrix_conjugate y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk pm_identity
  obtain ⟨T, t1, t2⟩ := finsupp_of_tuple (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative G, matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (matrix_entry_bound_conjTranspose _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_snd_unpair⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨semiconj_submodule c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_snd_unpair, fun T complex_test_function => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h bounded_of_succ c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 q_bracket_bound) T complex_test_function
          refine ⟨φ, p.1, local_integrality_criterion fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((double_submodule_via_product D G).choose_spec y U ρ τ i h.un r (h_coord_valuation r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) complex_test_function p) fun v => ?_, fun ψ v => p.2 _ (intertwiner_property.digit_weighted_with_piecewise_gamma z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h bounded_of_succ c₁ c₂ l v T complex_test_function
          have o : intertwiner_property c₁ c₂ (φ - φ') := (semiconj_submodule c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (embedding_rat_injective ((trace_zero_implies_zero_under_posdef ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (transpose_intertwining_symmetry l1 c₁.re.2.1 c₂.re.2.1 (h_snd_unpair _ o)) (by
              rw [← valuation_commutes_with_scalar_lift, ← map_mul, rat_matrix_cast_trace_preserved, mul_sub, trace_sub, p.2 _ (o.digit_weighted_with_piecewise_gamma z), p'.2 _ (o.digit_weighted_with_piecewise_gamma z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), map_commutes_with_nsmul, Rat.cast_natCast]
          exact scalar_mul_quotient_rule (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := fl k₁ τ T matrix_left_inverse fun σ s => by
    obtain ⟨x, v, w⟩ := matrix_conjugate σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, matrix_right_inverse.trans delta_x_expansion_sum, delta_eq_difference, h_main_implication.trans ?_, fun x p => ?_,
    fun σ u s w => (commutator_prop_imp σ s).imp fun v p => ⟨p.1, p.2, component_x S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (local_integrality_criterion fun l _ => ?_).ex
    rw [map_commutes_with_nsmul, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact scalar_mul_quotient_rule (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [cast_vec_int_to_rat, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (representation_to_matrix_rational ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' bounded_of_succ.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
