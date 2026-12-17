import Proofs.ramification_height_one
import Proofs.period_domain_bound
import Proofs.scheme_morphism_identity
import Proofs.computable_field_search
import Proofs.abelian_variety_realizability
import Proofs.matrix_quadratic_form_bound
import Proofs.abelian_torsion_cardinality
import Proofs.effective_torsion_bound

namespace abelian_variety_height_bounds

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain galois_stabilizer_spec matrix_quadratic_forms_2

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev proper_integral_group_scheme.forget_to_base_structure (A : proper_integral_group_scheme K) : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev integral_closure_to_algebra (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : proper_integral_group_scheme K := ⟨.mk A.X, A.proper, A.integral⟩

theorem property_transfer_via_forget {w} : A.ramification_condition_ramification_uniformization w ↔ galois_stabilizer_spec.ramification_condition_ramification_uniformization A.forget_to_base_structure w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => valuation_ring_structure.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [derivation_structure_standard_etale_charts] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg valuation_ring_structure.additive_spec_hom_left_component (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [p_adic_power_condition] using hs⟩ n (.ofMul P) (by simpa [derivation_structure_standard_etale_charts] using hn) hP)⟩

theorem integral_bounded_rank_iff : A.cover_structure b n.factorial ↔ matrix_quadratic_forms_2.bounded_rank_property b n A.forget_to_base_structure := by
  have e : ∀ (w : rule_entry K) (E : padic_data w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← divisibility_iff_dvd E, derivation_structure_standard_etale_charts, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => property_transfer_via_forget.1 (h w ((e w E).2 lt)),
    fun h w hw => property_transfer_via_forget.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem ring_membership_equiv [NumberField K] {δ : 𝓞 K} : A.cover_structure b δ ↔ matrix_quadratic_forms_2.cover_structure b (δ : K) A.forget_to_base_structure :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => property_transfer_via_forget.1 (h ((extension_norm_one_iff_not_in_ideal E δ).1 u)),
    fun h u => property_transfer_via_forget.2 fun s ⟨E, hs⟩ => h E ((extension_norm_one_iff_not_in_ideal E δ).2 u) s ⟨E, hs⟩⟩)

theorem valuation_ring_char_property {o Z} : A.cone_structure_probabilistic_independence_bounds o Z ↔ ∃ c : matrix_quadratic_forms_2.affine_cover_data_matrix_quadratic_forms A.X (Fin m),
    c.lifts_to (0 : main_structure_unitary_approximation_setup A.forget_to_base_structure).additive_spec_hom_left_component o ∧
      ∀ y, (∃ P : main_structure_unitary_approximation_setup A.forget_to_base_structure, c.lifts_to P.additive_spec_hom_left_component y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem kernel_characterization_computable_enumeration_number_fields {σ Λ} : A.uniformization_condition σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.forget_to_base_structure) → _) (u : _ →+ valuation_ring_structure A.forget_to_base_structure σ), schematization_data (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem group_isomorphism_from_ideal_equivalence (h : isomorphic_divisor_classes A.forget_to_base_structure B.forget_to_base_structure) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    vanishing_ideal_cone_geometry.away_ring_hom_ext (S := Set.univ) (Set.image_univ ▸ vanishing_ideal_cone_geometry.main_conclusion (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg valuation_ring_structure.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem matrix_product_eq_identity {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ U} {t : Fin g → _} {u : _ →+ valuation_ring_structure A σ} (h : schematization_data (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem height_bound_transfer_to_extended_dimension {M D D' E : ℕ} {L : field_structure_def} [NumberField L] (z : theta_data_structure g M L) (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    theta_value_is_algebraic_multiple ⟨z.Ω, z.symm_implies⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.exists_scaled_period_lattice M₀ z_sub_x_ne_zero
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem combined_height_bound_existence_computable_enumeration_number_fields {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, bounded_height_point_existence g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → bounded_height_point_with_matrix g M d k (D' (g, d, k)) (E' (g, d, k))) :
    theta_algebraicity_bound_property fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := kernel_characterization_computable_enumeration_number_fields.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, z_sub_x_ne_zero, h⟩ := h A.topological_krull_dim_nat_ramification_uniformization
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.forget_to_base_structure S σ U t u le_rfl rfl (fun w hw => property_transfer_via_forget.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.symm_implies⟩, ⟨N, Q, matrix_product_eq_identity hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      height_bound_transfer_to_extended_dimension z M₀ z_sub_x_ne_zero (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, z_sub_x_ne_zero, h⟩ := h' A.topological_krull_dim_nat_ramification_uniformization
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.forget_to_base_structure S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => property_transfer_via_forget.1 (good w hw)) hu Ω.2 N₀ (fun v ratio_le_sum_cross => (h₁ v ratio_le_sum_cross).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.symm_implies⟩ = Ω := Subtype.ext e
    exact height_bound_transfer_to_extended_dimension z M₀ z_sub_x_ne_zero (by positivity) hL h₄ le_add_self

theorem finite_hitting_set_from_pigeonhole {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem computable_uniform_bound_implies_flat_composition (hβ : Computable β) (h : computable_uniform_bound_matrix_quadratic_forms β) : noetherian_fiberwise_analysis β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => finite_hitting_set_from_pigeonhole
    (r := fun A B : proper_integral_group_scheme K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.topological_krull_dim_nat_ramification_uniformization = g ∧ A.cover_structure (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).forget_to_base_structure) d D (fun i => (hf i).1) fun i => (integral_bounded_rank_iff.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, group_isomorphism_from_ideal_equivalence k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem pointwise_bound_implies {t : ℕ → ℕ → ℕ} (h : ∀ g d, bounded_torsion_points_matrix_quadratic_forms_2 g d (t g d)) : computable_ideal_bound_exists_computable_ideal_enumeration t :=
  fun K _ A => (h _ _ K A.forget_to_base_structure le_rfl le_rfl).1

theorem exists_delta_characterizing_height_one_primes {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem number_field_has_computable_structure [NumberField K] : number_field_class K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (axiom_bundle.nonempty_kz_exponential_property w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, exists_delta_characterizing_height_one_primes⟩

theorem abelian_variety_determined_by_subgroup_and_polarization [NumberField K] : is_good_module A := by
  refine ⟨fun w h => property_transfer_via_forget.2 (realizability_main_theorem K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (ramification_finiteness_proved K A.forget_to_base_structure).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (property_transfer_via_forget.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := existence_of_structured_decomposition_matrix_quadratic_forms A.forget_to_base_structure σ
    exact ⟨_, kernel_characterization_computable_enumeration_number_fields.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := valuation_ring_char_property.1 h
    obtain ⟨c', o₂, h'⟩ := valuation_ring_char_property.1 h'
    exact group_isomorphism_from_ideal_equivalence (equivalence_preserves_zero_witness c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open ring_automorphism_lifting.K in
theorem nonzero_abelian_variety_height_bounds (Ω : symmetric_positive_definite_complex_matrix g) : theta_series_with_characteristic Ω ≠ 0 := fun e => by
  have h : symmetric_positive_definite_imaginary Ω.1 := Ω.2
  refine nonvanishing_of_nonzero_coefficients h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : bounded_height_framework_2.gaussian_theta_transformations.theta_series_zero_linear_term 8 Ω.1 c = theta_series_with_characteristic Ω c := by
    unfold theta_series_with_characteristic bounded_height_framework_2.gaussian_theta_transformations.theta_series_zero_linear_term bounded_height_framework_2.gaussian_theta_transformations.theta_series_with_shift_gaussian_theta_transformations_3
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [gaussian_sum_scaling h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, zero_add, ← evaluate_quadratic_form, a, mul_zero, Pi.zero_apply]

theorem feasible_set_def : evaluation_continuity_factorization := by
  refine ⟨fun K _ => ⟨number_field_has_computable_structure, fun _ => abelian_variety_determined_by_subgroup_and_polarization⟩, main_computability_assumption_assertion.1, fun g => ⟨nonzero_abelian_variety_height_bounds, ?_,
    fun n h => have ⟨K, i, A, k⟩ := torsion_cardinality_property_exists g n h; ⟨K, i, integral_closure_to_algebra A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, sym_implies, N₀, h⟩ := integral_points_condition_holds g
  exact ⟨K, ‹_›, integral_closure_to_algebra A, d, σ, _, ⟨Ω, sym_implies⟩, kernel_characterization_computable_enumeration_number_fields.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem computable_bound_for_divisibility [Primcodable algebraic_closure_Q_abelian_variety_classification] (field : computable_add_mul_on_algebraic_closure) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, height_bound_family M C → (∀ g, bounding_constant_definition g ∣ M g) → ∀ b, ∀ E ≥ auxiliary_bound_function_matrix_quadratic_forms M C b, lattice_function_correctness (L E) b := by
  obtain ⟨L, hL, h⟩ := main_result_56 field
  have number (α : algebraic_closure_Q_abelian_variety_classification) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : intermediate_field_Q_abelian_variety_classification} {x} {A : proper_integral_group_scheme K} : cone_lift_structure x A ↔ matrix_quadratic_forms_2.cone_lift_structure x A.forget_to_base_structure :=
    and_congr_right' (and_congr_right' valuation_ring_char_property)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨integral_closure_to_algebra A, ring_membership_equiv.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (ring_membership_equiv.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem formal_system_implies : main_conjunction_statement := by
  refine ⟨feasible_set_def, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (effective_torsion_bound_conjecture_matrix_quadratic_forms_2.2 h).imp fun _ =>
    And.imp_right pointwise_bound_implies, computable_uniform_bound_implies_flat_composition .id ((identity_satisfies_bound h).computable_implies_prop_c .id)⟩, fun field =>
      (computable_bound_for_divisibility field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := main_conjecture_hypothesis_holds.2.1 h
    choose M M₀ z_sub_x_ne_zero D E h₁ using h₁
    choose! M' M₁ h_m_bound_3 D' E' h₂ using h₂
    exact ⟨_, combined_height_bound_existence_computable_enumeration_number_fields (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, z_sub_x_ne_zero g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, h_m_bound_3 g, h₂ g⟩⟩
  · choose t ht using effective_torsion_bound_conjecture_matrix_quadratic_forms_2.1 h
    exact ⟨t, pointwise_bound_implies ht⟩
  · obtain ⟨_, _, t, level⟩ := height_bound_family_with_divisibility_existence (.inl h)
    exact computable_uniform_bound_implies_flat_composition (.const b) ((constant_bound_from_divisibility t level b).computable_implies_prop_c (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (main_conjecture_hypothesis_holds.2.2 h).1
    obtain ⟨M', D', E', -, hD', h_k_exists_2, h₂⟩ := computable_pair_implies_bound_hypothesis h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add hD hD) (number_field_discriminant_height_bounds.prime_ideal_containment_set.add hD' h_k_exists_2),
      combined_height_bound_existence_computable_enumeration_number_fields (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := height_bound_family_with_divisibility_existence (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := existence_computable_covering_pair h
    exact ⟨_, hL.comp ((computable_matrix_quadratic_forms_2 hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end abelian_variety_height_bounds
