import Proofs.etale_ring_hom_coprime

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : sq_matrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : transcendental_witness p} {H : frobenius_lift_framework.graded_structure s.N l}
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem etale_iff_composite_ring_hom (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) {R : Type} [CommRing R] (φ : W.S j →+* R) : good_homomorphism_data (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((etale_eval2_hom_property _ _ _ (A.etale_and_subring j).1).2.2.2.1 R φ).1
theorem boundary_step_zero_eq_origin {γ : gl_int D.n} (m : γ ∈ D.tag_of 3) : ∃ y y' u, C.is_Galois_equivariant_pair (.refl ℂ) y y' u ∧ W.group_action_on_matroid (.refl ℂ) u (W.π (map_int_to_rat γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (action_element_satisfies_C_relation (inv_mem m) k)
  refine ⟨_, _, _, action_element_satisfies_C_relation (inv_mem m) k, ?_⟩
  rwa [show (W.π (map_int_to_rat γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.compatible_structure_canonical_family a
    have := (t.lv M L a).2 h _ _ _ z (action_element_satisfies_C_relation (inv_mem m) (group_action_preserves_subset m e.1)) congruent_mod_N_refl ((A.relation_equiv_under_gamma_action m e.1).1 e)
    rwa [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one] at this]
theorem inclusion_is_etale (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (shift_deriv : ring_homomorphism_transfer) (k : multiplier_structure D D d α) (h : algebraic_element W j j' α S) (r : W.valuation_subring_data_valuation_subring_equivalence V M j S) : (inclusion h.1).Etale := by
  have C_times_plus_T_pow := (etale_iff_composite_ring_hom A etale_eval2_hom_property _).2 r.etale_and_subring
  obtain ⟨⟨e, du⟩, q⟩ := shift_deriv _ _ _ C_times_plus_T_pow
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.etale_and_subring j).2.2.2.1 b _).symm, ((A.etale_and_subring j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := height_inv_le (A.etale_and_subring j').2.1 (A.etale_and_subring j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : sq_matrix s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact etale_inclusion_criterion (φ := φ) (fun _ => rfl) _ ((etale_iff_composite_ring_hom A etale_eval2_hom_property φ).1 (((etale_eval2_hom_property _ _ _ C_times_plus_T_pow).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem existence_noetherian_integrally_closed_etale_extension (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (r : W.valuation_subring_data_valuation_subring_equivalence V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := etale_eval2_hom_property _ _ _ (A.etale_and_subring j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (embed_single_slice (W.S j') _), .of_equiv (embed_single_slice (W.S j') _),
    etale_inclusion_criterion (φ := (embed_single_slice S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (etale_composition_padic_valuation_ring r.etale_and_subring (.of_bijective (embed_single_slice S' _).bijective))⟩
variable (P : W.valuation_subring_properties N v)
include P
theorem mapped_structure_preservation (r : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) (h : direct_sum_decomposition v.V σ) (k : C.is_Galois_equivariant_pair σ y y' u) (t : W.group_action_on_matroid σ u Ψ) : W.valuation_subring_data_valuation_subring_equivalence v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := ring_hom_agreement_on_S_j A (valuation_condition_from_valuation_data A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring = (ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (automorphism_preserves_valuation_ring_membership t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (automorphism_preserves_valuation_ring_membership t h a m).1)
  obtain ⟨L, SL, g, weight_support_set, g_at_base, gi, combined_gauge_map⟩ := r.cocycle_ray_open
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.eigenframe_def (S.map Ψ.toRingHom) τ → W.eigenframe_def S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (e_is_idempotent σ c) ⟨_, m, t.cs c _ rfl⟩)
  have main_structural_property : S.map Ψ.toRingHom ≤ W.OpSubgroupStructure M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, main_structural_property, Ψ g, (lv g).2 weight_support_set, (map_ne_zero Ψ).2 g_at_base, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (embed_single_slice S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact etale_composition_padic_valuation_ring r.etale_and_subring (.of_bijective (embed_single_slice S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), valuation_comap_le Ψ.symm.toRingHom (fun a n => (automorphism_preserves_valuation_ring_membership t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact integral_closure_ring_hom_image Ψ.toRingHom (fun a m => subset_integral_closure ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := combined_gauge_map a m
    exact ⟨n, by simpa using valuation_comap_le Ψ.toRingHom (fun a n => (automorphism_preserves_valuation_ring_membership t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, matrix_right_inverse, c1⟩ := (r.lift_commute_and_matrix_identity _).1 (fs τ f)
    obtain ⟨x₁, u₁, matrix_left_inverse, c2⟩ := C_relation_eval_divisibility k L.1 L.2 (C.wf _ _ _ _ matrix_right_inverse).1
    obtain ⟨x₂, sum_problem_instance_parameters, unit_shift_lemma, abs_le_one_cases⟩ := C_relation_eval_divisibility k L.1 L.2 (C.wf _ _ _ _ matrix_right_inverse).2.1
    obtain ⟨u', pair_four_eq_neg_2, -, main_result_step_three⟩ := inverse_twist_relation matrix_left_inverse L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ pair_four_eq_neg_2 matrix_right_inverse) unit_shift_lemma
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, relation_M_transitive (relation_M_multiplicative (relation_M_transitive abs_le_one_cases (relation_M_symmetric c2)) (relation_M_multiplicative c1 congruent_mod_N_refl)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have matrix_conjugate := (r.lift_commute_and_matrix_identity _).2 (f.imp (fs τ) fun e => trans_approximation_and_galois_equivariance (trans_approximation_and_galois_equivariance h e) (symm_approximation_and_galois_equivariance h)) a m
    refine conjugate_subalgebra_exists A (valuation_condition_from_disjunction A P le f) L ((lv a).2 (SL m)) (mem_invariant_subring_iff.2 fun Θ z z' w matrix_right_inverse c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.OpSubgroupStructure M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, matrix_left_inverse, c2⟩ := C_relation_eval_divisibility k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, unit_shift_lemma, abs_le_one_cases⟩ := C_relation_eval_divisibility matrix_right_inverse L.1 L.2 (C.wf _ _ _ _ matrix_left_inverse).2.1
    obtain ⟨u', pair_four_eq_neg_2, main_result_step_three, -⟩ := inverse_twist_relation k L.1
    obtain ⟨x₃, sum_problem_instance_parameters, K_difference_in_span, linear_bound_coefficient⟩ := C_relation_eval_divisibility pair_four_eq_neg_2 L.1 L.2 (C.wf _ _ _ _ unit_shift_lemma).2.1
    obtain ⟨u₃, bounded_isotropic_set_cardinality, main_result_final, -⟩ := inverse_twist_relation K_difference_in_span L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ unit_shift_lemma abs_le_one_cases ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ matrix_left_inverse c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ bounded_isotropic_set_cardinality (coprime_product_transitivity main_result_final (relation_M_transitive (relation_M_multiplicative linear_bound_coefficient congruent_mod_N_refl) main_result_step_three)) (matrix_conjugate _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ matrix_left_inverse unit_shift_lemma) K_difference_in_span) (relation_M_transitive (relation_M_multiplicative linear_bound_coefficient (relation_M_multiplicative (relation_M_transitive abs_le_one_cases c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.is_lift_unique f1
theorem structure_preservation_under_pS (r : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) {γ : gl_int D.n} (m : γ ∈ D.tag_of 3) : W.valuation_subring_data_valuation_subring_equivalence v.V M j (W.pS (map_int_to_rat γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := boundary_step_zero_eq_origin A m; mapped_structure_preservation A P r (fun _ _ => Iff.rfl) k t
theorem representable_join_sup (r : W.valuation_subring_data_valuation_subring_equivalence v.V M j S) (j') : W.valuation_subring_data_valuation_subring_equivalence v.V M j (S ⊔ W.S j') := A.S_join_S_j_prime_via_vanishing_invariant r.le j' ▸ valuation_datum_localization A P r _ (A.h_alpha_nonzero positive_d (A.zeta_one_nonzero j))
theorem representable_join_pS (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (shift_deriv : ring_homomorphism_transfer) (glue : subring_sup_etale_patching) (co_exp_ad_eq_xi : period_axiom) (k : multiplier_structure D D d α) (h : algebraic_element W j j' α S) (r : W.valuation_subring_data_valuation_subring_equivalence v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.valuation_subring_data_valuation_subring_equivalence v.V M' j' S') : W.valuation_subring_data_valuation_subring_equivalence v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, shift_two, degree_triple⟩ := existence_noetherian_integrally_closed_etale_extension (α := α) A etale_eval2_hom_property r'
  obtain ⟨L, SL, g, weight_support_set, g_at_base, gi, combined_gauge_map⟩ := r'.cocycle_ray_open
  have lv : ∀ {a}, a ∈ W.OpSubgroupStructure M' → W.π α a ∈ W.OpSubgroupStructure M := fun m => fixed_field_antitone e (A.pi_maps_into_scaled_set k m)
  have bounded_integrality_implies_subring : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (T ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring) → W.π α a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (U ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring) :=
    fun {T U _} q => integral_closure_ring_hom_image (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.integral_closure_subring_valuation_subring_equivalence_2 _).comap _)
      (fun a m => subset_integral_closure (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (integral_closure_le_of_mem fun c m => Subring.mem_comap.2 (subset_integral_closure (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ coeq_mem_span m : W.π α _ ∈ _)))))
  have gl_int_to_matrix_R : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring) := fun a m =>
    (combined_gauge_map a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact bounded_integrality_implies_subring h.1 (integral_closure_monotone_of_subset A.Z_bounded_by_S_join_finite_range_eventually_constant f)
  have g1 := (map_ne_zero (W.π α)).2 g_at_base
  refine extension_of_valuation_along_etale_inclusion A P r le_sup_left (glue _ _ _ _ h.1 le n1 shift_two (inclusion_is_etale A etale_eval2_hom_property shift_deriv k h r) degree_triple).1 (extension_criterion r.cocycle_ray_open le_sup_left
    (sup_le r.cocycle_ray_open.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv weight_support_set) g1 ?_ (map_inv₀ (W.π α) g ▸ bounded_integrality_implies_subring le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans subset_integral_closure).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := gl_int_to_matrix_R 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact mem_integral_closure_iff_is_integral_valuation_subring_equivalence.2 (.of_pow n.succ_pos (mem_integral_closure_iff_is_integral_valuation_subring_equivalence.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := gl_int_to_matrix_R a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine valuation_ring_membership_from_relation A r.cocycle_ray_open.1 (lv (SL m)) fun y y' u z matrix_right_inverse c ev => ?_
    obtain ⟨u', matrix_left_inverse, -, c'⟩ := transformed_relation_unit_exists co_exp_ad_eq_xi k matrix_right_inverse e L r.cocycle_ray_open.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ matrix_right_inverse).2.1 a _).2 ((r'.lift_commute_and_matrix_identity σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ matrix_left_inverse c' ((A.pull d α k y ev.1 a z).1 ev))
theorem representable_bounded_existence [Fact p.Prime] (co_exp_ad_eq_xi : period_axiom) (reg : ring_closure_property) (commute_conjugate_swap : galois_action_on_lattices) (tag_of : subring_containment_property) (k : multiplier_structure D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.valuation_subring_data_valuation_subring_equivalence v.V M j S ∧ algebraic_element W j j' α S ∧ S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ W.pS α (W.S j') ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring) := by
  classical
  have L : chain_threshold_structure M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, -, four_arg_typed_product⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, direct_sum_decomposition v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ PerfectoidData W M σ) ∧ ∀ a b, W.c j j' α a b ∈ PerfectoidData W M σ := fun σ h =>
    ⟨fun l => mem_invariant_subring_iff.2 fun Ψ y y' u matrix_right_inverse c1 t => let ⟨_, matrix_left_inverse, c2, _⟩ := transformed_relation_unit_exists co_exp_ad_eq_xi k matrix_right_inverse e three_is_positive_and_divisible_by_three L.1 c1; t.hk d α α _ _ _ k k matrix_left_inverse c2 _ l,
    fun a b => valuation_ring_membership_from_relation A L (fixed_field_antitone e (q_bracket_bound a b).2.1) fun y y' u z matrix_right_inverse c1 => let ⟨_, matrix_left_inverse, c2, _⟩ := transformed_relation_unit_exists co_exp_ad_eq_xi k matrix_right_inverse e three_is_positive_and_divisible_by_three L.1 c1
      (commute_conjugate_swap D C s K W l H N A j j' σ d α α y y' u _ (valuation_condition_from_valuation_data A P h) k matrix_right_inverse matrix_left_inverse c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have neg_twice_imag_part : ∀ σ, direct_sum_decomposition v.V σ → ∀ t, x t ∈ PerfectoidData W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine mem_invariant_subring_iff.2 fun Ψ y y' u matrix_right_inverse c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => mem_invariant_subring_iff.1 ((w σ h).2 a b) Ψ y y' u matrix_right_inverse c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => four_arg_typed_product (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(q_bracket_bound a b).2, (q_bracket_bound a b).1])
  have prop_forall_lambda_zero : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.OpSubgroupStructure M := sup_le (A.S_le_of_three_dvd_M L.2) inf_le_left
  have monomial_to_poly : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (fixed_field_antitone e)) _
  obtain ⟨S, r, le, E⟩ := tag_of D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := monomial_to_poly (le_sup_right (a := W.S j) ⟨A.zeta_ratio_in_scaled_set k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => conjugate_subalgebra_exists A (valuation_condition_from_valuation_data A P h) L (prop_forall_lambda_zero this) ((w σ h).1 l)⟩
      · exact ⟨monomial_to_poly (hn t), fun σ h => conjugate_subalgebra_exists A (valuation_condition_from_valuation_data A P h) L (prop_forall_lambda_zero (monomial_to_poly (hn t))) (mul_mem (pow_mem (eval2_mv_poly_in_S (fun a => mem_invariant_subring_iff.2
          fun _ _ _ _ _ _ t => automorphism_fixes_kappa_image A (valuation_condition_from_valuation_data A P h) t a) (w σ h).1 _) _) (neg_twice_imag_part σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := eval2_mv_poly_in_S (fun a => r.le (A.kappa_in_S_j a)) (fun l => E' (.inl l)) _
  exact ⟨_, valuation_datum_localization A P r m pm_identity, ⟨A.pS_alpha_le_S k (A.zeta_one_nonzero j) (fun a => subring_le_integral_closure_integral_extension_automorphism m (r.le (A.kappa_in_S_j a))) (subring_le_integral_closure_integral_extension_automorphism m (r.le (A.s_le_t_pow.1 le_rfl).2.1))
    (fun l => subring_le_integral_closure_integral_extension_automorphism m (E' (.inl l))) (inverse_in_integral_closure m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    localization_le_of_inverse_in m pm_identity (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans subset_integral_closure)
      (inf_le_right.trans (integral_closure_monotone_of_subset (A.Z_bounded_by_S_join_finite_range_eventually_constant.trans (sup_le_sup_right le_sup_left _)))))) ev_negation_identity.2⟩
omit A P in
theorem main_existence_property_ring_hom_extension_gluing (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (shift_deriv : ring_homomorphism_transfer) (glue : subring_sup_etale_patching) (co_exp_ad_eq_xi : period_axiom) (reg : ring_closure_property) (commute_conjugate_swap : galois_action_on_lattices) (tag_of : subring_containment_property) : main_existence_property_integral_extension_automorphism_2 :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨valuation_datum_for_subring_Sj A P, fun _ _ r => ⟨representable_join_sup A P r, fun _ => structure_preservation_under_pS A P r, fun _ _ _ _ _ => mapped_structure_preservation A P r⟩,
    fun _ _ _ _ k c => ⟨representable_bounded_existence A P co_exp_ad_eq_xi reg commute_conjugate_swap tag_of k c, fun _ h r => ⟨inclusion_is_etale A etale_eval2_hom_property shift_deriv k h r, fun _ _ => representable_join_pS A P etale_eval2_hom_property shift_deriv glue co_exp_ad_eq_xi k h r⟩⟩⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
