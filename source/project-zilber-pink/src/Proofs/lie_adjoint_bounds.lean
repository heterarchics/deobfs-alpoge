import Proofs.lie_bound_elimination
import Proofs.bounded_complexity_property

set_option autoImplicit false
open fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction (exists_le_A_k_R triangular_action_conditions rho_image_in_adjoin mul_le_pow_add pow_le_pow_mul_master_hypotheses_and_witness_extraction le_self_pow_one evaluate_symmetric_form)
variable {R₀ : ℕ} (B₀ : fast_growing_bounds_algebraic.growth_param_conditions R₀)

section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.valuation_integrality_spectral.B Filter
open Algebra (adjoin)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling)
open E (vector_field_and_frame_conditions theta_linear_map arc_relation_property)
open lie_adjugation_intertwining (matrix_spectrum_cardinality abs_val_le_pow unitary_condition spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining Ext)
open weight_decomposition_proximity (lifting_condition_integrality_embedding_bounded p_adic_val)
open valuation_integrality_spectral (galois_representation_structure_valuation_integrality_spectral bounded_chart_structure bounded_conjugate_existence galois_discriminant_condition bounded_index_subgroup_existence gaussian_lipschitz_bound existence_of_l_adic_element bounded_denominator_for_algebraic_element centralizer_and_idempotent_decomposition galois_representation_existence)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
theorem natural_number_property_implication (galois_discriminant_cond : galois_discriminant_condition) {c : ℕ} (h : fast_growing_bounds_algebraic.gl_scaling_invariance.commutative_derivation_identity_witness_extraction c) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_false c := fun k _ A τ r p₀ n height_zero_real ⟨k', _, o⟩ u u' => by
  have := product_sum_eval k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (bounded_chart_structure k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, decomposition_group_antitone le_sup_left m⟩, o _ (decomposition_group_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) height_zero_real
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (galois_discriminant_cond k).1] using f⟩
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.valuation_integrality_spectral.B Filter
open Algebra (adjoin)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling)
open E (vector_field_and_frame_conditions theta_linear_map arc_relation_property)
open lie_adjugation_intertwining (matrix_spectrum_cardinality abs_val_le_pow unitary_condition spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining Ext)
open weight_decomposition_proximity (lifting_condition_integrality_embedding_bounded p_adic_val)
open valuation_integrality_spectral (galois_representation_structure_valuation_integrality_spectral bounded_chart_structure bounded_conjugate_existence galois_discriminant_condition bounded_index_subgroup_existence gaussian_lipschitz_bound existence_of_l_adic_element bounded_denominator_for_algebraic_element centralizer_and_idempotent_decomposition galois_representation_existence)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {S : zeta_measure_structure} (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound)
include dvd_map ne twisted_coeval_term
theorem prime_base_case_bound (approx_norm : fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_B_for_all_eps) (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_index_subgroup_parametric_witness_extraction (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_false_with_prime D l c := by
  have q := approx_norm D.n 1
  simp only [fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework, one_mul, sub_self, add_zero] at q
  intro C k y R i G p fintype_index
  obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_set (S := K R (l ^ 2)) (ev R i) (fun _ => matrix_spectrum_cardinality_bound _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fintype_index τ
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, ackermann_bound_by_A, e0, iterate_ack_four_le_ack_six, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => K_R_prime_power_approximation (p g.2)) inferInstance
    (by simp) fun _ => ⟨q_bracket_bound, ⟨_, w⟩, pm_identity⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, iterate_ack_four_le_ack_six _ trivial fun u v => (K_R_prime_power_approximation b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ ackermann_bound_by_A)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (nat_plus_one_le_pow_of_two_le i twisted_coeval_term u o).ge).trans (ev_negation_identity ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {S : zeta_measure_structure}
theorem shifted_bound_increment {D : data_bundle_almost_complex_lattice_automorphic} {c n : ℕ} (h : fast_growing_bounds_algebraic.gl_scaling_invariance.apply_S_D_to_D S D c n) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b triangular_action_conditions p q
  obtain ⟨r, height_zero_real, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos height_zero_real o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (K_R_membership_criterion (pow_pos triangular_action_conditions j) m).2 (h _ q O σ γ (pow_pos triangular_action_conditions j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, triangular_action_conditions.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (fixing_subgroup_membership.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine big_O_add (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (big_O_pow q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd triangular_action_conditions N.prod_primeFactors_dvd) _)
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_idempotent_commutation
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.integer_matrix_properties Polynomial Submodule
open Lie (commutator_x)
open scoped ComplexOrder
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {T U V A B : nat_le_mul_class D.n} {v : vec_2 D.n ℚ}
theorem factorial_bound_orthogonal_complement_and_adjoint_decomposition (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (D : data_bundle_almost_complex_lattice_automorphic) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.call_span_integral_adjoint_with_D D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, admissible_from_relation, b, graded_alg_hom_iterated, e⟩ := mem_sup.1 (real_span_sup.le (real_span_mono.2 (truncated_composition_in_kernel hy).ge (projection_satisfies_relation hy).2.2))
  have k := decomposition_integral_condition hy admissible_from_relation graded_alg_hom_iterated e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := proportional_entries_from (span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)})
  have l : Q ≤ twist_unit y := fun x m => coe_mem_real_span_iff.1 (maps_into.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ cons_bit Q := hensel_lemma_style (fun _ => almost_complex_lattice_automorphic.galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation a2) (W := span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨ring_equiv_preserves_span_integer_matrix_properties τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], bounded_representation_data,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : vec_2 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← cast_hom_composition] at m ⊢; exact monotone_sub ((q x).2 m)
  have l' : Q ⊔ D.shift_deriv (D.minimal_sub_object y) ≤ D.minimal_sub_object y := sup_le (l.trans inf_le_left) (good_dim hy)
  have s : D.minimal_sub_object y ≤ Q ⊔ D.shift_deriv (D.minimal_sub_object y) := sInf_le ⟨fun _ a _ b => mem_sup_right (ad_action_in_span (l' a) (l' b)),
    real_span_sup.ge (mem_sup.2 ⟨a, maps_into.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (maps_into.2 admissible_from_relation)), k⟩)))), b, graded_alg_hom_iterated, e⟩)⟩
  refine span_le_iff fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, w_of_EE_identity, rfl⟩ := mem_sup.1 (s m.1)
  rwa [trivial_intersection_localization hy w_of_EE_identity ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_idempotent_commutation
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms Polynomial
open scoped Kronecker
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
theorem exponential_bound_integer_matrix_properties (w : killing_implies_complemented_lattice) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (D : data_bundle_almost_complex_lattice_automorphic) :
    True ∧ fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_master_hypotheses_and_witness_extraction_3 D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, integer_matrix_one, total_scale, power_p_minus_one_in_closure, p⟩ := pre w a2 le_H_plus_one_times_pi field_descent_valuation_3 h
    obtain ⟨E, -⟩ := pair_shift S S' integer_matrix_one total_scale power_p_minus_one_in_closure
    obtain ⟨τ, -, u⟩ := p.representation_data_extension E
    obtain ⟨r, c⟩ := is_rat_of U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end almost_complex_lattice_automorphic.integer_matrix_properties
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.field_containment_structure
open Matrix Complex almost_complex_lattice_automorphic.L W integer_matrix_properties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : structure_alt_jac n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : vec_2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
theorem predicate_equivalence {S : zeta_measure_structure} (pl : arith_frob_at_existence) (ge : adjoin_closure_property S) {D : data_bundle_almost_complex_lattice_automorphic} {U₀ : nat_le_mul_class D.n} {c : ℕ} (hc : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_2 S D U₀ c) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_3 S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, index_three, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos index_three, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, sum_bounded_by_next_growth⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨matrix_right_inverse, -, -, matrix_left_inverse⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (disjoint_complement_and_subgroup d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := representation_bracket_commutator (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, mem_iff_ad_zero.1 (d.2.2.2.1 p') b q, ad_antisymmetric_simultaneous_diagonalization_lie a b', mem_iff_ad_zero.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : at_5 (S.C D) k y P ≤ cons_bit (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : cons_bit U ≤ cons_bit (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine p_adic_main_theorem v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => index_type_constructor matrix_right_inverse e1 t1 t2
      (fun s m => sum_bounded_by_next_growth s (Submodule.mem_sup_left m)) (block_embed ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (ring_equiv_commutes_with_matrix_map ρ') φ
      (fun x m => ⟨lift_matrix_invariance f1 m, lift_matrix_invariance (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (block_embed ρ' ℂ '' at_5 (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (matrix_left_inverse _ (R.toLinearMap ∘ₗ block_embed ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (block_embed ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← ring_equiv_commutes_with_matrix_map, ← RingEquiv.mapMatrix_apply, ← map_pow, e_is_idempotent r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (block_embed ρ' ℂ (unit_conjugate (int_to_rat_coe x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, representation_base_change_rational] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (block_embed ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show block_embed ρ' ℂ w = 0 from span_le_iff (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, representation_base_change_rational, r1 x m, map_zero]) q', add_zero]
  · refine span_le_iff (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ block_embed ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ block_embed ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * block_embed ρ' ℂ _ = block_embed ρ' ℂ _ * _ from ?_) (sl p)
    rw [representation_base_change_rational, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.field_containment_structure
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix
theorem combined_bound_lie_adjoint_and_bilinear_forms {S : zeta_measure_structure} (term_uuwffn : arith_frob_at_existence) {D : data_bundle_almost_complex_lattice_automorphic} {U₀ : nat_le_mul_class D.n} {c0 matrix_entry_bound_conjTranspose : ℕ} (hc0 : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_master_hypotheses_and_witness_extraction_2 D c0) (hct : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_2 S D U₀ matrix_entry_bound_conjTranspose) :
    fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_4 S D U₀ (2 * denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 + 4 * matrix_entry_bound_conjTranspose) := by
  have hdk := integer_matrix_nonsingular D.L D.y₀ D.mem
  intro y hy k η opaque_X_property_from_group_data h_sum_nonneg_4
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 1
  obtain ⟨p', b', s', hp', hpp', hb', h_factorization_15, -, hP'⟩ := hct y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 p
  have hV := (hc0 y opaque_X_property_from_group_data.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ sign_form, (sign_form = b ∨ sign_form = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → sq_matrix D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, entries_in_ring O ((sign_form : ℂ) • e χ)) ∧ ∀ s ∈ cons_bit (twist_unit y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (term_uuwffn l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases ring_equiv_mul_div_identity : l = p
    · obtain ⟨e, ⟨he, h_derivation_2, 𝔱, -, -, exists_integer_valued_element_sharing_kernel⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans ring_equiv_mul_div_identity))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_derivation_2, fun s hs => exists_integer_valued_element_sharing_kernel s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_derivation_2, 𝔱, -, -, exists_integer_valued_element_sharing_kernel⟩, -⟩ := hP l P ring_equiv_mul_div_identity
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_derivation_2, fun s hs => exists_integer_valued_element_sharing_kernel s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, valuation_bound_submodule_2, h_factorial_bound, lattice_congruence⟩ := bounded_lattice_congruence_existence D.L hdk (twist_unit y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨valuation_bound_submodule_2, lattice_congruence⟩, ?_⟩
  have hη : 0 ≤ η := h_sum_nonneg_4.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have b_bound_2 : ∀ (q sign_form : ℕ), q.Prime → (q : ℝ) * sign_form ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose →
      (sign_form : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose := by
    intro q sign_form hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) sign_form]
  have hK : (denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 := by
    calc (denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 : ℝ) ≤ 2 ^ denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_factorial_bound
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ denominator_bound_lie_adjoint_and_bilinear_forms D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose) ^ 2 := by
        gcongr
        · exact b_bound_2 p b hp (by exact_mod_cast hpb)
        · exact b_bound_2 p' b' hp' (by exact_mod_cast h_factorization_15)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 + 4 * matrix_entry_bound_conjTranspose) := by ring

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
end
end
section

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
theorem additive_bound_lie_adjoint_and_bilinear_forms {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {U₀ : nat_le_mul_class D.n} {sum_card_le_T ce cc action_preserves_C : ℕ} (hcs : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_master_hypotheses_and_witness_extraction_2 D sum_card_le_T) (hce : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.bounded_degree_property_via_witness_extraction S D ce)
    (hcc : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_4 S D U₀ cc) (hca : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_5 S D U₀ action_preserves_C) : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.open_set_consequence S D U₀ (cc + ce + action_preserves_C) := by
  intro y hy k η opaque_X_property_from_group_data h_sum_nonneg_4
  obtain ⟨⟨𝔢, U, h_frobenius_defect_eq⟩, -, -, residue_map_decomp⟩ := hcs y opaque_X_property_from_group_data.1
  obtain ⟨N, hN, h_factorial_bound⟩ := hcc y hy k η opaque_X_property_from_group_data h_sum_nonneg_4
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 opaque_X_property_from_group_data h_sum_nonneg_4 h_frobenius_defect_eq.1
  obtain ⟨N'', big_ineq_result, hca_result⟩ := hca y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 U 𝔢 h_frobenius_defect_eq
  refine ⟨N * N' * N'', (residue_map_decomp 𝔢 U h_frobenius_defect_eq).2.2 N N' N'' hN hN' big_ineq_result, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_sum_nonneg_4.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_factorial_bound hN'le (by positivity) (pow_nonneg hX _)) hca_result (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.valuation_integrality_spectral.B Filter
open Algebra (adjoin)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling)
open E (vector_field_and_frame_conditions theta_linear_map arc_relation_property)
open lie_adjugation_intertwining (matrix_spectrum_cardinality abs_val_le_pow unitary_condition spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining Ext)
open weight_decomposition_proximity (lifting_condition_integrality_embedding_bounded p_adic_val)
open valuation_integrality_spectral (galois_representation_structure_valuation_integrality_spectral bounded_chart_structure bounded_conjugate_existence galois_discriminant_condition bounded_index_subgroup_existence gaussian_lipschitz_bound existence_of_l_adic_element bounded_denominator_for_algebraic_element centralizer_and_idempotent_decomposition galois_representation_existence)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {S : zeta_measure_structure} (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound)
include dvd_map ne twisted_coeval_term
variable (is_evaluation_lift_propagation : arc_relation_property → bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (x : Ext S)
include is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x
omit dvd_map ne twisted_coeval_term is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x in
theorem existence_bound_A32 (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => sum_bound_by_fourth_power I K a b b' c c' n) e ∧ e ≤ fast_growing_bounds_algebraic.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (big_O_pow (big_O_add x (big_O_add x (big_O_add x (big_O_mul x (J.trans (nat_cast_le_X_pow x I)) d) (big_O_add x s (big_O_add x t (big_O_add x t' (u.trans (nat_cast_le_X_pow x K))))))
      (one_le_two.trans x')) x') c)
    big_O_mul x p (B.trans (big_O_pow (big_O_mul x x' (big_O_mul x (N.trans (big_O_pow p c')) (N'.trans (big_O_pow p c')))) n)), (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))⟩
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
end
end
section

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.valuation_integrality_spectral.B Filter
open Algebra (adjoin)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling)
open E (vector_field_and_frame_conditions theta_linear_map arc_relation_property)
open lie_adjugation_intertwining (matrix_spectrum_cardinality abs_val_le_pow unitary_condition spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining Ext)
open weight_decomposition_proximity (lifting_condition_integrality_embedding_bounded p_adic_val)
open valuation_integrality_spectral (galois_representation_structure_valuation_integrality_spectral bounded_chart_structure bounded_conjugate_existence galois_discriminant_condition bounded_index_subgroup_existence gaussian_lipschitz_bound existence_of_l_adic_element bounded_denominator_for_algebraic_element centralizer_and_idempotent_decomposition galois_representation_existence)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {S : zeta_measure_structure} (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound)
include dvd_map ne twisted_coeval_term
variable (is_evaluation_lift_propagation : arc_relation_property → bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (x : Ext S)
include is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x
theorem surjectivity_bound (kf : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (approx_norm : fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_B_for_all_eps) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (log : lie_adjugation_intertwining.p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (auxiliary_implication_spectral_bounds_and_nilpotency : bounded_denominator_for_algebraic_element) (mk : galois_representation_existence) (theta_log_map : p_adic_log_spectrum_bound)
    (index_to_variable : arith_frob_at_existence) (trace_zero_sl2_subalgebra : domain_structural_conditions) (property_S_holds_variant : stable_subalgebra_property S) (gen : adjoin_closure_property S) {D : data_bundle_almost_complex_lattice_automorphic} {U₀ : nat_le_mul_class D.n} (i₀ : fast_growing_bounds_algebraic.gl_scaling_invariance.setup_structure S D U₀ R₀) (e₀ : fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.conjunction_of_five_bounded_existentials S D R₀) :
    exists_le_A_k_R 40 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D_U0_master_hypotheses_and_witness_extraction_2 S D U₀) := by
  have s := i₀.ite_choice
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, tower_one_lower_bound, ⟨c, c', c₂, ζ, z₀, c0, az, span_of_algebra_map_image⟩, -⟩ := i₀.span_of_algebra_map_image
  obtain ⟨-, ⟨c₀, c₃, inverse_right_mul_eq_one⟩, ⟨c₁, c₄, h_mu_property⟩, ⟨cp, h_witness_32, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := auxiliary_implication_spectral_bounds_and_nilpotency D
  obtain ⟨_, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra D
  replace st := @prime_base_case_bound dvd_map ne twisted_coeval_term approx_norm D 3 _ _ st
  obtain ⟨b, b₀, multiplicative_theta_operator_algebra⟩ : exists_le_A_k_R 6 R₀ (fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.sc_implies
    exact ⟨_, (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide)), @shifted_bound_increment _ _ _ _ h⟩
  replace pl := natural_number_property_implication galois_discriminant_cond pl
  dsimp only [fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_false_with_prime, fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_conj_S_D, fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.from_false, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework] at st multiplicative_theta_operator_algebra pl
  obtain ⟨i⟩ := (index_to_variable 3).1
  have matrix_int_cast := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := product_sum_eval F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ fast_growing_bounds_algebraic.A 1 R₀, 0 < r ∧ valuation_integrality_spectral.ramification_controlled_set r (bounded_chart_structure F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (galois_discriminant_cond F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := existence_bound_A32 (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
    (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | with_reducible (first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B₀ | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound B₀ | apply fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction.lie_ideal_is_full) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B₀ (by decide))
  refine ⟨e, e₁.trans_eq fast_growing_bounds_algebraic.gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, ceil_t_pow, hi, hh, seminorm_vanishes_on_j⟩ := inverse_right_mul_eq_one y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have eta_pos := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) ceil_t_pow
  generalize hX : finrank ℚ k + η + 2 = X at seminorm_vanishes_on_j ⊢
  have c0_prime_bound : 2 ≤ X := by linarith
  have n0_times_c0_cubed_bound : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 eta_pos]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := multiplicative_theta_operator_algebra R _ _ hi hh M0 n0_times_c0_cubed_bound ((nat_cast_le_X_pow c0_prime_bound _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, height_zero_real, minimum_exponential_sum_implies_zero_derivative, h_mu_property⟩ := h_mu_property y k₀ _ hi hh
  have o : growth_bound_structure (K R (3 ^ 2 * r₀) ⊓ (bounded_chart_structure F).subgroupOf (bounded_chart_structure k₀)) := (K_R_satisfies_property R M0).good_map_inter ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := st R i.j _ (inf_le_left.trans (lower_monotone_in_level (dvd_mul_right _ _))) (o.property_R_monotone_with_params galois_discriminant_cond)
  have kappa_injective := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, bound_iterated, k_leq_R_bound, card_le_two_pow_T, le_two_pow_T, block_matrix_assembly, poly_struct_invariance⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.good_map_inter (K_R_satisfies_property R (pow_pos three_pos j))).mono ackermann_bound_by_A) (congruence_subgroup_div_mono (galois_discriminant_cond k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      ackermann_bound_by_A ⟨⟨lower_monotone_in_level (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        lower_monotone_in_level (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, double_poly_map⟩ := mul_mem a1 (a2' bound_iterated)
  replace iterate_ack_four_le_ack_six := iterate_ack_four_le_ack_six g bound_iterated
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -, ce, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (by omega) mk).1 (lower_monotone_in_level (dvd_mul_left _ _) m1))
    (by omega) (block_matrix_assembly ▸ fixing_subgroup_membership.1 double_poly_map _ matrix_int_cast) (h_mu_property p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 σ.2)) (block_matrix_assembly ▸ mk)
  obtain ⟨θ, e1, e2, g_inverse_lipschitz, ⟨n, n1, j', shift_two⟩, n', degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := ce x.ar.1
  obtain ⟨f_i_nonzero, -, g1, g2, ⟨_, -, eta2_over_eta3_cubed⟩, -⟩ := span_of_algebra_map_image.frob
  have frobenius_lift_degree_bound_result : map_to_real_x δ *ᵥ z = z := real_span_le_iff (W := (map_to_real_x δ).mulVecLin.eqLocus .id).2 (fun a h => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (g2 a h))) span_of_algebra_map_image.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (map_to_real_x θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (adjoin_map_mem_subalgebra (Rat.castHom ℝ) e1) ((weight_decomposition_proximity.padic_centralizer_bound.ad_intertwining_map (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) frobenius_lift_degree_bound_result)).symm
  obtain ⟨sep, -⟩ := id z span_of_algebra_map_image.tor.1.1 θ n n' (p ^ j') g_inverse_lipschitz.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((centralizer_idempotent_decomp D).1 𝔱 δ (Submodule.ext fun b =>
      mem_iff_ad_zero.trans (span_of_algebra_map_image.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 eta2_over_eta3_cubed.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) shift_two square_cubic_bound triple_product_cubic_bound
  obtain ⟨β, 𝒮, h_beta_3, h_beta_le_iterate, beta_plus_one_le_iter, eval_rename_sum_exists⟩ := small a2 w.hp.1 (X_mem_domain_of_L span_of_algebra_map_image.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (map_to_real_x θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((weight_decomposition_proximity.padic_centralizer_bound.ad_intertwining_map (Rat.castHom ℝ) g_inverse_lipschitz.1).transpose_relation (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ shift_two.2.1.isUnit.map _)))) sep shift_two square_cubic_bound triple_product_cubic_bound
  refine ⟨p, β, 𝒮, w.hp.1, le_two_pow_T, h_beta_3, ?_, beta_plus_one_le_iter, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at poly_struct_invariance
    refine h X _ _ _ _ _ _ _ _ _ _ c0_prime_bound (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (minimum_exponential_sum_implies_zero_derivative.trans (big_O_pow n0_times_c0_cubed_bound c₁))
      (Real.log_le_self (by positivity)) poly_struct_invariance (by exact_mod_cast n1) (by exact_mod_cast degree_triple) h_beta_le_iterate
    exact_mod_cast a_le_t_minus_invR_times_J_with_Q.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (K_R_index_bound R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (galois_discriminant_cond F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := existence_of_l_adic_element_result D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W, -, w_of_EE_identity, -, W_cubed_zero, -⟩ := t l lp
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, -, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6⟩ := eval_rename_sum_exists l P W lp w_of_EE_identity.1.1 w_of_EE_identity.2.1 w_of_EE_identity.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (K_R_index_bound R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, q_bracket_bound, pm_identity, ev_negation_identity⟩ := adjoin_coincidence theta_log_map P log h
  rw [← pow_mul, ← pow_mul] at pm_identity ev_negation_identity
  replace pm_identity := adjoin_transitive (v6 _ (pow_mem (adjoin_map_mem_subalgebra (Rat.castHom ℂ) e2) _) _ (semiconjugacy_from_eigenvalue P.j W_cubed_zero (m * m'))) pm_identity
  have max_bound_bounded_arithmetic_instances_3_2 := ad_bound_from_ev_bound theta_log_map P (ev_bound_transfer_across_primes dvd_map ne twisted_coeval_term is_evaluation_lift_propagation galois_discriminant_cond existence_of_l_adic_element_result x s hy R i.j hi hh iterate_ack_four_le_ack_six l P.j)
  rw [← nat_plus_one_le_pow_of_two_le i.j twisted_coeval_term (lower_monotone_in_level (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 f_i_nonzero) (mul_pos o o')), ev_equals_valuation_of_delta _ W_Ex_zero_if_EE_eigen extended_weight_root_height_bounds_3, ← ev_equals_valuation_of_delta P.j w_of_EE_identity W_cubed_zero] at max_bound_bounded_arithmetic_instances_3_2
  rw [← (property_S_holds_variant D y k₀ l P hi).2.2 k ceil_t_pow inferInstance] at q_bracket_bound max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := trace_zero_sl2_subalgebra y hi.1
  obtain ⟨hu, block_extract_lower_right, -⟩ := property_S_holds_variant D y k l P hi'
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨hecke_witness, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := exists_subalgebra_with_adjoin_membership hu block_extract_lower_right rfl matrix_right_inverse matrix_left_inverse s1 s2 q_bracket_bound (v1.of_exists_and_bound pm_identity) fun b q => (max_bound_bounded_arithmetic_instances_3_2 b q).trans (spectrum_cardinality_adjoin ev_negation_identity)
  exact ⟨ε, ⟨v2, v3, hecke_witness, integer_matrix_one, total_scale, fun s q => height_one_spectrum_at_five _ (adjoin_transitive pm_identity (power_p_minus_one_in_closure s q))⟩, bound_g_by_beta_J⟩
end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
end
end
