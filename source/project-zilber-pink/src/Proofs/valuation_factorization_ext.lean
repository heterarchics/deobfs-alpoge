import Proofs.approximation_properties

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.C.submodule_join_and_sequence
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C)
open M (variable_radius_two galois_analytic_division_framework closure_under_transitivity)
variable {F : ℕ → ℕ} {T : structure_equiv_lift} {ξ x : T.X}
theorem for_all_F_S {f c c'} (v : Val ⊥ ξ f c') {g h : T.R} (e : T.φ f * T.ι g = T.ι h) (n : T.ev x g ≠ 0) (k : c * T.ev x g = T.ev x h) :
    Val ⊥ x f c := by
  obtain ⟨j, A, -, B, -, a, b, e_base_sequence, e1, -⟩ := v
  have fx : ∀ f, f ∈ T.span_implies ⊥ := fun f γ q => by rw [Subgroup.mem_bot.1 q, map_one]; rfl
  have e2 : ∀ d, T.φ f * T.ι ((T.indicator_nnreal_module_map_teichmuller g).coeff d) = T.ι ((T.indicator_nnreal_module_map_teichmuller h).coeff d) := fun d => by
    have := congrArg (fun r => T.ι ((T.indicator_nnreal_module_map_teichmuller r).coeff (d + j))) (show g * A = h * B from local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, map_mul, ← e, ← e1]; ring))
    simp only [map_mul, structure_equiv_lift.graded_map_of_graded_component a, structure_equiv_lift.graded_map_of_graded_component b, Polynomial.coeff_mul_monomial, ← e1] at this
    exact mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 fun z => e_base_sequence (by rw [z, map_zero])) (Eq.trans (by ring) this)
  obtain ⟨d, -, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Polynomial.eval₂_eq_sum_range _ _).symm.trans
    ((structure_equiv_lift.graded_map_eval_spec g x 1).trans (by rw [one_smul]))).trans_ne n)
  refine ⟨d, _, fx _, _, fx _, structure_equiv_lift.graded_map_coeff_is_graded h d, structure_equiv_lift.graded_map_coeff_is_graded g d, left_ne_zero_of_mul q, e2 d, mul_right_cancel₀ n ?_⟩
  rw [mul_right_comm, k, ← map_mul, ← map_mul]
  exact congrArg _ (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, map_mul, ← e, ← e2]; ring))
variable (g : fast_growing_structure F) (r1 : closure_under_transitivity F)
include g r1

theorem valuation_implies_property_preservation (va : main_axiom_system) (height_data_distance : M.ring_homomorphism_transfer F) : property_preservation (iterate_99 F) := by
  intro T m R m0 ξ ε gp n a i f inverse_map_roundtrip h
  obtain rfl := a.hn
  obtain ⟨e, he, hε⟩ := exists_ring_hom_extending_ev gp
  have : sc_reaches_class (sc_from_growth g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : sc_reaches_class (sc_from_growth g m0.1) T.k 0 := ⟨m0.2.2.2.2.1⟩
  have t : ∀ b, triangular_group_structure ℂ ((sc_from_growth g m0.1).tower_10_pow_100 10) (variable_radius_two m ξ) (e (T.φ (a.t b))) := fun b => by
    rw [(a.ht b).1, map_div₀, he, he]; exact analytic_at_succ_div (s := sc_from_growth g m0.1) r1 (relation_component_wise _) (relation_component_wise _)
  have v0 : T.atom_2 a.t ≠ 0 := right_ne_zero_of_mul ((m.jac a.I a.t fun b => (a.ht b).1).symm.trans_ne
    ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 fun z => inverse_map_roundtrip (by rw [z, mul_zero, map_zero])))
  have v1 : T.atom_2 (Function.update a.t i f) = T.atom_2 a.t * T.φ (a.d i f) ^ T.k := by
    have : (of fun p b => T.d p (Function.update a.t i f b)) = (of fun p b => T.d p (a.t b)) * updateCol 1 i fun j => a.d j f :=
      Matrix.ext fun p b => ((((va T).2.2 m _).2 a).1 _ _).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Eq.trans (by
        rw [Function.update_apply]; split_ifs; exacts [rfl, (a.ht b).2 j]) updateCol_apply.symm))
    simp only [structure_equiv_lift.atom_2, this, det_mul, ← cramer_apply, cramer_one, Module.End.one_apply, mul_pow, map_mul, map_pow, mul_assoc]
  have := height_data_distance T m _ (monotone_in_ring_extension m0 ((sc_from_growth g m0.1).up (i := 0) (j := 10))) ξ e a.t (Function.update a.t i f) gp.1 he (sparse_quadratic_pointwise_iff fun b => approximable_pair (t b) (by
    rw [Function.update_apply]; split_ifs; exacts [hε f ▸ boundedness_monotone_in_radius h ((sc_from_growth g m0.1).up (i := 0)), t b]))
  rw [v1, mul_div_cancel_left₀ _ v0, map_pow, hε] at this
  exact boundedness_monotone_in_radius (analytic_at_succ_power (s := sc_from_growth g m0.1) (k := 11) r1 T.kpos (boundedness_monotone_in_radius this ((sc_from_growth g m0.1).bounded_succ_instance 10).ge)) ((sc_from_growth g m0.1).up (j := 99))

theorem field_condition_implies_finite_set_extension (en : M.main_conclusion_algebraic_characterization F) (product_at_index_definition : M.evaluation_range_property F) : finite_set_extension_localization_algebraic_transfer (iterate_99 F) := by
  intro T m R m0 ξ ε gp ι _ f c h
  classical
  obtain ⟨e, he, hε⟩ := exists_ring_hom_extending_ev gp
  replace h : ∀ i, triangular_group_structure ℂ R (variable_radius_two m ξ) (ε (f i)) := fun i _ => h (i, ())
  choose P p1 p2 u two_pow_le_ack_three using fun i => lead (m := m) he (ω := T.φ (f i)) (hε (f i) ▸ h i)
  have : sc_reaches_class (sc_from_growth g m0.1) (Fintype.card m.κ) 0 := ⟨m0.2.1⟩
  have : sc_reaches_class (sc_from_growth g m0.1) (Fintype.card ι) 0 := ⟨c⟩
  have e1 : ∀ i, ε (f i) * T.ev ξ (aeval m.z (P i)) = T.ev ξ (u i) := fun i => by rw [← hε, ← he, ← he, ← map_mul, two_pow_le_ack_three]
  have t : ∀ i, triangular_group_structure ℂ ((sc_from_growth g m0.1).tower_10_pow_100 9) (variable_radius_two m ξ) (T.ev ξ (aeval m.z (P i))) := fun i => boundedness_monotone_in_radius (single_generator_satisfies_condition m0.1 m0.2.1
    (P := map (algebraMap algebraic_closure_Q_in_C ℂ) (P i)) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p1 i).1, fun α => by
      rw [coeff_map]; exact K.P.algebraic_element_preserved_forward _ ((p1 i).2 α)⟩ (constant_polynomial_valuation (alpha_k_is_integer (Int.ofNat_le.2 (K.P.iterate_R_ge_two m0.1 (k := 1))) (K.P.iterate_R_ge_two m0.1))) (by simp)
        (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)) (infl_bound_via_A g (n := 9) (by omega) R)
  have G := product_at_index_definition T m _ (monotone_in_ring_extension m0 ((sc_from_growth g m0.1).up (i := 0) (j := 11))) (ι ⊕ ι) (Sum.elim (fun i => aeval m.z (P i)) u) (count_in_set _ _ _) fun i =>
    property_monotone_in_R_weight_approximation_proportionality_4 ((en T m _ (monotone_in_ring_extension m0 ((sc_from_growth g m0.1).up (i := 0) (j := 10))) _).1 ξ gp.1 (by
      cases i with
      | inl i => exact boundedness_monotone_in_radius (t i) (sc_from_growth g m0.1).up
      | inr i => rw [Sum.elim_inr, ← e1]; exact analytic_at_succ_mul (s := sc_from_growth g m0.1) r1 (boundedness_monotone_in_radius (h i) ((sc_from_growth g m0.1).up (i := 0))) (t i))) ((sc_from_growth g m0.1).bounded_succ_instance 10).ge
  obtain ⟨S, G, hS⟩ : ∃ S : (m.κ → ℂ) × (ι ⊕ ι → ℂ) → Prop, complex_invariance (F ((sc_from_growth g m0.1).tower_10_pow_100 11)) S ∧ ∀ w, S w ↔ ∃ x, (variable_radius_two m x, fun i =>
    T.ev x (Sum.elim (fun i => aeval m.z (P i)) u i)) = w := ⟨_, G, fun _ => Iff.rfl⟩
  refine ⟨fun v => ∃ w : (m.κ → ℂ) × (ι ⊕ ι → ℂ), S w ∧ ∀ i, w.2 (.inl i) ≠ 0 ∧ v i * w.2 (.inl i) = w.2 (.inr i), ?_,
    ⟨_, (hS _).2 ⟨ξ, rfl⟩, fun i => ⟨(map_ne_zero_iff _ gp.1).2 (p2 i), e1 i⟩⟩, fun v ⟨w, q, k⟩ => ?_⟩
  · have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_growth g m0.1
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_growth g m0.1) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer G ((sc_from_growth g m0.1).bounded_succ_instance 11).ge)).comp
    exact bounded_equivalence_monotone (sc_from_growth g m0.1) 99
  · obtain ⟨x, rfl⟩ := (hS _).1 q
    exact ⟨x, fun i => for_all_F_S (gp.2 _) (two_pow_le_ack_three i) (k i).1 (k i).2⟩

theorem entropy_bound_function (va : main_axiom_system) (en : M.main_conclusion_algebraic_characterization F) (gamma_existence_2 : property_preservation F) : bilinear_evaluation_property (iterate_99 F) := by
  intro T m R m0 ξ ε gp D o K μ ψ n a a' c c' γ π span_of_algebra_map_image h hp log2_color_count inverse_map_roundtrip _
  obtain ⟨e, he, hε⟩ := exists_ring_hom_extending_ev gp
  obtain ⟨π₀, p, -⟩ := (va T).2.1 γ
  have perm_cond_apply : ∀ f, ψ (π₀ f) = π (ψ f) := fun f => let ⟨_, q, k⟩ := span_of_algebra_map_image.pull γ π₀ p; (k f).trans (automorphism_agrees_on_element q hp _)
  choose r hr using fun i => projection_is_surjective va p (a.t i)
  obtain ⟨s, sF, norm_at_infty, a2, h_shift_result⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.tower_10_pow_100 k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ s.tower_10_pow_100 99 = iterate_99 F R :=
    ⟨sc_from_growth g m0.1, rfl, fun _ => (sc_from_growth g m0.1).up (i := 0), infl_bound_via_A g (n := 1) (by omega), rfl⟩
  subst sF
  have : sc_reaches_class s (Fintype.card m.κ) 0 := ⟨m0.2.1.trans (norm_at_infty 0)⟩
  have : sc_reaches_class s n 0 := ⟨a.hn.trans_le (m0.2.2.2.1.trans (norm_at_infty 0))⟩
  have left_kernel_of_one_minus_eps : ∀ b i, ψ (a.d i (π₀ (a'.t b))) = c.δ i ((pull c' (group_element_matrix_unit_determinant γ) hp).t b) := fun b i => by rw [((h i).2.2 _).1, perm_cond_apply, (h b).2.1]; rfl
  have hY : ∀ i j, ψ (π₀ (a'.d j (r i))) = (pull c' (group_element_matrix_unit_determinant γ) hp).δ j (c.t i) := fun i j => by
    rw [perm_cond_apply, ((h j).2.2 _).2, ← conjugate_derivation_eval, ← perm_cond_apply, hr, (h i).1]; rfl
  have d : ∀ k i f, triangular_group_structure ℂ (s.tower_10_pow_100 k) (variable_radius_two m ξ) (ε f) → triangular_group_structure ℂ (s.tower_10_pow_100 (k + 1)) (variable_radius_two m ξ) (ε (a.d i f)) := fun k i f q =>
    s.bounded_succ_instance k ▸ gamma_existence_2 T m _ (monotone_in_ring_extension m0 (norm_at_infty k)) ξ ε gp n a i f inverse_map_roundtrip q
  have transpose_J_fromRows_identity : ∀ b i, triangular_group_structure ℂ (s.tower_10_pow_100 12) (variable_radius_two m ξ) (ε (a.d i (π₀ (a'.t b)))) := fun b i => d 11 i _ (by
    have z := fun j => boundedness_monotone_in_radius (((en T m _ (monotone_in_ring_extension m0 (norm_at_infty 9)) _).2 (property_monotone_in_R_weight_approximation_proportionality_4 (log2_color_count j) (norm_at_infty 9))).1 ξ) (s.bounded_succ_instance 9).ge
    rw [← hε, p, (a'.ht b).1, map_div₀, ext_iota_commutes, ext_iota_commutes, map_div₀, he, he]
    exact analytic_at_succ_div r1 (z _) (z _))
  have norm_via_algebra_map : ∀ i j, triangular_group_structure ℂ (s.tower_10_pow_100 14) (variable_radius_two m ξ) (ε (π₀ (a'.d j (r i)))) := fun i j => approximable_matrix_inverse_entry r1 a2 (J := of fun b i => ε (a.d i (π₀ (a'.t b))))
    (Y := of fun i j => ε (π₀ (a'.d j (r i)))) transpose_J_fromRows_identity (Matrix.ext fun b j => by
      have : ∑ i, a.d i (π₀ (a'.t b)) * π₀ (a'.d j (r i)) = if b = j then 1 else 0 := ψ.injective (by
        simp only [map_sum, map_mul, left_kernel_of_one_minus_eps, hY, mul_comm (c.δ _ _), ← delta_basis_expansion c, evaluation_subspace.derivation_basis_structure.dt, apply_ite ψ, map_one, map_zero, eq_comm])
      simpa only [map_sum, map_mul, apply_ite ε, map_one, map_zero, mul_apply, of_apply, one_apply] using congrArg ε this) i j
  have t_is_divisible_by_p : ∀ (a : local_chart_structure_nonvanishing_interpolation m n) x, a.monotone_predicate_le x → ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) ∧ ∀ f, ψ f ∈ μ.O (o.pr x) → ψ (a.d b f) ∈ μ.O (o.pr x) := fun a x q b =>
    let ⟨_, k, v⟩ := span_of_algebra_map_image.co n a; ⟨(k b).1 ▸ ((v x q).2 b).1, fun f u => (k b).2 f ▸ ((v x q).2 b).2 _ u⟩
  have pm : ∀ x, a.monotone_predicate_le x → ∀ f, ψ (π₀ f) ∈ μ.O (o.pr x) ↔ ψ f ∈ μ.O (o.pr (γ • x)) := fun x q f => by
    rw [perm_cond_apply, o.eqv]; exact ((hp _).2 _ ((span_of_algebra_map_image.co n a).choose_spec.2 x q).1).1
  have h_deficiency : ∀ x, a.monotone_predicate_le x → a'.monotone_predicate_le (γ • x) → ∀ i j, ψ (π₀ (a'.d j (r i))) ∈ μ.O (o.pr x) := fun x q q' i j =>
    (pm x q _).2 ((t_is_divisible_by_p a' _ q' j).2 _ ((pm x q _).1 ((hr i).symm ▸ (t_is_divisible_by_p a x q i).1)))
  choose κ matrix_right_inverse matrix_left_inverse using fun u : boolean_formula n => row_reduce_factorization c _ ψ (a.d · ·) (fun i f => ((h i).2.2 f).1) (J := of _) (Y := of _) left_kernel_of_one_minus_eps hY
    (fun k f => triangular_group_structure ℂ (s.tower_10_pow_100 (2 * k + 14)) (variable_radius_two m ξ) (ε f) ∧ ∀ x, a.monotone_predicate_le x → a'.monotone_predicate_le (γ • x) → ψ f ∈ μ.O (o.pr x))
    (fun k => by rw [map_zero, map_zero]; exact ⟨zero_is_approximable_valuation_approximation_transfer (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two (s.f_preserves_bound _)), fun _ _ _ => zero_mem _⟩)
    (fun b i => ⟨boundedness_monotone_in_radius (transpose_J_fromRows_identity b i) s.up, fun x q q' => (t_is_divisible_by_p a x q i).2 _ ((pm x q _).2 (t_is_divisible_by_p a' _ q' b).1)⟩) (fun k f ⟨v, w⟩ => ⟨⟨boundedness_monotone_in_radius v s.up, w⟩, fun j => by
      simp only [map_sum, map_mul]
      exact ⟨⟨approximable_sum_of_products r1 (fun i => boundedness_monotone_in_radius (norm_via_algebra_map i j) s.up) fun i => d _ i f v, fun x q q' => sum_mem fun i _ => mul_mem (h_deficiency x q q' i j)
        ((t_is_divisible_by_p a x q i).2 f (w x q q'))⟩, fun i => ⟨analytic_at_succ_mul r1 (boundedness_monotone_in_radius (norm_via_algebra_map i j) s.up) (boundedness_monotone_in_radius v s.up), fun x q q' =>
          mul_mem (h_deficiency x q q' i j) (w x q q')⟩⟩⟩) 3 u.1 u.2
  exact ⟨κ, sparse_quadratic_pointwise_iff fun u => sparse_quadratic_pointwise_iff fun v => boundedness_monotone_in_radius (matrix_right_inverse u v).1 (s.up.trans_eq h_shift_result), fun x q q' u v => ⟨_, (span_of_algebra_map_image.val x _ _).2 ⟨(matrix_right_inverse u v).2 x q q', rfl⟩⟩,
    fun u => (pull_row_formula c' _ hp _ _).symm.trans (matrix_left_inverse u)⟩

end fast_growing_bounds_algebraic.C.submodule_join_and_sequence
