import Proofs.subgroup_span_decomposition
import Proofs.separation_data_structure

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition
open Matrix Complex Set Filter Topology MvPolynomial Metric almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open automorphic_forms.complex_factorization (separation_iff_pointwise)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Λ : Subgroup (gl_int D.n)}

theorem homogeneous_component_vanishes_on_scaling {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0)
    (k : ℕ) : eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s u => ?_)
    have a := h s u
    rw [← sum_homogeneousComponent P, map_sum] at a
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => by rw [homogeneous_eval_scalar_mul (homogeneousComponent_isHomogeneous j P), mul_comm]).trans a
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using
      congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]
theorem aeval_evaluation_formula {ι κ : Type} (q : ι → MvPolynomial κ ℂ) (z : κ → ℂ) (R : MvPolynomial ι ℂ) :
    eval z (aeval q R) = eval (fun i => eval z (q i)) R :=
  show aeval z (aeval q R) = aeval (fun i => aeval z (q i)) R by rw [comp_aeval_apply]
theorem top_contains_X {y} (h : y ∈ D.X) : D.compatible_tau_lie ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
theorem element_in_top_level (y) : D.shifted_set ⊤ y = D.X := sep_eq_self_iff_mem_true.2 fun _ _ => L.mem_real_span_top
theorem theta_nonzero_on_X {M k : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} (B : separation_data_structure D M Λ k θ) {y} (h : y ∈ D.X) :
    θ y ≠ 0 := fun z => by
  obtain ⟨j, P, ring_int_embedding, p, a, -⟩ := B.coannihilator_map_to_series y h
  exact a (by rw [z, ← zero_smul ℂ (0 : κ → ℂ), homogeneous_eval_scalar_mul p, zero_pow ring_int_embedding.ne', zero_mul])

theorem vanishing_ideal_extension {κ κ' : Type} {S : Set (κ ⊕ κ' → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (h : ∀ i,
    ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr i)) = 0)
    (r : finite_generation_bound ((· ∘ Sum.inl) '' S) n) : finite_generation_bound S n := adjoin_single_is_finite_dimensional p Sum.inl (by
  rintro (i | i)
  · exact adjoin_elements_integral_automorphic_forms_approximation _ i
  obtain ⟨P, m, h⟩ := h i
  refine cauchy_seq_rat_is_int _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem main_construction_satisfies_rank_det_property (mul_e2_eq_self : divisibility_base_property) (height_zero_real : neighborhood_growth_bound) (it : zilber_pink_proof) (ir : D.irreducible_set_property D.X) {M k : ℕ} (m0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M) (f : symmetric_matrix_def D M Λ)
    (kappa_injective : 0 < k) {κ : Type} {b : κ → ℕ} {u : vec_2 D.n ℝ → κ → ℂ}
    (h : ∀ i, (fun y => u y i) ∈ D.tempered_analytic_functions ∧ hensel_structure D Λ (k * b i) fun y => u y i) : finite_generation_bound (small_nats_distinct_mod_p_private b u D.X) (D.product_height ⊤ D.y₀ + 1) := by
  obtain ⟨r, Θ, 𝒯, B⟩ := mul_e2_eq_self D M m0 ad_J_is_idempotent_cubed
  obtain ⟨w, w_is_grade_zero, triple_y_one_one_y_inv⟩ := B.full
  have p := ker_2 b (fun i => (h i).1.1) ir ⟨_, lift_to_extended_index D⟩
  have units_map_matrix := fun i => (product_height D).pow_mem (h i).1 w
  have a := height_zero_real D M _ Θ 𝒯 m0 ad_J_is_idempotent_cubed B ⊤ _ (top_contains_X (lift_to_extended_index D))
  rw [element_in_top_level] at a
  generalize D.product_height ⊤ D.y₀ + 1 = m at a ⊢
  replace a : finite_generation_bound (small_nats_distinct_mod_p_private (Sum.elim (fun _ => 1) fun i => k * b i) (fun y => Sum.elim (Θ y) fun i => u y i ^ w) D.X) m :=
    vanishing_ideal_extension (ker_2 _ (Sum.rec (fun i => (B.jet_implies i).1) fun i => (units_map_matrix i).1) ir ⟨_, lift_to_extended_index D⟩) (fun i =>
      (it D M _ Θ 𝒯 m0 ad_J_is_idempotent_cubed B w (k * b i) Λ _ (units_map_matrix i) ⟨w_is_grade_zero, triple_y_one_one_y_inv⟩ f (power_preserves_weight_condition (h i).2 w)).imp fun P c => ⟨c.1,
        fun z ⟨s, _, q, v, e⟩ => by
          rw [show z ∘ Sum.inl = s • Θ q from _root_.funext fun i => by simpa using e (.inl i), e]
          exact c.2 s q v⟩) fun q => (a q).imp fun R c => ⟨c.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      c.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩
  refine adjoin_single_is_finite_dimensional p (fun i => i) (fun i => adjoin_elements_integral_automorphic_forms_approximation (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => ?_
  obtain ⟨R, r1, r2⟩ := a fun i => X (.inr (j i))
  refine ⟨aeval (fun i => X i ^ w) R, fun z => r1 (MvPolynomial.funext fun x => ?_), fun x ⟨s, s0, y, v, e⟩ => ?_⟩
  · choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (x i) w_is_grade_zero
    have := aeval_evaluation_formula (fun i => X i ^ w) t R
    simp only [z, map_pow, eval_X, ht, map_zero] at this ⊢
    exact this.symm
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) kappa_injective
    refine (aeval_evaluation_formula _ _ R).trans (Eq.trans (congrArg (eval · R) (_root_.funext fun i => ?_)) ((aeval_evaluation_formula _ _ R).symm.trans
      (r2 _ ⟨t, fun z => pow_ne_zero w s0 (by rw [← ht, z, zero_pow kappa_injective.ne']), y, v, fun _ => rfl⟩)))
    rw [map_pow, eval_X, eval_X, e, Sum.elim_inr, pow_mul, ht, mul_pow, pow_right_comm]
    rfl

theorem local_data_update (fl : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (fr : realization_and_frame_condition) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (ho : automorphic_function_algebra)
    (mul_e2_eq_self : divisibility_base_property) (height_zero_real : neighborhood_growth_bound) (it : zilber_pink_proof) {M k b j : ℕ} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} (B : separation_data_structure D M Λ k θ) {u}
    (units_map_matrix : u ∈ D.tempered_analytic_functions ∧ hensel_structure D Λ (k * b) u) {h : MvPolynomial κ ℂ} (ring_int_embedding : 0 < j) (h1 : h.IsHomogeneous j) (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ jet_universe_contains_special_set Λ K)
    {A} (hA : A = small_nats_distinct_mod_p_private (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) D.X) :
    ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), eval (x ∘ Sum.inl) h ≠ 0 → x ∈ A := by
  subst hA
  obtain ⟨kappa_injective, m0, ad_J_is_idempotent_cubed, mm, theta_specialization⟩ := B.theta_specialization
  have hU : ∀ i : κ ⊕ Unit, (fun x => Sum.elim (θ x) (fun _ => u x) i) ∈ D.tempered_analytic_functions ∧
      hensel_structure D Λ (k * Sum.elim (fun _ => 1) (fun _ => b) i) fun x => Sum.elim (θ x) (fun _ => u x) i :=
    Sum.rec (fun i => (mul_one k).symm ▸ theta_specialization i :) fun _ => units_map_matrix
  have ir : D.irreducible_set_property D.X := element_in_top_level D.y₀ ▸ (le_H_plus_one_times_pi D ⊤ _ (top_contains_X (lift_to_extended_index D))).2.2.2.2.2.2.2.1
  have p := ker_2 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun i => (hU i).1.1) ir ⟨_, lift_to_extended_index D⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => _root_.funext fun i => by simpa using e (.inl i)
  refine fun x hx n => fl _ _ (rename Sum.inl h) _ _ p rfl (main_construction_satisfies_rank_det_property mul_e2_eq_self height_zero_real it ir m0 ad_J_is_idempotent_cubed mm kappa_injective hU) (fun x hx e => ?_) ?_ x hx
    ((eval_rename _ _ h).trans_ne n)
  · rw [eval_rename] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 e) (‖x ∘ Sum.inl‖ ^ j)
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := h2 ε ε0
    have matrix_entry_bound_conjTranspose := fun i => ((ho D).2.1 _ (hU i).1.1).1.mono matrix_right_inverse
    obtain ⟨δ, δ0, hδ⟩ := matrix_left_inverse.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => matrix_entry_bound_conjTranspose (.inl i)).norm
      fun q v => norm_pos_iff.2 (theta_nonzero_on_X B (matrix_right_inverse v))
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod matrix_left_inverse).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((matrix_entry_bound_conjTranspose i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨integer_matrix_one, total_scale⟩, s, s0, q, v, t⟩
        replace integer_matrix_one : ‖z ∘ Sum.inl‖ ^ j * ε < ‖eval (z ∘ Sum.inl) h‖ := integer_matrix_one
        rw [a1 t, homogeneous_eval_scalar_mul h1, norm_smul, norm_mul, norm_pow, mul_pow, mul_assoc] at integer_matrix_one
        obtain ⟨γ, g, q', v', rfl⟩ := unit_shift_lemma q v ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left integer_matrix_one (by positivity)).le) (theta_nonzero_on_X B v)
        simp only [fun i => (hU i).2 γ g q' (matrix_right_inverse v'), pow_mul, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (_root_.funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt total_scale)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ j * ε) (g := fun z => ‖eval (z ∘ Sum.inl) h‖)
        (by fun_prop) (h.continuous_eval.comp (by fun_prop)).norm).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ =>
          ‖z ∘ Sum.inl‖) (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure
            ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by rw [a1 fun _ => rfl, homogeneous_eval_scalar_mul h1, show (s, q).1 = 0 from z, zero_pow ring_int_embedding.ne', zero_mul]), q, matrix_right_inverse v,
      fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  rw [← ((galois_gl_finite_fiber_3 D ⊤ _ (top_contains_X (lift_to_extended_index D))).1 q ((element_in_top_level _).ge v)).2]
  obtain ⟨r, Φ, height_zero_real, f_i_nonzero, f1, f2, l_fixes_vector_c⟩ := exists_local_parametrization_with_injectivity hc co le_H_plus_one_times_pi fr ch (fun i => (theta_specialization i).1.1) B.derivative_injectivity (fun _ => theta_nonzero_on_X B) ⊤ q (top_contains_X v)
  generalize D.product_height ⊤ q = m at Φ f_i_nonzero f1 f2 l_fixes_vector_c ⊢
  have r1 := lt_min height_zero_real (norm_pos_iff.2 s0)
  have drop_prefix_x : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin m → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z) (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (Fin.succ i)).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (m + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul
      ((f2 _ (hU i).1.1).comp (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn drop_prefix_x)
  refine ⟨_, _, r1, _root_.funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, (f1 _ (drop_prefix_x z t)).1, fun _ => rfl⟩⟩
  · rw [e, ← f_i_nonzero, Pi.zero_apply, add_zero]
    rfl
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := l_fixes_vector_c s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

theorem zero_w_in_G_zero (fl : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (fr : realization_and_frame_condition) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions)
    (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (mul_e2_eq_self : divisibility_base_property) (height_zero_real : neighborhood_growth_bound) (it : zilber_pink_proof) : separation_property_transfer_structure_congruence := fun D M Λ k κ _ θ B W w => by
  obtain ⟨s, c, -⟩ := embed_to_r_vector D (D.tag_of M) fun _ u => congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u)
  have w_of_EE_identity := (separation_iff_pointwise.1 w.1).1
  refine separation_iff_pointwise.2 ⟨w_of_EE_identity, fun q hq n => ?_⟩
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := (separation_iff_pointwise.1 ((c W).2 w)).2 q hq n
  obtain ⟨b, -, l, -⟩ := id g1
  obtain ⟨j, h, ring_int_embedding, h1, h2, h3⟩ := B.coannihilator_map_to_series q hq
  have kappa_injective := B.theta_specialization.1.ne'
  have a := local_data_update fl hc co le_H_plus_one_times_pi galois_gl_finite_fiber_3 fr ch ho mul_e2_eq_self height_zero_real it B (u := g ^ k) ⟨(product_height D).pow_mem (s g1) k, fun γ u =>
    power_preserves_weight_condition l k γ (B.theta_specialization.2.2.2.1.1 u)⟩ ring_int_embedding h1 h3 rfl (Sum.elim (θ q) fun _ => 0)
  by_contra z
  obtain ⟨t, t0, x, hx, e⟩ := a (fun R hR => by
    have e : ∀ x : κ → ℂ, eval x (aeval (Sum.elim X fun _ => 0) R) = aeval (Sum.elim x fun _ => 0) R := fun x =>
      (aeval_evaluation_formula _ x R).trans (congrArg (eval · R) (_root_.funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
    rw [← e, ← sum_homogeneousComponent (aeval _ R), map_sum]
    exact Finset.sum_eq_zero fun i _ => by_contra fun v => z ⟨_, ⟨i, _, homogeneousComponent_isHomogeneous i _,
      fun _ => trivial, rfl⟩, v, fun y u => homogeneous_component_vanishes_on_scaling (fun s s0 => (e _).trans (hR _ ⟨s, s0, y, w_of_EE_identity u,
        Sum.rec (fun _ => by simp) fun _ => by simp [eta2_over_eta3_cubed y u, kappa_injective]⟩)) i⟩) h2
  obtain ⟨γ, u, _, rfl, rfl⟩ := B.sep x hx q hq ⟨t, t0, _root_.funext fun i => by simpa using e (.inl i)⟩
  exact g2 ((l γ u _ hx).trans (mul_eq_zero_of_right _ (by simpa [t0, kappa_injective] using e (.inr ()))))

end almost_complex_lattice_automorphic.transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition
