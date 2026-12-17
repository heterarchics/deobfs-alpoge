import Proofs.constructible_curve_infimum
import Proofs.ackermann_growth_bounds
import Proofs.theta_function_bounds
import Proofs.polynomial_vanishing_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex MvPolynomial Filter

theorem relation_determined_by_element (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) {D : data_bundle_almost_complex_lattice_automorphic} {M k n c R : ℕ}
    {θ : vec_2 D.n ℝ → Fin n → ℂ} {ζ' : ℂ} (M0 : 0 < M) (bs : galois_descent_framework.cartan_matrix_condition M k θ) (c2 : 2 ≤ c) (minimum_exponential_sum_implies_zero_derivative : n * n ≤ R) (etale_lifting_2 : k * 2 ≤ R)
    (al : vanishing_ideal_cone_geometry R ζ') (fin_n_vector : ∀ r (G : MvPolynomial (Fin r) ℂ), analytic_path_structure c G → ∃ H : MvPolynomial (Option (Fin r)) ℤ, spectral_gap_data R H ∧
      ∀ x, aeval (fun o => o.elim ζ' x) H = 0 ↔ eval x G = 0)
    (g2 : ∀ u, (∀ G, analytic_path_structure c G → (∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0) →
      ∀ k (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous k → (∀ y ∈ D.X, eval (θ y) P = 0) → eval u P = 0) :
    ∃ (r : ℕ) (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ), presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ' M R ζ' ∧ structure_equiv_lift D θ θ' ζ' 2 := by
  classical
  have le : D.tag_of M ≤ D.tag_of 1 := fun _ u => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv u)
  obtain ⟨d, d0, standard_derivative_on_ratfunc, up, bounded_of_succ⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure lv fr ho le
  obtain ⟨⟨𝒯, b, one⟩, kappa_injective, f_i_nonzero, -, full⟩ := bs
  obtain ⟨m, hm⟩ : ∃ m : {t : Fin n // {t} ∈ 𝒯} → MvPolynomial (Fin n) ℂ, ∀ p, m p = X p.1 := ⟨_, fun _ => rfl⟩
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ y ∈ D.X, ∃ p, eval (θ y) (m p) ≠ 0 := fun y u => by
    obtain ⟨T, a, z⟩ := b.model.Z_F_family y u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa [hm] using z⟩
  have mp : ∀ p, (m p).IsHomogeneous 1 ∧ (∀ K, m p ∈ morphism_compatibility_structure (Fin n) K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ {p.1}, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := fun p => by
    rw [hm]
    exact ⟨isHomogeneous_X _ _, fun _ => variable_in_polynomials_over_field _, ⟨1, by simp⟩, fun u h z => h (by simp [z])⟩
  obtain ⟨r, fin24_to_fin4_integer_table, ⟨e⟩⟩ : ∃ r ≤ R, Nonempty (Fin r ≃ {t : Fin n // {t} ∈ 𝒯} × Fin n) := ⟨_, (Fintype.card_prod _ _).le.trans
    ((Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) (Fintype.card_fin n).le).trans minimum_exponential_sum_implies_zero_derivative),
    ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial (Fin n) ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have h_homogeneous_degree : ∀ s, (μ s).IsHomogeneous 2 := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have residue_map_compat : ∀ K s, μ s ∈ morphism_compatibility_structure (Fin n) K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (variable_in_polynomials_over_field _)
  obtain ⟨g, hg⟩ : ∃ g : {t : Fin n // {t} ∈ 𝒯} → Fin n → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : vec_2 D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have project_all : ∀ y (t : ℂ) p {j} {P : MvPolynomial (Fin n) ℂ}, P.IsHomogeneous j →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ j * eval (θ y) P := fun y t p j P h => by
    rw [eval_rename, res, theta_series_lie_algebra.hom_preserves_smul h]
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (theta_series_lie_algebra.eval_bind_eval _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (max_bound_bounded_arithmetic_instances_3_2 y u).imp fun p n =>
    (project_all y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, modular_form_structure D.L D.y₀ (D.tag_of M) (k * 2) f ∧
      ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → f F = Θ y s / d F ^ (k * 2) := fun s => by
    have theta_specialization : D.symplectic_change_of_basis M (k * 2) (Θ · s) := by
      simp only [hΘ]
      exact ⟨good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on b.jet_implies _, fun γ u y v => (congrArg (eval · (μ s)) (funext fun i => (f_i_nonzero i).2 γ u y v)).trans
        ((theta_series_lie_algebra.hom_preserves_smul (h_homogeneous_degree s) _ (θ y)).trans (congrArg (· * _) (pow_mul _ _ _).symm))⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact bounded_of_succ _ _ theta_specialization.1.1 theta_specialization.2 (good_tuple_structure_polynomial_representation_and_determinant_solvers.main_structure_graded_algebra_evaluation_complex.construct_lattice_data lv ch nu M0 b (e s).1.2 (good_tuple_structure_polynomial_representation_and_determinant_solvers.mvpoly_eval_mem_bounded_diff_on b.jet_implies (Q * X (e s).2)).2 theta_specialization.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have w_is_grade_zero := fun y F h => pow_ne_zero (k * 2) (d0 y F h)
  have l_fixes_vector_c : ∀ y F, matrix_factorization_of_submodule D.L D.y₀ y F → (θ' · F) = (d F ^ (k * 2))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ span_membership_set D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (w_is_grade_zero y F h)), by rw [mul_smul, ← l_fixes_vector_c y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (standard_derivative_on_ratfunc y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w_is_grade_zero y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (w_is_grade_zero y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ span_membership_set D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  have gi : ∀ p, Function.Injective (g p) := fun p i j h => (Prod.ext_iff.1 ((hg p i).symm.trans ((congrArg e h).trans (hg p j)))).2
  choose H2 r2 h2 using fun p => fin_n_vector _ (rename (g p) (m p)) (by rw [hm, rename_X]; exact variable_satisfies (one_le_two.trans c2) _)
  refine ⟨r, θ', ⟨fin24_to_fin4_integer_table, ⟨_, mul_pos kappa_injective two_pos, etale_lifting_2, f1, fun j f hf x hx => ?_⟩, fun h => ?_, fun J a J' a' h => ?_, frame_e_is_root_of_cubic al,
    {H | spectral_gap_data R H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ' (t • Θ y)) H = 0}, Set.range H2, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun K _ δ V => ⟨?_, ?_⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, eisenstein_e2⟩ := full (1 * j + j) φ ⟨(embed_to_r_vector D _ le).1 ⟨_, a⟩, by
      rw [show k * (1 * j + j) = k * 2 * j by ring]; exact a.2.1⟩
    refine ⟨1 * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [l_fixes_vector_c J F hF, map_pow, project_all _ _ _ h, project_all _ _ _ (mp p).1, ← eisenstein_e2 J hF.1, ← c J F hF, pow_mul (d F) (k * 2) j]
    have w := w_is_grade_zero J F hF
    generalize d F ^ (k * 2) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := max_bound_bounded_arithmetic_instances_3_2 J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (h | ⟨i, rfl⟩)
    exacts [h.1, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h : ∀ G, analytic_path_structure c G → (∀ y ∈ D.X, ∀ t : ℂ, eval (t • Θ y) G = 0) → eval x G = 0 := fun G a v =>
      let ⟨H, s, e⟩ := fin_n_vector _ G a
      (e x).1 (h H ⟨s, fun y u t _ => (e _).2 (v y u t)⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, p_adic_prime_nonzero, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a v => (eval_rename _ _ _).symm.trans (h _ (rename_preserves_coeff_bound (one_le_two.trans c2) (gi p) a) fun y u t => by
        rw [eval_rename, res]; exact eval_smul_zero_forall (v y u) _))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero 2 p_adic_prime_nonzero) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h _
      (by simp only [hμ, hm, map_mul, rename_X]; exact product_difference_satisfies c2 _ _ _ _) fun y u t => by
        rw [map_sub, map_mul, eval_X, project_all _ _ _ (mp p).1, project_all _ _ _ (h_homogeneous_degree s), ← hΘ, Pi.smul_apply, smul_eq_mul]
        ring
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, theta_series_lie_algebra.hom_preserves_smul (h_homogeneous_degree s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((row_update_single P _).2 fun n l => (extract_witness_from_existential_bounded_field_degree_framework J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ h_homogeneous_degree⟩,
        mem_range_up_iff_coeff_in_K.1 (bind_preserves_polynomials_over_field (homogeneous_component_preserves_field n (mem_range_up_iff_coeff_in_K.2 (h P a).2)) (residue_map_compat K))⟩
    · exact (extract_witness_from_existential_bounded_field_degree_framework J _).trans ((row_update_single P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ two_pos))),
        mem_range_up_iff_coeff_in_K.1 (over_rename_preserves _ (mem_range_up_iff_coeff_in_K.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (project_all _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := max_bound_bounded_arithmetic_instances_3_2 J u
      exact (mul_eq_zero.1 ((project_all J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))

attribute [local irreducible] A
theorem reflexivity (D : data_bundle_almost_complex_lattice_automorphic) : compatible_embedding_structure D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.minimal_sub_object 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [map_to_real_x, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem growth_bound_from_sequence_and_structure {G : ℕ → ℕ} {S : zeta_measure_structure} (nm : uniform_filtration_lift_structure G S) {D : data_bundle_almost_complex_lattice_automorphic} {M R : ℕ} (sd : bounded_integral_element_bounded_integrality D R) (l : OpSubgroupStructure M R) :
    complex_invariance (G R) (pair_in_scaled_fiber_product D.X ((S.C D).θ M) ((S.C D).θ M)) := by
  have bad_reduction_condition : 1 ≤ R := l.1.trans_le l.2.2
  have z : vanishing_ideal_cone_geometry R (0 : ℝ) := integer_is (n := 0) bad_reduction_condition zero_le_one Int.cast_zero.symm
  have d := nm.to_onnf_abbrev D D 1 0 M M R sd sd l l (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [integer_is (n := 1) bad_reduction_condition le_rfl Int.cast_one.symm, integer_is (n := 0) bad_reduction_condition zero_le_one Int.cast_zero.symm]) (fun _ => z) (reflexivity D)
  simpa only [map_to_real_x, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem tower_pred_monotone {K α : Type} [Field K] [derivation_basis_structure K α] {T : section_retraction_structure K} {S : T.W → α → Prop} {b c : ℕ} (h : invariant_under_equivalence T b S) (l : b ≤ c) : invariant_under_equivalence T c S :=
  fun w a w' a' e => h w a w' a' fun P Q p q => e P Q (mv_poly_pred_monotone p l) (mv_poly_pred_monotone q l)
theorem sup_of_scaled_elements {K α β : Type} [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] {b : ℕ} (l : 1 ≤ b) : hermitian_complex_structure K b fun a : α × β => (a.2, a.2) := by
  rintro (j | j) <;> refine ⟨X (.inr j), variable_satisfies l _, fun a => ?_⟩ <;> rw [ev, eval_X] <;> rfl
theorem vanishing_of_homogeneous_polynomial_at_point (proj_omega_action : K.ranking_property ℂ) (witt_ideal : K.lie_ideal_nerette_bound) {α : Type} {Y : Set α} {n b b₀ : ℕ} {θ : α → Fin n → ℂ} (B : growth_param_conditions b) (f : b₀ ≤ b)
    (r1 : n ≤ b) (d : complex_invariance b₀ (pair_in_scaled_fiber_product Y θ θ)) (u : Fin n → ℂ)
    (hu : ∀ G, analytic_path_structure (A 11 b) G → (∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0)
    (j : ℕ) (P : MvPolynomial (Fin n) ℂ) (p : P.IsHomogeneous j) (v : ∀ y ∈ Y, eval (θ y) P = 0) : eval u P = 0 := by
  have c0 : to_lex_ordering ℂ Unit = 0 := by
    unfold to_lex_ordering
    exact (Fintype.card_congr (β := Empty) (Equiv.refl _)).trans (by simp)
  have c1 : to_lex_ordering ℂ (Unit × (Fin n → ℂ)) = n := by
    unfold to_lex_ordering
    exact (Fintype.card_congr (β := (Empty ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have c2 : to_lex_ordering ℂ ((Fin n → ℂ) × (Fin n → ℂ)) = n + n := by
    unfold to_lex_ordering
    exact (Fintype.card_congr (β := (Fin n × Unit ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have d0 : complex_invariance (A 1 b) (pair_in_scaled_fiber_product Y θ θ) := tower_pred_monotone d (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer f)
  have q : hermitian_complex_structure ℂ (A 1 b) fun a : Unit × (Fin n → ℂ) => (a.2, a.2) := sup_of_scaled_elements (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
  have d' : complex_invariance (A 1 (A 1 b)) fun a : Unit × (Fin n → ℂ) => pair_in_scaled_fiber_product Y θ θ (a.2, a.2) :=
    (proj_omega_action _ _ (A 1 b) (gl_scaling_invariance.tower_one_lower_bound B) (c1.le.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1)) (c2.le.trans (gl_scaling_invariance.ad (j := 0) B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1)))).2.2.2.2.2.2
      base_scale_factor _ _ q d0
  have I : vanishingIdeal ℂ {x | pair_in_scaled_fiber_product Y θ θ (x, x)} =
      Ideal.span {G ∈ vanishingIdeal ℂ {x | pair_in_scaled_fiber_product Y θ θ (x, x)} | analytic_path_structure (A 9 (A 1 (A 1 b))) G} :=
    ((witt_ideal Unit (Fin n) _ _ () (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound B)) (c0.le.trans (Nat.zero_le _))
      ((Fintype.card_fin n).le.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1))) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at I
  have mem : ∀ P, P ∈ vanishingIdeal ℂ {x | pair_in_scaled_fiber_product Y θ θ (x, x)} ↔ ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) P = 0 := fun P =>
    ⟨fun h y u s s0 => h _ ⟨y, u, s, s, s0, s0, rfl⟩, fun h x ⟨y, u, s, _, s0, _, e⟩ =>
      (congrArg (eval · P) (congrArg Prod.fst e)).trans (h y u s s0)⟩
  exact (Ideal.span_le (I := RingHom.ker (eval u))).2 (fun G q => hu G q.2 ((mem G).1 q.1))
    (I.le ((mem P).2 fun y w s _ => (theta_series_lie_algebra.hom_preserves_smul p s _).trans (mul_eq_zero_of_right _ (v y w))))
theorem growth_rate_property_of_function (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) (fl : K.bounded_set_finiteness)
    (proj_omega_action : K.ranking_property ℂ) (witt_ideal : K.lie_ideal_nerette_bound) (F : ℕ → ℕ) (g : fast_growing_extends_ackermann F) : fast_growing_bounds_algebraic.auxiliary_field_reduction (iterate_99 F) := fun D C M R sd implies_E l => by
  obtain ⟨S, nm, rfl, -⟩ := implies_E.filtration_matroid implies_E
  obtain ⟨r1, ⟨k, matrix_right_inverse, bs⟩, -, integer_matrix_one, -⟩ := nm.nm D M R sd l
  have d := growth_bound_from_sequence_and_structure nm sd l
  have f := g.f_i_nonzero R
  have B : growth_param_conditions (F R) := le_trans (gl_scaling_invariance.tower_one_lower_bound (j := 9) sd.1) (g.le R)
  have N : A (15 + 1) (F R) ≤ iterate_99 F R := gl_scaling_invariance.A_compose_function_bound g.tofast_growing_structure (by decide)
  generalize ackermann_13 R = b₀ at d f r1 matrix_right_inverse integer_matrix_one
  generalize iterate_99 F R = R' at N ⊢
  generalize F R = b at f B N
  replace r1 := r1.trans f
  obtain ⟨-, -, ζ', a1, -, a2, a3, -⟩ := fl (A 11 b) {z | vanishing_ideal_cone_geometry (A 11 b) z} (gl_scaling_invariance.tower_one_lower_bound B) fun _ h => h
  have e : A 1 (A 11 b) ≤ A 14 b := gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))
  obtain ⟨r, θ', h⟩ := relation_determined_by_element lv fr ho ch nu embed_to_r_vector l.1 bs (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (j := 11) B (by decide)) ((gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1)).trans N)
    ((gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (matrix_right_inverse.trans f)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))).trans N) (elem_pred_monotone a1 ((gl_scaling_invariance.up e).trans N))
    (fun _ _ => fin_n_vector bounded_complex_number_property_holds_root_norm_and_integrality a3 ((gl_scaling_invariance.ad B (gl_scaling_invariance.up e) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))).trans N) ((gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.A_factorial_bound B e) (gl_scaling_invariance.up e)).trans N))
    (vanishing_of_homogeneous_polynomial_at_point proj_omega_action witt_ideal B f r1 d)
  exact ⟨_, (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)).trans N, r, θ', ζ', a2.ge (IntermediateField.subset_adjoin _ _ (elem_pred_monotone integer_matrix_one (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer f))), h⟩
end fast_growing_bounds_algebraic.F
