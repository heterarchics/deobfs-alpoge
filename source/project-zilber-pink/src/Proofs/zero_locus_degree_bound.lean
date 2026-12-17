import Proofs.algebraic_independence_zero_locus
import Proofs.poly_bounded_nonvanishing
import Proofs.homogeneous_poly_dehomogenization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.V
open MvPolynomial W W.weighted_homogeneous_constructions A K Pointwise
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)

variable {κ τ σ Λ : Type} {e : ℕ}
abbrev good_point_structure_analytic_rigidity_jet_transfer (ω : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (coefficient_vanishing_ideal algebraic_closure_Q_in_C ω)
theorem mem_ball_self_2 (ω : κ → ℂ) : ω ∈ good_point_structure_analytic_rigidity_jet_transfer ω := by
  exact zero_locus_characterization.2 fun _ h => h
theorem zero_locus_integral_domain [Fintype κ] {ω : κ → ℂ} {P P' : MvPolynomial κ ℂ} (h : ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, eval v P * eval v P' = 0) :
    (∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, eval v P = 0) ∨ ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, eval v P' = 0 := by
  exact ((ker_2 ω).mem_or_mem (adic_complete_add_hom_zero.2 fun v boolean_component_weight => (map_mul _ _ _).trans (h v boolean_component_weight))).imp adic_complete_add_hom_zero.1 adic_complete_add_hom_zero.1
theorem divisor_x_is_variable [Fintype κ] (ω : κ → ℂ) (wt : σ → ℕ) (p : σ → MvPolynomial κ ℂ) : irreducible_set_property (good_point_structure_analytic_rigidity_jet_transfer ω) wt fun v o => eval v (p o) := by
  intro j j' P P' _ _ h
  simp only [← aeval_evaluation_formula, map_mul] at h ⊢
  exact zero_locus_integral_domain h
theorem alg_indep_zero_locus_faithful [Fintype κ] [Fintype τ] {ω : κ → ℂ} {j : τ → κ} (h : AlgebraicIndependent algebraic_closure_Q_in_C (ω ∘ j)) (F : MvPolynomial τ ℂ)
    (h0 : ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, eval (v ∘ j) F = 0) : F = 0 := by
  by_contra hn
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero hn
  obtain ⟨R, -, r1, r2⟩ := desc' (adic_complete_add_hom_zero.2 fun v boolean_component_weight => (eval_rename _ _ _).trans (h0 v boolean_component_weight)) μ hμ h.injective.of_comp
  rw [algebraicIndependent_iff.1 h R r2] at r1
  exact zero_ne_one r1
theorem module_finite_bound [Fintype κ] (x : Fin e → ℂ) (ω : κ → ℂ) {Q : ℕ} (h : ∀ o, triangular_group_structure Q x (ω o)) (J : ℕ) : Module.Finite algebraic_closure_Q_in_C (submodule_span_and_algebraicity.V ω ^ J : submodule_span_and_algebraicity.neighborhood_structure) ∧
    Module.finrank algebraic_closure_Q_in_C (submodule_span_and_algebraicity.V ω ^ J : submodule_span_and_algebraicity.neighborhood_structure) ≤ (Q * Fintype.card κ * J + 1) ^ e * Q ^ Fintype.card κ := by
  classical
  obtain ⟨l, s, a0, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := submodule_span_and_algebraicity.cone_module_from_family ω (fun i => (submodule_span_and_algebraicity.theta3_eq_iff_orbit x Q _).1 (h i)) Finset.univ
  rw [Finset.card_univ, ← pow_mul] at a1 a_le_t_minus_invR_times_J_with_Q
  have h1 : submodule_span_and_algebraicity.closure_transfer_across_spans l * submodule_span_and_algebraicity.V ω * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ submodule_span_and_algebraicity.V x ^ (Q * Fintype.card κ) * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, submodule_span_and_algebraicity.closure_transfer_across_spans, submodule_span_and_algebraicity.V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine submodule_span_and_algebraicity.span_le_of_mem.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (submodule_span_and_algebraicity.span_le_of_mem.2 (by simpa using a1)) le_rfl
    · exact a_le_t_minus_invR_times_J_with_Q i (Finset.mem_univ _)
  have h2 := submodule_span_and_algebraicity.ultrafilter_prod h1 J
  rw [← pow_mul, mul_pow, ← submodule_span_and_algebraicity.principal_span_pow] at h2
  generalize Q * Fintype.card κ * J = N at h2
  let m : Finset ℂ := (Fintype.piFinset fun _ : Fin e => Finset.range (N + 1)).image fun ν => ∏ i, x i ^ ν i
  have h3 : submodule_span_and_algebraicity.V x ^ N ≤ Submodule.span algebraic_closure_Q_in_C (m : Set ℂ) := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := submodule_span_and_algebraicity.of_eq_projection x N c hc
    rw [aeval_def, eval₂_eq']
    exact Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (p.coeff μ) (Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree _ _).trans hp)))))))
  have h4 : ∀ c ∈ submodule_span_and_algebraicity.V ω ^ J, LinearMap.mulLeft algebraic_closure_Q_in_C (l ^ J) c ∈ Submodule.span algebraic_closure_Q_in_C ((m * s : Finset ℂ) : Set ℂ) := fun c hc => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span]
    refine h2.trans (mul_le_mul' h3 le_rfl) ?_
    simpa using Submodule.mul_mem_mul (Submodule.mul_mem_mul (submodule_span_and_algebraicity.span_le_of_mem.1 le_rfl) hc) (Submodule.subset_span (Finset.mem_coe.2 a3))
  have inj : Function.Injective ((LinearMap.mulLeft algebraic_closure_Q_in_C (l ^ J)).restrict h4) := fun a b h =>
    Subtype.ext (mul_left_cancel₀ (pow_ne_zero J a0) (congrArg Subtype.val h))
  exact ⟨Module.Finite.of_injective _ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans ((finrank_span_finset_le_card _).trans
    (Finset.card_mul_le.trans (Nat.mul_le_mul (Finset.card_image_le.trans (by simp)) a2)))⟩
theorem aeval_total_degree_bound_algebraic_independence_zero_locus {wt : σ → ℕ} {p : σ → MvPolynomial κ ℂ} {Q j : ℕ} (h : ∀ o, (p o).totalDegree ≤ Q * wt o) {P : MvPolynomial σ ℂ}
    (hP : IsWeightedHomogeneous wt P j) : (aeval p P).totalDegree ≤ Q * j := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun μ hμ => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, ← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h o)).trans (le_of_eq (mul_left_comm _ _ _))))
theorem digit_weighted_with_piecewise_gamma [Fintype κ] (x : Fin e → ℂ) (ω : κ → ℂ) {Q : ℕ} (h : ∀ o, triangular_group_structure Q x (ω o)) {wt : σ → ℕ} {p : σ → MvPolynomial κ ℂ}
    (hp : ∀ o, (p o).totalDegree ≤ Q * wt o) :
    filtered_ring_structure_witt_verschiebung_filtration (good_point_structure_analytic_rigidity_jet_transfer ω) wt (fun v o => eval v (p o)) e (Q ^ Fintype.card κ * (Q * Fintype.card κ * Q + 1) ^ e) := by
  intro j n P hP li
  obtain ⟨_, h1⟩ := module_finite_bound x ω h (Q * j)
  let b := Module.finBasis algebraic_closure_Q_in_C (submodule_span_and_algebraicity.V ω ^ (Q * j) : submodule_span_and_algebraicity.neighborhood_structure)
  choose R _ hR using fun i => submodule_span_and_algebraicity.of_eq_projection ω _ _ (b i).2
  have := Module.Finite.span_of_finite ℂ (Set.finite_range fun i (v : good_point_structure_analytic_rigidity_jet_transfer ω) => aeval v.1 (R i))
  have h2 : n ≤ Module.finrank algebraic_closure_Q_in_C (submodule_span_and_algebraicity.V ω ^ (Q * j) : submodule_span_and_algebraicity.neighborhood_structure) := by
    refine ((finrank_span_eq_card li).trans (Fintype.card_fin n)).ge.trans ((Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans
      ((finrank_range_le_card fun i (v : good_point_structure_analytic_rigidity_jet_transfer ω) => aeval v.1 (R i)).trans (Fintype.card_fin _).le))
    rintro _ ⟨i, rfl⟩
    have e : (fun v : good_point_structure_analytic_rigidity_jet_transfer ω => eval (fun o => eval v.1 (p o)) (P i)) = ∑ μ ∈ (aeval p (P i)).support,
        (aeval p (P i)).coeff μ • fun v : good_point_structure_analytic_rigidity_jet_transfer ω => ∏ o ∈ μ.support, v.1 o ^ μ o := funext fun v => by
      rw [← aeval_evaluation_formula, eval_eq, Finset.sum_apply]; rfl
    refine Set.mem_of_eq_of_mem e (Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_)
    have h3 := submodule_span_and_algebraicity.nat_poly_bound_growth_bound_predicates (submodule_span_and_algebraicity.one_mem_V ω) ((le_totalDegree hμ).trans (aeval_total_degree_bound_algebraic_independence_zero_locus hp (hP i)))
      (submodule_span_and_algebraicity.mem_filtration_prod _ _ _ μ fun o _ => Submodule.pow_mem_pow _ (submodule_span_and_algebraicity.mem_V_of_t ω o) _)
    have h4 := congrArg Subtype.val (b.sum_repr ⟨_, h3⟩)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => b.repr ⟨_, h3⟩ i, funext fun v => ?_⟩
    have h5 := zero_locus_characterization.1 v.2 (∑ i, b.repr ⟨_, h3⟩ i • R i - ∏ o ∈ μ.support, X o ^ μ o) (by
      simp only [map_sub, map_sum, map_smul, map_prod, map_pow, aeval_X, hR, sub_eq_zero]
      exact (Submodule.coe_sum _ _ _).symm.trans h4)
    simp only [map_sub, map_sum, map_smul, map_prod, map_pow, aeval_X, sub_eq_zero] at h5
    exact (Finset.sum_apply _ _ _).trans h5
  refine h2.trans (h1.trans ?_)
  rw [mul_comm, mul_assoc (Q ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [← mul_assoc]; nlinarith [Nat.zero_le (Q * Fintype.card κ * Q)]) _)
theorem weighted_homog_coeff_homogeneous [Fintype τ] {k J : ℕ} {F : MvPolynomial (Option τ) ℂ} (h : IsWeightedHomogeneous (option_degree_weight k) F J) (m : ℕ) :
    ((optionEquivLeft ℂ τ F).coeff m).IsHomogeneous (J - m * k) := by
  intro μ hμ
  rw [optionEquivLeft_coeff_coeff] at hμ
  have := h hμ
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
    Option.elim, smul_eq_mul, mul_one, Pi.one_apply] at this ⊢
  omega
theorem extension_preserves_projection [Fintype κ] {ω : κ → ℂ} {j : Fin e → κ} (hi : AlgebraicIndependent algebraic_closure_Q_in_C (ω ∘ j))
    (hz : ∀ o, ∃ P : Polynomial (MvPolynomial (Fin e) ℂ), P.Monic ∧ ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, P.eval₂ (eval (v ∘ j)) (v o) = 0) (x : Fin e → ℂ) :
    ∃ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, v ∘ j = x := by
  let π := Ideal.Quotient.mkₐ ℂ (coefficient_vanishing_ideal algebraic_closure_Q_in_C ω)
  obtain ⟨χ, hχ⟩ := lo (π.comp (rename j)).toRingHom (fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C r => exact rename_C j r ▸ RingHom.isIntegralElem_map _
    | add a b ha hb => rw [map_add]; exact ha.add _ hb
    | mul_X a o ha =>
      obtain ⟨P, p1, p2⟩ := hz o
      rw [map_mul]
      refine ha.mul _ ⟨P, p1, (Polynomial.hom_eval₂ P (rename j).toRingHom π.toRingHom (X o)).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 (adic_complete_add_hom_zero.2 fun v boolean_component_weight => ?_))⟩
      rw [Polynomial.hom_eval₂, eval_X]
      refine Eq.trans ?_ (p2 v boolean_component_weight)
      exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun q => eval_rename _ _ q)) (eval x) fun F hF => by
    rw [alg_indep_zero_locus_faithful hi F fun v boolean_component_weight => (eval_rename _ _ _).symm.trans (adic_complete_add_hom_zero.1 (Ideal.Quotient.eq_zero_iff_mem.1 hF) v boolean_component_weight), map_zero]
  have e : ∀ P, eval (fun o => χ (π (X o))) P = χ (π P) := fun P => DFunLike.congr_fun (ringHom_ext
    (g := χ.comp π.toRingHom) (fun r => by simpa using (hχ (C r)).symm) fun o => eval_X _) P
  exact ⟨fun o => χ (π (X o)), fun P hP => (e P).trans (by rw [show π P = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]),
    funext fun i => by simpa using hχ (X i)⟩
theorem bounded_vanishing_extends [Fintype κ] {ω : κ → ℂ} {j : Fin e → κ} (ho : ∀ x, ∃ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, v ∘ j = x) {Q : ℕ} (Q_nonneg_diagonal : 0 < Q)
    (h : ∀ o, triangular_group_structure Q (ω ∘ j) (ω o)) {f : MvPolynomial κ ℂ} {k : ℕ} (hf : f.totalDegree ≤ Q * k)
    (h0 : ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, ∀ n : Fin e → ℕ, (∀ i, n i ≤ (e + 1) * (Q ^ Fintype.card κ * (Q * Fintype.card κ * Q + 1) ^ e * (e + 1) ^ e * k)) →
      (v ∘ j = fun i => (n i : ℂ)) → eval v f = 0) : ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer ω, eval v f = 0 := by
  classical
  let p : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim f (Fin.cons 1 fun i => X (j i))
  obtain ⟨F, f_i_nonzero, f1, -, f2⟩ := floor_log_theta_inverse_over_f (digit_weighted_with_piecewise_gamma _ ω h (wt := option_degree_weight k) (p := p) fun o => by
    rcases o with _ | i
    · exact hf
    · cases i using Fin.cases <;> simp [p, Nat.succ_le_of_lt Q_nonneg_diagonal]) k X fun o => isWeightedHomogeneous_X ℂ _ o
  rw [aeval_X_left_apply, ← height_ratio_of_proportional, weighted_homogeneous_kernel_iff_vanishes_on_u f1] at f2
  obtain ⟨m, q, q_bracket_bound, pm_identity⟩ : ∃ (m : ℕ) (q : _), optionEquivLeft ℂ _ F = (Polynomial.X - Polynomial.C 0) ^ m * q ∧
      ¬Polynomial.X - Polynomial.C 0 ∣ q := ⟨_, Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 f_i_nonzero) 0⟩
  rw [map_zero, sub_zero] at q_bracket_bound pm_identity
  have h1 := weighted_homog_coeff_homogeneous f1 m
  rw [q_bracket_bound, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
  obtain ⟨G, rfl⟩ := (optionEquivLeft ℂ _).surjective q
  rw [← optionEquivLeft_X_none, ← map_pow, ← map_mul, (optionEquivLeft ℂ _).injective.eq_iff] at q_bracket_bound
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero (mt Polynomial.X_dvd_iff.2 pm_identity)
  obtain ⟨n, n1, shift_two⟩ := scaled_product_sum (homogeneous_polynomial_dehomogenization.eval_option_to_var ((optionEquivLeft ℂ _ G).coeff 0)) fun e => hμ (by
    rw [← homogeneous_polynomial_dehomogenization.eval_option_coeff h1 (mem_support_iff.2 hμ), e]; rfl)
  obtain ⟨v, v1, v2⟩ := ho fun i => n i
  rcases zero_locus_integral_domain (ω := ω) (P := f ^ m) (P' := aeval p G) fun v boolean_component_weight => by
      have := f2 v boolean_component_weight
      rw [q_bracket_bound, map_mul, map_pow, eval_X] at this
      rw [aeval_evaluation_formula, map_pow]
      exact this with h2 | h2
  · exact fun v boolean_component_weight => eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans (h2 v boolean_component_weight))
  · refine absurd ((homogeneous_polynomial_dehomogenization.eval2_drop_first_commutes (RingHom.id ℂ) _ _).trans ((eval_optionEquivLeft_coeff_zero G _).trans (Eq.trans ?_ ((aeval_evaluation_formula _ _ _).symm.trans (h2 v v1))))) shift_two
    refine congrArg (fun x => eval x G) (funext fun o => ?_)
    rcases o with _ | i
    · exact (h0 v v1 n (fun i => (n1 i).trans ((homogeneous_polynomial_dehomogenization.drop_first_total_degree_bound h1).trans (Nat.sub_le _ _))) v2).symm
    · cases i using Fin.cases <;> simp [p, ← v2]

theorem le_pointwise_from_family {A : Type} [Fintype κ] {Y : Set A} {B : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : structure_ambient_group_axioms Y B k a b) {y : A} (hy : y ∈ Y) :
    Le B k (a y) (b y) := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h
  refine ⟨fun O ρ hρ => ?_, fun φ => pow_four_le_two_pow φ _ _ ?_⟩
  · have cross_block_apply : ∀ c : ℂ, IsIntegral ℤ c → c ∈ O := fun c hc => by
      obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 hc.tower_top
      exact x.2
    obtain ⟨q, q_bracket_bound, -, pm_identity⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap O ℂ)
      (P.map (eval fun i => ρ * b y i))).2 fun m => ⟨⟨eval (fun i => ρ * b y i) (P.coeff m), by
        rw [eval_eq]
        exact sum_mem fun μ _ => mul_mem (cross_block_apply _ ((p2 m).2 μ)) (prod_mem fun i _ => pow_mem (hρ i) _)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩) (p1.map _)
    obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ) (x := ρ ^ k * a y)).1 ⟨q, pm_identity, by
      rw [← Polynomial.eval_map, q_bracket_bound, Polynomial.eval_map]
      exact (countability_and_automorphisms.homogeneous_scaling_identity (RingHom.id ℂ) (fun m => (p2 m).1) ρ (a y) (b y)).trans (mul_eq_zero_of_right _ (two_pow_le_ack_three y hy))⟩
    exact hx ▸ x.2
  · refine Eq.trans ?_ ((Polynomial.hom_eval₂ _ _ φ.toRingHom _).symm.trans ((congrArg _ (two_pow_le_ack_three y hy)).trans (map_zero _)))
    exact congrArg (fun f => P.eval₂ f _) (comp_eval₂Hom (RingHom.id ℂ) (b y) φ.toRingHom).symm
theorem monic_weighted_component_property [Fintype τ] {k : ℕ} {H : MvPolynomial (Option τ) ℂ} (m : (optionEquivLeft ℂ τ H).Monic) {n : ℕ}
    (hn : (optionEquivLeft ℂ τ H).natDegree = n) (n0 : 0 < n) : monic_weighted_homogeneous_structure k n (weightedHomogeneousComponent (option_degree_weight k) (n * k) H) := by
  classical
  have h1 : (optionEquivLeft ℂ τ (weightedHomogeneousComponent (option_degree_weight k) (n * k) H)).natDegree ≤ n := by
    rw [natDegree_optionEquivLeft] at hn ⊢
    exact degreeOf_le_iff.2 fun μ hμ => degreeOf_le_iff.1 hn.le μ
      (Finset.mem_filter.1 (support_weightedHomogeneousComponent (w := option_degree_weight k) (n * k) H ▸ hμ)).1
  have h2 : (optionEquivLeft ℂ τ (weightedHomogeneousComponent (option_degree_weight k) (n * k) H)).coeff n = 1 := by
    ext μ
    rw [optionEquivLeft_coeff_coeff, coeff_weightedHomogeneousComponent, ← optionEquivLeft_coeff_coeff,
      show (optionEquivLeft ℂ τ H).coeff n = 1 from hn ▸ m.coeff_natDegree, coeff_one]
    by_cases h : 0 = μ
    · subst h; simp [Finsupp.weight_eq_sum, Fintype.sum_option]
    · simp [h]
  exact ⟨n0, weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 (h2.trans_ne one_ne_zero), Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h1 h2⟩
theorem algebraic_independence_criterion_algebraic_independence_zero_locus {𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] [Algebra.FiniteType ℂ 𝔄] [Fintype τ] [Fintype Λ] (s γ : τ → 𝔄)
    (hγ : AlgebraicIndependent ℂ γ) (b : Λ → 𝔄) (hb : ∀ T : Subalgebra ℂ 𝔄, compatible_subring_structure T → (∀ j, s j ∈ T) → ∀ i, b i ∈ T)
    (hs : ∀ T : Subalgebra ℂ 𝔄, compatible_subring_structure T → (∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) → (∀ i, b i ∈ T) → ∀ x, x ∈ T) (a p h : 𝔄) (p0 : p ≠ 0)
    (H : ∀ N₀, ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : 𝔄 →ₐ[ℂ] ℂ, χ p ≠ 0 → (∀ i, ‖χ (b i)‖ ≤ R) → ‖χ a‖ ^ N * ‖χ p‖ ≤ K * ‖χ h‖) :
    AlgebraicIndependent ℂ s ∧ ∃ H : MvPolynomial (Option τ) ℂ, (optionEquivLeft ℂ τ H).Monic ∧
      0 < (optionEquivLeft ℂ τ H).natDegree ∧ aeval (fun o : Option τ => o.elim a s) H = 0 := by
  have al : ∀ (P : Type) [CommRing P] [IsDomain P] [Algebra ℂ P] [Algebra P 𝔄] [IsScalarTower ℂ P 𝔄],
      (∀ j, ∃ p, algebraMap P 𝔄 p = s j) → Algebra.IsAlgebraic P 𝔄 := fun P _ _ _ _ _ h => by
    have c : compatible_subring_structure ((Subalgebra.algebraicClosure P 𝔄).restrictScalars ℂ) := fun x hx => by
      have hx' : IsIntegral (Subalgebra.algebraicClosure P 𝔄) x := hx
      exact hx'.trans_isAlgebraic P
    exact ⟨hs _ c (fun x y hy y0_in_domain_X hx => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero y0_in_domain_X) hy hx) (hb _ c fun j => by
      obtain ⟨p, hp⟩ := h j
      exact hp ▸ isAlgebraic_algebraMap p)⟩
  have := al (Algebra.adjoin ℂ (Set.range s)) fun j => ⟨⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩
  have ind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ s hγ.cardinalMk_le_trdeg).1
  let _ := (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval s).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) 𝔄 := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have := al (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X s j⟩
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial τ ℂ) 𝔄
  have hα := integral_criterion_via_character_bounds (τ := τ) a p h p0 b (hb ((integralClosure (MvPolynomial τ ℂ) 𝔄).restrictScalars ℂ)
    (fun y hy => isIntegral_trans (R := MvPolynomial τ ℂ) (A := integralClosure (MvPolynomial τ ℂ) 𝔄) y hy)
    fun j => aeval_X (R := ℂ) s j ▸ isIntegral_algebraMap (x := X j)) fun N₀ => by
      obtain ⟨N, n1, shift_two⟩ := H N₀
      refine ⟨N, n1, fun R => (shift_two R).imp fun K hK => ⟨hK.1, fun χ hχ => hK.2 ⟨χ, fun r => ?_⟩⟩⟩
      exact (congrArg χ (aeval_C s r).symm).trans (hχ r)
  obtain ⟨H, hH⟩ := (optionEquivLeft ℂ τ).surjective (minpoly (MvPolynomial τ ℂ) a)
  exact ⟨ind, H, hH ▸ minpoly.monic hα, hH ▸ minpoly.natDegree_pos hα, by rw [← opt, hH]; exact minpoly.aeval _ a⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.V
