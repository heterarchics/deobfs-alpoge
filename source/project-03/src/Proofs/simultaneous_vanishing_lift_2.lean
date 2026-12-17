module
public import Proofs.cyclotomic_quotient_hom_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : main_estimates_and_descent a F) :
    main_estimates_and_descent b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem variable_has_bounded_coeff {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : main_estimates_and_descent b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hab hb, hz⟩

private theorem cyclotomic_coeff_bound {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((Polynomial.cyclotomic n ℤ).coeff i).natAbs ≤ 2 ^ n := by
  have hm := Polynomial.cyclotomic.monic n ℤ
  have hroots : ∀ z ∈ ((Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.map_cyclotomic] at hz
    have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
    rw [Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero n ℂ), Polynomial.isRoot_cyclotomic_iff] at hz
    exact (hz.norm'_eq_one hn.ne').le
  have h := Polynomial.coeff_le_of_roots_le i hm (IsAlgClosed.splits _) hroots
  rw [Polynomial.coeff_map, one_pow, one_mul, eq_intCast, Complex.norm_intCast] at h
  have h2 : (((Polynomial.cyclotomic n ℤ).natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num)
      ((Polynomial.natDegree_cyclotomic n ℤ).le.trans (Nat.totient_le n)))
  have h3 : (((Polynomial.cyclotomic n ℤ).coeff i).natAbs : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans h2
  exact_mod_cast h3

private def ring_hom_def_simultaneous_vanishing_lift (g : ℕ) : fraction_ring_of_integral_domain g →+* complex_extension_type g := fraction_ring_lift_to_target g

private theorem ring_hom_eval_identity (P : structure_weighted_generators g M) :
    kernel_eval_hom (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) = P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
  ext G
  have h : aeval (fun l => ring_hom_def_simultaneous_vanishing_lift g (P.eval_map_cyclotomic_quotient_ring_construction l)) G = ring_hom_def_simultaneous_vanishing_lift g (aeval P.eval_map_cyclotomic_quotient_ring_construction G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => ring_hom_def_simultaneous_vanishing_lift g (P.eval_map_cyclotomic_quotient_ring_construction l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (ring_hom_def_simultaneous_vanishing_lift g).injective, P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction]

private theorem evaluation_at_root_eq_ideal (P : structure_weighted_generators g M) (k : Type) [Field k] (ω : k) :
    lead_from_matrix (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) (X (Sum.inr P.root)) ω = root_specialization_ideal P k ω := by
  rw [lead_from_matrix, ring_hom_eval_identity]
  rfl

private theorem aeval_weighted_homogeneous_zero_component {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem weight_pair_relation (P : structure_weighted_generators g M) (s : P.witt_polynomial_data_index_type) :
    is_d_integral_element (P.action_2 s) (P.eval_map_cyclotomic_quotient_ring_construction s) := by
  cases s with
  | inl a => exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_generator M a)
  | inr y => exact P.wt_d_integral y

private def zero_weight_projection_simultaneous_vanishing_lift (P : structure_weighted_generators g M) (R : Type) [CommRing R] :
    MvPolynomial P.witt_polynomial_data_index_type R →ₐ[R] MvPolynomial P.witt_polynomial_data_index_type R :=
  aeval fun i => if P.action_2 i = 0 then X i else 0

private theorem zero_weight_preserves_ideal (P : structure_weighted_generators g M) {G : MvPolynomial P.witt_polynomial_data_index_type ℤ} (hG : G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) :
    zero_weight_projection_simultaneous_vanishing_lift P ℤ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
  rw [zero_weight_projection_simultaneous_vanishing_lift, aeval_weighted_homogeneous_zero_component, P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction]
  exact weighted_homogeneous_component_eval_zero (weight_pair_relation P) ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).1 hG) 0

private theorem positive_weight_projects_to_zero (P : structure_weighted_generators g M) {G : MvPolynomial P.witt_polynomial_data_index_type ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.action_2 d) : zero_weight_projection_simultaneous_vanishing_lift P ℤ G = 0 := by
  classical
  rw [zero_weight_projection_simultaneous_vanishing_lift, aeval_weighted_homogeneous_zero_component, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem projection_commutes_with_int_map (P : structure_weighted_generators g M) (k : Type) [CommRing k] (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    zero_weight_projection_simultaneous_vanishing_lift P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (zero_weight_projection_simultaneous_vanishing_lift P ℤ G) := by
  set f := (zero_weight_projection_simultaneous_vanishing_lift P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (zero_weight_projection_simultaneous_vanishing_lift P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', zero_weight_projection_simultaneous_vanishing_lift, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem ideal_le_comap_projection (P : structure_weighted_generators g M) {k : Type} [Field k] (ω : k) :
    root_specialization_ideal P k ω ≤ (root_specialization_ideal P k ω).comap (zero_weight_projection_simultaneous_vanishing_lift P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, projection_commutes_with_int_map]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (zero_weight_preserves_ideal P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : zero_weight_projection_simultaneous_vanishing_lift P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [zero_weight_projection_simultaneous_vanishing_lift, structure_weighted_generators.action_2, P.wt_root_zero]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem two_homogeneous_classes_not_span_top (P : structure_weighted_generators g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.witt_polynomial_data_index_type k ⧸ root_specialization_ideal P k ω)]
    {G₁ G₂ : MvPolynomial P.witt_polynomial_data_index_type ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.action_2 d₁) (hG₂ : G₂.IsWeightedHomogeneous P.action_2 d₂) :
    Ideal.span {Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (root_specialization_ideal P k ω) (zero_weight_projection_simultaneous_vanishing_lift P k).toRingHom
    (ideal_le_comap_projection P ω)
  have existence_of_differentiable_determinant_function : ∀ (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.action_2 d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, projection_commutes_with_int_map,
      positive_weight_projects_to_zero P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact existence_of_differentiable_determinant_function G₁ d₁ h₁ hG₁; exact existence_of_differentiable_determinant_function G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.witt_polynomial_data_index_type k ⧸ root_specialization_ideal P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private theorem regular_sequence_from_conditions {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have h_deformation : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ h_deformation).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem iterated_quotient_mk_zero_iff {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem regular_in_iterated_quotient {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, iterated_quotient_mk_zero_iff] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, iterated_quotient_mk_zero_iff]
  exact h _ hz

theorem main_prime_specialization_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s B : ℕ} (hP : problem_structure P s) (hsB : s ≤ B) (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M)
    {σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M} {n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ}
    (h_lift_preserves_pair : valuation_bounded_pair_condition P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (h_bound_91 : ∀ f, main_estimates_and_descent B (W f)) (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    (h_param_power_bound : ∀ E, main_estimates_and_descent B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n))
    (h_linear_le_tower : ∀ k, main_estimates_and_descent B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₁) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1)
    (hk₂ : aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₂) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.action_2 (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.action_2 (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (root_specialization_ideal P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ root_specialization_ideal P k ω) ∧
        (∀ f, W f ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → MvPolynomial.map (Int.castRingHom k) (W f) ∉ root_specialization_ideal P k ω) ∧
        (∀ E, D E ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms → MvPolynomial.map (Int.castRingHom k) (D E) ∉ root_specialization_ideal P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.witt_polynomial_data_index_type k ⧸ root_specialization_ideal P k ω)
          [Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (root_specialization_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have shift_span_pair_third : prime_ideal_transfer_bounded_integral_presentation G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, weighted_monomial_function⟩ := hP.sized
  let lie_algebra_map_structure : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy
  let w : P.witt_polynomial_data_index_type → complex_extension_type g := fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)
  set b := G^[2] B with b_def_2
  have hg2 : 2 ≤ g := cone_satisfaction_2.1
  have omega1_relation : 0 < M := cone_satisfaction_2.2.1
  have group_action_jet_smoothness := hP.level
  have h_extra_bound_3 : B ≤ b := hG.le_iterate_self 2 B
  have quadratic_form_bound_by_rank : s ≤ b := hsB.trans h_extra_bound_3
  have z_sub_x_ne_zero : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have square_le_pow_log : M ^ 2 ≤ G^[1] B := hG.two_pow_q_le_C (i := 0) (by simp; omega) (by simp; omega)
  have h_eight_m_sq : 8 * M ^ 2 ≤ b := hG.dual_scalar_mul_le (i := 1) z_sub_x_ne_zero square_le_pow_log
  have h_gauge_approx_6 : lie_algebra_map_structure.good_tuple_structure_truncated_gauge_approximation b w := by
    refine ⟨weighted_monomial_function.1.trans quadratic_form_bound_by_rank, le_trans ?_ (weighted_monomial_function.2.1.trans quadratic_form_bound_by_rank), fun l => approx_bound_monotone_degree quadratic_form_bound_by_rank (weighted_monomial_function.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : main_estimates_and_descent b (X (Sum.inr P.root) : MvPolynomial P.witt_polynomial_data_index_type ℤ) := variable_has_bounded_coeff (by omega) _
  have monomial_map_eq : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have h_nat_degree_le : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans h_eight_m_sq
  have forall_degree_cond : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (cyclotomic_coeff_bound (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) h_eight_m_sq)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((ring_hom_def_simultaneous_vanishing_lift g).comp (algebraMap ℂ (fraction_ring_of_integral_domain g))).injective
    convert h' using 1
    simp only [w, structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction, Sum.elim_inr, P.root_of_unity_bounded_cover, root_of_unity_exponential]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.witt_polynomial_data_index_type ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      kernel_eval_hom w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (lead_from_matrix w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [evaluation_at_root_eq_ideal]
    exact cyclotomic_eval_ideal_prime cone_satisfaction_2 P ω hω
  have key := shift_span_pair_third lie_algebra_map_structure b P.witt_polynomial_data_index_type w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) h_gauge_approx_6 hu monomial_map_eq h_nat_degree_le
    forall_degree_cond hrel hcx
  have approx_comap_prop : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp h_prime_contains => ?_⟩
  have uniform_height_bound_for_large_k : b < p := by
    by_contra hle
    exact h_prime_contains (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (approx_comap_prop ▸ (hG.lower_tail_sup b).le)))
  have h_p_ge_eight : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [approx_comap_prop, Ne, CharP.cast_eq_zero_iff k p]
    exact h_prime_contains
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [evaluation_at_root_eq_ideal] at hprime hout
  have ideal_exclusion_hypothesis : ∀ h, main_estimates_and_descent B h → h ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms →
      MvPolynomial.map (Int.castRingHom k) h ∉ root_specialization_ideal P k ω := fun h hb hn =>
    (hout h (poly_degree_monotone_algebraic_independence_bounding h_extra_bound_3 hb) (by rwa [ring_hom_eval_identity])).1
  have hc₁ : ch k₁ ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    rw [P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, hk₁]
    exact fun h => h_lift_preserves_pair.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g))).1 h)
  refine ⟨hprime, fun k' hk' => ideal_exclusion_hypothesis _ (h_linear_le_tower k') hk', fun f hf => ideal_exclusion_hypothesis _ (h_bound_91 f) hf,
    fun E hE => ideal_exclusion_hypothesis _ (h_param_power_bound E) hE, ?_⟩
  have hreg := (hout (ch k₁) (poly_degree_monotone_algebraic_independence_bounding h_extra_bound_3 (h_linear_le_tower k₁)) (by rwa [ring_hom_eval_identity])).2 (ch k₂)
    (poly_degree_monotone_algebraic_independence_bounding h_extra_bound_3 (h_linear_le_tower k₂)) (ratio_membership_in_ring_of_integers h_lift_preserves_pair (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.witt_polynomial_data_index_type k ⧸ root_specialization_ideal P k ω) := Ideal.Quotient.isDomain _
  refine regular_sequence_from_conditions ?_ (regular_in_iterated_quotient hreg)
    (two_homogeneous_classes_not_span_top P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => ideal_exclusion_hypothesis _ (h_linear_le_tower k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
