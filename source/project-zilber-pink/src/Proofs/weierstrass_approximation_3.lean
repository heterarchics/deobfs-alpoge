import Proofs.p_adic_quotient_completion
import Proofs.derivative_ideal_membership
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.p_adic_quotient_completion
open filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion Polynomial
open MvPowerSeries (constantCoeff)
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {W : Type} [CommRing W] {U : presentation_data_pade_approximation_main p W m}

variable (U) in
def exp_bound_exponential_bounds_separability_subfields (θ : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) : Prop := U.root_system_parameters (constantCoeff.comp θ) θ
variable (U) in
def good_function_structure_probabilistic_independence_bounds (𝓡 : (U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W → Prop) : Prop := ∃ (h : U.S) (V : presentation_data_pade_approximation_main p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ parabolic_automorphism_structure U V π ∧ ∀ θ u, 𝓡 θ u → exp_bound_exponential_bounds_separability_subfields U θ → IsUnit (θ h) → ∃ θ' : V.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W, θ'.comp π = θ ∧ θ' y = u
variable {𝓡 : (U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W → Prop}

theorem exp_bound_exponential_bounds_separability_subfields.theta_image_set (e2 : p_henselian_separation_property) (w : growth_condition_siegel_parabolic_covering p W) (d : U.data_structure_height_bounds_and_theta_series_approximation) {θ} (h : exp_bound_exponential_bounds_separability_subfields U θ) : truncation_cone_approximation p θ := fun a ha => by
  obtain ⟨s, s1, s2⟩ := (e2 p W m U w _ (show (constantCoeff.comp θ).comp U.j = _ by
    rw [RingHom.comp_assoc, h.1]; exact MvPowerSeries.constantCoeff_comp_C)).2 θ h a 0
    (Ideal.span_mono (by simp) (mem_span_singleton.2 ha))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 s2
  by_contra h
  refine p_prime_ideal_mul_not_dvd d (a := s) (fun h' => p_prime_ideal_one_not_dvd w.2.2.1.isPrime ?_) h ⟨x, by linear_combination -e⟩
  have := map_dvd (constantCoeff.comp θ) h'
  rw [map_natCast] at this
  exact this.trans s1.dvd

theorem good_function_structure_probabilistic_independence_bounds.add_union_x (d : U.data_structure_height_bounds_and_theta_series_approximation) {α : Type} {s : Set α} (hs : s.Finite) (𝓢 : α → (U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W → Prop)
    (h : ∀ a ∈ s, good_function_structure_probabilistic_independence_bounds U (𝓢 a)) (c : ∀ θ u, 𝓡 θ u → exp_bound_exponential_bounds_separability_subfields U θ → ∃ a ∈ s, 𝓢 a θ u) : good_function_structure_probabilistic_independence_bounds U 𝓡 := by
  haveI := hs.fintype
  choose g V π y h1 h2 h3 using fun a : s => h a a.2
  refine ⟨∏ a, g a, iInf_mem_x V, RingHom.pi π, y, Finset.prod_induction _ (fun x => ¬ (p : U.S) ∣ x) (fun _ _ => p_prime_ideal_mul_not_dvd d) (p_prime_ideal_one_not_dvd d)
    fun a _ => h1 a, ⟨RingHom.ext fun x => funext fun a => RingHom.congr_fun (h2 a).1 x, fun i => funext fun a => (h2 a).2 i⟩,
    fun θ u a b e => ?_⟩
  obtain ⟨i, hi, a⟩ := c θ u a b
  obtain ⟨θ', e1, e2⟩ := h3 ⟨i, hi⟩ θ u a b (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) e)
  exact ⟨θ'.comp (Pi.evalRingHom (fun a => (V a).S) ⟨i, hi⟩), e1, e2⟩

theorem good_function_structure_probabilistic_independence_bounds.pull (w : growth_condition_siegel_parabolic_covering p W) (d : U.data_structure_height_bounds_and_theta_series_approximation) {V : presentation_data_pade_approximation_main p W m} {π} (hm : parabolic_automorphism_structure U V π) {h : U.S} (h0 : ¬ (p : U.S) ∣ h)
    (fiber_norm_scaling : ∀ b, ¬ (p : V.S) ∣ b → ∃ a c, ¬ (p : U.S) ∣ a ∧ (p : V.S) ∣ π a - b * c) {𝓢} (g : good_function_structure_probabilistic_independence_bounds V 𝓢)
    (c : ∀ θ u, 𝓡 θ u → IsUnit (θ h) → ∃ θ' : V.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W, θ'.comp π = θ ∧ 𝓢 θ' u) : good_function_structure_probabilistic_independence_bounds U 𝓡 := by
  obtain ⟨b, V', π', y, h1, h2, h3⟩ := g
  obtain ⟨a, x, a0, e⟩ := fiber_norm_scaling b h1
  refine ⟨h * a, V', π'.comp π, y, p_prime_ideal_mul_not_dvd d h0 a0, composition_of_morphism hm h2, fun θ u r X un => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨θ', rfl, r'⟩ := c θ u r un.1
  replace e := map_dvd θ' e
  rw [map_natCast, map_sub, map_mul] at e
  obtain ⟨b_2, rfl, e2⟩ := h3 θ' u r' ⟨by rw [← hm.1]; exact X.1, rfl, fun i => by rw [← hm.2]; exact X.2.2 i⟩
    (isUnit_of_mul_isUnit_left (is_unit_mod_p_adic (pad_prefix w.2.1).2 un.2 e))
  exact ⟨b_2, rfl, e2⟩

def triangular_group_structure (N : ℕ) (P : U.S[X]) (y : U.S) (n : ℕ) (θ : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) (u : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) : Prop :=
  P.eval₂ θ u = 0 ∧ ¬ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) ^ N ∣ P.derivative.eval₂ θ u ∧ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) ^ n ∣ u - θ y

variable (el : formal_etale_algebraic_uniqueness) (ex : etale_mod_p_lifting) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (w : growth_condition_siegel_parabolic_covering p W) (d : U.data_structure_height_bounds_and_theta_series_approximation)

include e1 e2 w d in
theorem lift_to_extended_index (N : ℕ) (P : U.S[X]) (y : U.S) : good_function_structure_probabilistic_independence_bounds U (triangular_group_structure N P y N) := by
  by_cases h : ∃ θ u, triangular_group_structure N P y N θ u ∧ exp_bound_exponential_bounds_separability_subfields U θ
  swap
  · exact .add_union_x d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) fun θ u a b => (h ⟨θ, u, a, b⟩).elim
  obtain ⟨lattice_height_bound, u₀, ⟨a1, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := h
  have diag_combine : p_adic_complete_regular p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) := pad_prefix w.2.1
  have n1 : ¬ (p : U.S) ^ N ∣ P.derivative.eval y := fun e => a2 (by
    have a := map_dvd lattice_height_bound e
    have b := a3.trans (sub_dvd_eval_sub u₀ (lattice_height_bound y) (P.derivative.map lattice_height_bound))
    rw [eval_map, eval_map, eval₂_hom] at b
    rw [map_pow, map_natCast] at a
    simpa using dvd_add a b)
  obtain ⟨a, c, hc, c0⟩ := exists_pi_factorization ⟨N, n1⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = a + r + 1 := Nat.exists_eq_add_of_lt (not_le.1 fun e => n1 (hc ▸ (pow_dvd_pow _ e).mul_right c))
  obtain ⟨H, hH⟩ := binomExpansion (P.map C) (C y) (C ((p : U.S) ^ (a + r + 1)) * X)
  have T : ∀ (θ : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) v, P.eval₂ θ (θ y + p ^ (a + r + 1) * v) = θ (P.eval y) +
      p ^ (a + (a + r + 1)) * (θ c * v + p * (C ((p : U.S) ^ r) * H * X ^ 2).eval₂ θ v) := fun θ v => by
    have := congrArg (eval₂ θ v) hH
    rw [derivative_map, eval_map, eval_map, eval_map, eval₂_hom, eval₂_hom, hc, ← comp, eval₂_comp] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at this ⊢
    simp only [map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  generalize C ((p : U.S) ^ r) * H * X ^ 2 = Q at T
  obtain ⟨b, hb⟩ : (p : U.S) ^ (a + (a + r + 1)) ∣ P.eval y := p_etale_reflects_divisibility (a_le_t_minus_invR_times_J_with_Q.theta_image_set e2 w d) diag_combine.1 _ (by
    obtain ⟨v, e⟩ := a3
    rw [sub_eq_iff_eq_add'.1 e, T, add_eq_zero_iff_eq_neg] at a1
    rw [a1, dvd_neg]; exact dvd_mul_right _ _)
  obtain ⟨V, π, hm, un, -, -, hV⟩ := (e1 p W m U w).2.2.2.2.1 c
  obtain ⟨c', hc'⟩ := un.exists_right_inv
  obtain ⟨v₀, boolean_component_weight⟩ := adic_contractive_fixed_point V.pad.2 (fun (v : Unit → V.S) _ => -c' * (π b + p * Q.eval₂ π (v ()))) fun k v v' z _ => by
    have := (mem_p_adic_ideal_iff_dvd.1 (z ())).trans (sub_dvd_eval_sub _ _ (Q.map π))
    rw [eval_map, eval_map] at this
    rw [mem_p_adic_ideal_iff_dvd, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact (mul_dvd_mul_left _ this).mul_left _
  refine ⟨c, V, π, π y + p ^ (a + r + 1) * v₀ (), c0, hm, ?_⟩
  rintro θ u ⟨bound_iterated, -, v, e⟩ - un
  obtain ⟨θ', rfl, -⟩ := hV _ θ diag_combine.2 un
  refine ⟨θ', rfl, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e] at bound_iterated ⊢
  rw [T, hb, map_mul, map_pow, map_natCast, ← mul_add, (diag_combine.1.pow _).left.mul_left_eq_zero_iff] at bound_iterated
  have k_leq_R_bound := congrArg θ' (congrFun boolean_component_weight ())
  have card_le_two_pow_T := congrArg θ' hc'
  simp only [map_mul, map_add, map_neg, map_natCast, map_pow, hom_eval₂, map_one, RingHom.comp_apply] at bound_iterated k_leq_R_bound card_le_two_pow_T un ⊢
  obtain ⟨s, hs⟩ := sub_dvd_eval_sub (θ' (v₀ ())) v (Q.map (θ'.comp π))
  rw [eval_map, eval_map] at hs
  have block_matrix_assembly : IsUnit (θ' (π c) + p * s) := is_unit_mod_p_adic diag_combine.2 un ⟨-s, by ring⟩
  rw [sub_eq_zero.1 (block_matrix_assembly.mul_right_eq_zero.1 (show _ * (θ' (v₀ ()) - v) = 0 by
    linear_combination -bound_iterated - p * hs - θ' (π c) * k_leq_R_bound - (θ' (π b) + p * eval₂ (θ'.comp π) (θ' (v₀ ())) Q) * card_le_two_pow_T))]

include el ex e1 e2 w d in
theorem approximate_function (N n : ℕ) (ih : ∀ V : presentation_data_pade_approximation_main p W m, V.data_structure_height_bounds_and_theta_series_approximation → ∀ P y, good_function_structure_probabilistic_independence_bounds V (triangular_group_structure N P y (n + 1))) (P : U.S[X]) (y : U.S) :
    good_function_structure_probabilistic_independence_bounds U (triangular_group_structure N P y n) := by
  have diag_combine : p_adic_complete_regular p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) := pad_prefix w.2.1
  set Q := P.comp (C y + C ((p : U.S) ^ n) * X) with hQ
  have ev : ∀ (F : U.S[X]) (θ : U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) v, (F.comp (C y + C ((p : U.S) ^ n) * X)).eval₂ θ v =
      F.eval₂ θ (θ y + p ^ n * v) := fun F θ v => by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, map_natCast]
  by_cases Q_nonneg_diagonal : Q = 0
  · refine .add_union_x d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) ?_
    rintro θ u ⟨-, a, v, e⟩ -
    have := congrArg (fun F => (derivative F).eval₂ θ v) Q_nonneg_diagonal
    simp only [hQ, derivative_comp, derivative_add, derivative_C, derivative_C_mul_X, zero_add, eval₂_mul, eval₂_C, ev,
      derivative_zero, eval₂_zero] at this
    rw [map_pow, map_natCast, (diag_combine.1.pow _).left.mul_left_eq_zero_iff, ← sub_eq_iff_eq_add'.1 e] at this
    exact (a (this ▸ dvd_zero _)).elim
  obtain ⟨a, Q₁, h1, h2⟩ := exists_pi_factorization (π := C (p : U.S)) (x := Q) ((valuation_descent U.pad (leadingCoeff_ne_zero.2 Q_nonneg_diagonal)).imp fun k h e =>
    h (by rw [← C_pow, C_dvd_iff_dvd_coeff] at e; exact e _))
  obtain ⟨k, _, _, _, q, hq⟩ := lift_zmod_equidistribution_approximation w
  haveI := Fact.mk w.1
  haveI := (e1 p W m U w).1
  haveI : IsDomain (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m k) := NoZeroDivisors.to_isDomain _
  have ρ := hq.final_property (m := m)
  have bad_prime_condition : Q₁.map (map_int_poly_to_rat p _) ≠ 0 := fun e => h2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (quotient_mk_satisfies_condition.2 _).1 (by
    rw [← coeff_map, e, coeff_zero]))
  refine .add_union_x d (s := {I : Ideal (U.S ⧸ project_onto_lie_g p U.S)[X] | (I.IsPrime ∧ Q₁.map (map_int_poly_to_rat p _) ∈ I ∧ ∀ c, C c ∈ I → c = 0) ∧ ∃ G ∈ I, derivative G ∉ I})
    ((finite_prime_ideals_containing_poly bad_prime_condition).subset fun I h => h.1) (fun I θ u => triangular_group_structure N P y n θ u ∧ ∃ (v : _) (g : U.S ⧸ project_onto_lie_g p U.S →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m k), u = θ y + p ^ n * v ∧
      g.comp (map_int_poly_to_rat p _) = (MvPowerSeries.map q).comp θ ∧ ∀ r ∈ I, r.eval₂ g (MvPowerSeries.map q v) = 0) ?_ fun θ u r X => ?_
  · rintro I ⟨⟨_, -, inv_gamma_mul_eq_one⟩, G, iterate_three_eq_compose, iterate_four_eq_compose⟩
    obtain ⟨T, _, _, f, x, s, f1, s0, f2, l_fixes_vector_c⟩ := tale_universal_property_from_prime_ideal inv_gamma_mul_eq_one iterate_three_eq_compose iterate_four_eq_compose
    obtain ⟨B, _, i, t, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := ex p _ T f U.pad.1 f1
    have ht : divisibility_structure p t := ⟨k_leq_R_bound, fun x => by rw [← RingHom.mem_ker, card_le_two_pow_T, mem_span_singleton]⟩
    have etale_and_subring : induces_etale_map_mod_p p i := (etale_iff_lift_through_p_adic_completion quotient_mk_satisfies_condition ht).2 ⟨f, f1, block_matrix_assembly.symm⟩
    obtain ⟨x, rfl⟩ := k_leq_R_bound x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine .pull w d (V := ext U i bound_iterated etale_and_subring) (π := i) ⟨rfl, fun _ => rfl⟩ (mt (quotient_mk_satisfies_condition.2 s).2 s0) (fun (b : B) index_three => ?_)
      (ih _ (show (project_onto_lie_g p B).IsPrime from card_le_two_pow_T ▸ RingHom.ker_isPrime t) (P.map i) (i y + (p : B) ^ n * x)) ?_
    · obtain ⟨a, a0, c, e⟩ := f2 _ (mt (ht.2 b).1 index_three)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, rfl⟩ := k_leq_R_bound c
      exact ⟨a, c, mt (quotient_mk_satisfies_condition.2 a).2 a0, ht.eq.1 ((RingHom.congr_fun block_matrix_assembly a).trans (e.trans (map_mul t _ _).symm))⟩
    · rintro θ _ ⟨⟨r1, r2, -⟩, v, g, rfl, g1, g2⟩ un
      obtain ⟨g', rfl, analytic_zeta_polynomial_dependence_result⟩ := l_fixes_vector_c _ g _ ((RingHom.congr_fun g1 s).symm ▸ un.map (MvPowerSeries.map q) :) g2
      obtain ⟨θ', t1, rfl⟩ := p_adic_hensellifting el w.1 bound_iterated etale_and_subring diag_combine.2 ρ θ (g'.comp t) (by rw [RingHom.comp_assoc, block_matrix_assembly]; exact g1)
      refine ⟨θ', rfl, (eval₂_map i θ' _).trans r1, fun e => r2 ?_, ?_⟩
      · rw [← eval₂_map, ← derivative_map]; exact e
      · show _ ∣ θ' (i y) + _ - θ' (i y + (p : B) ^ n * x)
        rw [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ (ρ.eq.1 (analytic_zeta_polynomial_dependence_result.symm.trans (RingHom.congr_fun t1 x).symm))
  · obtain ⟨v, e⟩ := r.2.2
    rw [sub_eq_iff_eq_add'] at e
    obtain ⟨g, g1⟩ := (quotient_mk_satisfies_condition (p := p)).bounded_factorial_instance ((MvPowerSeries.map q).comp θ) ρ.integrable_zero_2
    have z : (Q₁.map (map_int_poly_to_rat p _)).eval₂ g (MvPowerSeries.map q v) = 0 := by
      have := r.1
      rw [e, ← ev, ← hQ, h1, eval₂_mul, eval₂_pow, eval₂_C, map_natCast, (diag_combine.1.pow _).left.mul_left_eq_zero_iff] at this
      rw [eval₂_map, g1, ← hom_eval₂, this, map_zero]
    refine ⟨RingHom.ker (eval₂RingHom g (MvPowerSeries.map q v)), ⟨⟨RingHom.ker_isPrime _, z, fun c h => ?_⟩, ?_⟩,
      r, v, g, e, g1, fun _ h => h⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (quotient_mk_satisfies_condition.2 c).2 (X.theta_image_set e2 w d c ((ρ.2 _).1 ((RingHom.congr_fun g1 c).symm.trans ((eval₂_C g (MvPowerSeries.map q v)).symm.trans h))))
    · obtain ⟨f, f1, f2⟩ := (etale_iff_lift_through_p_adic_completion hq.to_mvpolynomial quotient_mk_satisfies_condition).1 U.etale_and_subring
      have l_fixes_vector_c : ∀ x, g (f (MvPolynomial.map q x)) = MvPowerSeries.map q (θ (MvPolynomial.eval₂Hom U.j U.t x)) := fun x =>
        (congrArg g (RingHom.congr_fun f2 x)).trans (RingHom.congr_fun g1 _)
      obtain ⟨P₀, P0, hP⟩ := etale_descend_polynomial_root f1 g _ bad_prime_condition z
      obtain ⟨G, h_main_conjunction, G2⟩ := nonzero_root_derivative_existence (p := p) (MvPowerSeries.pderiv (R := k)) (fun i => g (f (.X i))) (fun i j => by
        rw [← MvPolynomial.map_X q, l_fixes_vector_c, MvPolynomial.eval₂Hom_X', X.2.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          map_add, MvPowerSeries.pderiv_C, zero_add, MvPowerSeries.pderiv_X, Pi.single_apply]
        simp only [eq_comm]) _ (g.comp f) (fun c => by
        obtain ⟨c, rfl⟩ := hq.1 c
        rw [RingHom.comp_apply, ← MvPolynomial.map_C q, l_fixes_vector_c, MvPolynomial.eval₂Hom_C,
          show θ (U.j c) = MvPowerSeries.C c from RingHom.congr_fun X.1 c, MvPowerSeries.map_C]; rfl) (fun _ => rfl) P0 hP
      exact ⟨G.map f, (eval₂_map f g _).trans h_main_conjunction, fun h => G2 (by rw [← eval₂_map, ← derivative_map]; exact h)⟩

include el ex e1 e2 in
theorem main_theorem_direct : p_henselian_polynomial_root_lifting := fun p W _ m U w d P P0 => by
  have diag_combine : p_adic_complete_regular p (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) := pad_prefix w.2.1
  have all : ∀ N j n, n + j = N → ∀ V : presentation_data_pade_approximation_main p W m, V.data_structure_height_bounds_and_theta_series_approximation → ∀ P y, good_function_structure_probabilistic_independence_bounds V (triangular_group_structure N P y n) := fun N j => by
    induction j with
    | zero => rintro n rfl V d; exact lift_to_extended_index e1 e2 w d n
    | succ j ih => exact fun n e V d => approximate_function el ex e1 e2 w d N n (ih (n + 1) (by omega))
  haveI := affine_set U.pad d
  haveI := affine_set w.2.1 w.2.2.1.isPrime
  haveI : IsDomain (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m W) := NoZeroDivisors.to_isDomain _
  haveI := (e1 p W m U w).1
  haveI : CharZero U.S := charZero_of_inj_zero fun n hn => by_contra fun n0 => by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow, (U.pad.1.pow _).left.mul_left_eq_zero_iff] at hn
    have := (Nat.coprime_ordCompl w.1 n0).cast (R := U.S)
    rw [hn, isCoprime_zero_right] at this
    exact p_prime_ideal_one_not_dvd d this.dvd
  obtain ⟨h, V, π, y, a, b, c⟩ : good_function_structure_probabilistic_independence_bounds U fun θ u => P.eval₂ θ u = 0 := by
    refine .add_union_x d (finite_prime_ideals_containing_poly P0) (fun I θ u => ∀ r ∈ I, r.eval₂ θ u = 0) ?_ fun θ u r X =>
      ⟨RingHom.ker (eval₂RingHom θ u), ⟨RingHom.ker_isPrime _, r, fun c h => krull_intersection_zero U.pad.2 fun k => mem_p_adic_ideal_iff_dvd.2
        (p_etale_reflects_divisibility (X.theta_image_set e2 w d) diag_combine.1 k (by rw [(eval₂_C θ u).symm.trans h]; exact dvd_zero _))⟩, fun _ h => h⟩
    rintro I ⟨_, i_two_ge_one, inv_gamma_mul_eq_one⟩
    obtain ⟨G, g1, g2⟩ := beta_equality_under inv_gamma_mul_eq_one P0 i_two_ge_one
    obtain ⟨c, c0, b, e⟩ := prime_ideal_constant_divisibility P0 i_two_ge_one (mt Ideal.Quotient.eq_zero_iff_mem.1 g2)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨N, hN⟩ := valuation_descent U.pad c0
    refine .add_union_x d (Set.finite_singleton ()) (fun _ => triangular_group_structure N G 0 0) (fun _ _ => all N N 0 (zero_add N) U d G 0) fun θ u r X =>
      ⟨(), rfl, r G g1, fun h => hN (p_etale_reflects_divisibility (X.theta_image_set e2 w d) diag_combine.1 N ?_), by simp⟩
    have := r _ e
    rw [eval₂_sub, eval₂_C, eval₂_mul, sub_eq_zero] at this
    exact this ▸ h.mul_right _
  refine ⟨h, V, π, y, a, b, fun z _ un θ u e r => ?_⟩
  obtain rfl := e.2.1
  exact c θ u r e (MvPowerSeries.isUnit_iff_constantCoeff.2 un)

end almost_complex_lattice_automorphic.pade_approximation_main.p_adic_quotient_completion
