import Proofs.hypothesis_structure_instances
import Proofs.log_factor_bound
import Proofs.additive_threshold_identity
import Proofs.transcendence_height_atlas

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open NumberField Module TopologicalSpace bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness smooth_proper_scheme_over_field
open bounded_height_framework.V.extended_scheme_height_properties (is_function_field_element derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2)

theorem monotone_degree_field_lifting_and_implicit_function_2 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (le : e ≤ e') (h : main_estimates_and_descent e H) : main_estimates_and_descent e' H :=
  ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩

theorem bounded_degree_finite_set (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | main_estimates_and_descent e H}.Finite := by
  classical
  have box : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have small {H : MvPolynomial σ ℤ} (hH : main_estimates_and_descent e H) (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
    by_cases hs : s ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
    · rw [MvPolynomial.mem_support_iff, not_not] at hs
      simp [hs]
  have low {H : MvPolynomial σ ℤ} (hH : main_estimates_and_descent e H) {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i < e + 1 :=
    Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1))
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (box.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    refine abs_le.1 ?_
    rw [← Int.natCast_natAbs]
    exact_mod_cast small hH _
  · intro H hH H' h_apply_9 T_r_determine_point
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have h := congrFun T_r_determine_point fun i => ⟨s i, hs.elim (low hH · i) (low h_apply_9 · i)⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

section
variable {k : Type} [Field k] {V : smooth_proper_scheme_over_field k}

theorem aeval_preserves_specialization_height_norm_convergence_estimate {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F) {σ : Type} (τ : σ → V.K)
    (hτ : ∀ j, is_function_field_element P.pt (τ j)) (H : MvPolynomial σ ℤ) : is_function_field_element P.pt (MvPolynomial.aeval τ H) ∧
      P.extend_eval_to_K (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.extend_eval_to_K ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ base_field_defined_at_point _ _, ?_⟩
    rw [h, P.evaluation_on_constants]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.evaluation_additive_quadratic_form_evaluation_properties hp.1 hr.1, hp.2, hr.2]
    exact ⟨(stalk_image_subring P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.evaluation_multiplicative_quadratic_form_evaluation_properties hp.1 (hτ j), hp.2]
    exact ⟨(stalk_image_subring P.pt).mul_mem hp.1 (hτ j), rfl⟩

theorem nonvanishing_locus_open (f : V.K) : IsOpen {x : V.X | regular_and_invertible x f} := isOpen_iff_forall_mem_open.2 fun x hx => by
  obtain ⟨U, hU, h⟩ := definedness_locally_persistent hx.2.1
  obtain ⟨U', hU', h'⟩ := definedness_locally_persistent hx.2.2
  exact ⟨U ∩ U', fun y hy => ⟨hx.1, h y hy.1, h' y hy.2⟩, U.isOpen.inter U'.isOpen, hU, hU'⟩

theorem divisor_is_closed (D : V.divisor_data) : IsClosed D.singular_locus :=
  ⟨isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := D.locally x
    refine ⟨U ∩ {y | regular_and_invertible y (D.eqn x)}, fun y hy no => no ?_, U.isOpen.inter (nonvanishing_locus_open _), hU, not_not.1 hx⟩
    have unit := (h y hy.1).analytic_family_inv.mul hy.2
    rwa [inv_div, div_mul_cancel₀ _ (D.divisor_eqn_nonzero x)] at unit⟩

theorem generic_point_satisfies_predicate {f : V.K} (h : f ≠ 0) : regular_and_invertible (genericPoint V.X) f :=
  ⟨h, generic_point_defined_everywhere _, generic_point_defined_everywhere _⟩

variable [NumberField k] {K D A : V.divisor_data} {g : ℕ}

theorem diagram_data_existence (atlas : variety_covering_property) (sigma_tendsto_at_top : ampleness_implies_effective_property) (dual : derivations_existence_statement) (rank : module_rank_equals_dimension)
    (form : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hK : K.exists_good_kahler_form) (hA : A.polynomial_growth_condition_kahler_form_growth_conditions) : ∃ g, Nonempty (atlas_data_structure K D A g) := by
  classical
  obtain ⟨m, σ, hσ⟩ := sigma_tendsto_at_top k V A hA
  obtain ⟨q, s, 𝒜, nonempty, eqn⟩ := atlas k V (Fin 3) ![K, D, A]
  choose f hf using eqn
  obtain ⟨φ, hφ⟩ := height_norm_convergence_estimate.exists_algebraic_independent_scaling rank dual form K hK 𝒜.τ 𝒜.independent
  choose sz log_height_upper_bound_height_bounds_and_monotonicity using (dual k V 𝒜.τ 𝒜.independent).1
  obtain ⟨b, hb⟩ := (Set.finite_range (sz ∘ Sum.elim (fun x : Fin (q + 1) × Fin s => 𝒜.t x.1 x.2)
    (Sum.elim (fun x : Fin 3 × Fin (q + 1) => f x.1 x.2) σ))).bddAbove
  have small {y : V.K} (le : sz y ≤ q + s + m + sz φ + b) : bounded_dependence_with_constant (q + s + m + sz φ + b) 𝒜.τ y := by
    obtain ⟨H, ne, size, zero⟩ := log_height_upper_bound_height_bounds_and_monotonicity y
    exact ⟨H, ne, monotone_degree_field_lifting_and_implicit_function_2 le size, zero⟩
  have all (x) := small ((hb ⟨x, rfl⟩).trans (Nat.le_add_left b _))
  exact ⟨_, ⟨⟨q, s, 𝒜, φ, f 0, f 1, f 2, m, σ, nonempty, ⟨by omega, fun i j => all (.inl (i, j))⟩,
    ⟨hφ, small (by omega)⟩, fun i => ⟨⟨hf 0 i, all (.inr (.inl (0, i)))⟩, ⟨hf 1 i, all (.inr (.inl (1, i)))⟩,
      hf 2 i, all (.inr (.inl (2, i)))⟩, hσ, by omega, fun l => all (.inr (.inr l))⟩⟩⟩

theorem exists_positive_integer_with_log_bound (S : Finset (theory_with_continuous_lub k)) : ∃ R : ℕ+, (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) ∧
    Real.log (R : ℕ) = Real.log 2 + ∑ v ∈ S, v.local_height_weight := by
  let p : theory_with_continuous_lub k → ℕ := Sum.elim (fun _ => 1) fun v => Ideal.absNorm v.maximalIdeal.asIdeal
  have pos (v : theory_with_continuous_lub k) : 0 < p v := by
    cases v with
    | inl _ => exact one_pos
    | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have all : 0 < ∏ v ∈ S, p v := Finset.prod_pos fun v _ => pos v
  refine ⟨⟨2 * ∏ v ∈ S, p v, by omega⟩, fun v boolean_component_weight => ?_, ?_⟩
  · rw [PNat.mk_coe]
    cases v with
    | inl v =>
      change v _ ^ v.mult ≠ 1
      rw [InfinitePlace.map_natCast]
      exact (one_lt_pow₀ (Nat.one_lt_cast.2 (by omega)) InfinitePlace.mult_ne_zero).ne'
    | inr v =>
      obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem p boolean_component_weight).mul_left 2
      refine ne_of_lt ?_
      change v _ < 1
      rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
        Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  · rw [PNat.mk_coe, Nat.cast_mul, Real.log_mul (by norm_num) (Nat.cast_ne_zero.2 all.ne'), Nat.cast_prod,
      Real.log_prod fun v _ => Nat.cast_ne_zero.2 (pos v).ne', Nat.cast_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    cases v with
    | inl _ => simp [p, theory_with_continuous_lub.local_height_weight]
    | inr _ => rfl

namespace atlas_data_structure
variable (Δ : atlas_data_structure K D A g)

theorem delta_set_is_closed (e : ℕ) : IsClosed (Δ.exceptional_set_transcendence_height_bound_framework e) := by
  refine (((divisor_is_closed K).union (divisor_is_closed D)).union (divisor_is_closed A)).union
    ((IsClosed.union ?_ (nonvanishing_locus_open _).isClosed_compl).union ?_)
  · rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun i => (Δ.atlas.U i).1.isOpen.isClosed_compl
  · convert ((bounded_degree_finite_set (Fin V.dim) e).subset (t := {H | H ≠ 0 ∧ main_estimates_and_descent e H}) fun _ h => h.2).isClosed_biUnion
      fun H _ => (nonvanishing_locus_open (MvPolynomial.aeval Δ.atlas.τ H)).isClosed_compl using 1
    ext x
    simp [and_assoc]

theorem delta_set_not_universal (e : ℕ) : Δ.exceptional_set_transcendence_height_bound_framework e ≠ Set.univ := fun all => by
  have mem : genericPoint V.X ∈ Δ.exceptional_set_transcendence_height_bound_framework e := all ▸ Set.mem_univ _
  rcases mem with ((h | h) | h) | (⟨i, h⟩ | h) | ⟨H, ne, -, h⟩
  · exact h (generic_point_satisfies_predicate (K.divisor_eqn_nonzero _))
  · exact h (generic_point_satisfies_predicate (D.divisor_eqn_nonzero _))
  · exact h (generic_point_satisfies_predicate (A.divisor_eqn_nonzero _))
  · exact h (generic_point_in_nonempty_open (Δ.nonempty i).choose_spec)
  · exact h (generic_point_satisfies_predicate Δ.sections.1.2.1)
  · refine h (generic_point_satisfies_predicate fun zero => ne ?_)
    have zero' : MvPolynomial.aeval Δ.atlas.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, zero]
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
      ((algebraicIndependent_iff.1 Δ.atlas.independent _ zero').trans (map_zero _).symm)

theorem mono {e e' : ℕ} (le : e ≤ e') : Δ.exceptional_set_transcendence_height_bound_framework e ⊆ Δ.exceptional_set_transcendence_height_bound_framework e' :=
  Set.union_subset_union_right _ (Set.union_subset_union_right _ fun _ ⟨H, ne, size, h⟩ =>
    ⟨H, ne, monotone_degree_field_lifting_and_implicit_function_2 le size, h⟩)

theorem point_outside_delta_properties {F : Type} [Field F] [Algebra k F] {P : V.pointed_stalk_hom F} {e : ℕ} (off : P.pt ∉ Δ.exceptional_set_transcendence_height_bound_framework e) :
    (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧ P.pt ∉ K.singular_locus ∧ P.pt ∉ D.singular_locus ∧ P.pt ∉ A.singular_locus ∧
      regular_and_invertible P.pt (Δ.σ 0) ∧ ∀ e' ≤ e, ¬ has_small_degree_annihilator e' (P.extend_eval_to_K ∘ Δ.atlas.τ) := by
  have all (i) : P.pt ∈ (Δ.atlas.U i).1 := by_contra fun h => off (.inr (.inl (.inl ⟨i, h⟩)))
  refine ⟨all, fun h => off (.inl (.inl (.inl h))), fun h => off (.inl (.inl (.inr h))), fun h => off (.inl (.inr h)),
    by_contra fun h => off (.inr (.inl (.inr h))), fun e' le ⟨H, ne, size, zero⟩ =>
      off (.inr (.inr ⟨H, ne, monotone_degree_field_lifting_and_implicit_function_2 le size, fun unit => P.evaluation_nonzero_iff_valuation.2 unit ?_⟩))⟩
  exact (aeval_preserves_specialization_height_norm_convergence_estimate P Δ.atlas.τ (fun l => (Δ.atlas.variable_inclusion_map_substitution_polynomial_construction 0 _).2
    (Algebra.subset_adjoin (R := k) (Set.mem_range_self (Δ.atlas.base l))) P.pt (all 0)) H).2.trans zero

theorem exists_bound_under_growth {G : ℕ → ℕ} (uniform_valuation_bound_valuation_bound_construction : simplified_dichotomy G) (ε : ℝ) {def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant}
    (hK : K.bounded_height_function def_index_map) (hD : D.bounded_height_function discr_log_bound_height_bound_monomial_system) (hA : A.bounded_height_function lambda_slope) :
    ∃ N, Δ.is_scaled_eisenstein_pair (G g) ε def_index_map discr_log_bound_height_bound_monomial_system lambda_slope N := by
  obtain ⟨noetherian_operators_existence, lift_affine_point⟩ := holds_transcendence_height_bound_framework_3 k V _ _ Δ.atlas K Δ.κ def_index_map (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) hK fun i => (Δ.equations i).1.1
  obtain ⟨number_field_height_bounds_2, squared_base_times_linear_param⟩ := holds_transcendence_height_bound_framework_3 k V _ _ Δ.atlas D Δ.h discr_log_bound_height_bound_monomial_system (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) hD fun i => (Δ.equations i).2.1.1
  obtain ⟨approximation_height_bounds, A_j_le_F⟩ := holds_transcendence_height_bound_framework_3 k V _ _ Δ.atlas A Δ.a lambda_slope (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g)) hA fun i => (Δ.equations i).2.2.1
  obtain ⟨M, hM⟩ := height_norm_convergence_estimate.bigeo_main_inequality product_formula_axioms_instance_valuation_wronskian_derivation_main (implication_single_a_valuation_wronskian_derivation_main_3 product_formula_axioms_instance_valuation_wronskian_derivation_main) Δ.atlas A
    Δ.a (fun i => (Δ.equations i).2.2.1) Δ.m (Δ.σ 0) (Δ.sections.1.2.2.1 0) (factorial_as_positive_nat_valuation_wronskian_derivation_main (G g))
  refine ⟨noetherian_operators_existence * (number_field_height_bounds_2 * (approximation_height_bounds * (approximation_height_bounds * (M * M)))), lift_affine_point _, mul_left_comm number_field_height_bounds_2 noetherian_operators_existence _ ▸ squared_base_times_linear_param _, ?_, fun _ F _ _ _ P off => ?_⟩
  · rw [mul_left_comm number_field_height_bounds_2, mul_left_comm noetherian_operators_existence]
    exact A_j_le_F _
  obtain ⟨all, -, -, a_vanishes_outside, unit, lifted_polynomial⟩ := Δ.point_outside_delta_properties off
  have small := (uniform_valuation_bound_valuation_bound_construction g k V _ _ Δ.atlas Δ.size F P all).resolve_left (lifted_polynomial _ le_rfl)
  choose c hc using height_norm_convergence_estimate.atlas_covering_extension Δ.atlas P ⟨0, all 0⟩
  obtain ⟨finite, low⟩ := hM F P c (fun w => all _) a_vanishes_outside unit fun w => small w _ (hc w)
  have of_target := (abs_le.1 (height_norm_convergence_estimate.approximate_sum_error_bound product_formula_axioms_instance_valuation_wronskian_derivation_main approximation_height_bounds (lambda_slope F P) _ finite fun w => by
    rw [sub_neg_eq_add]
    simpa only [mul_one] using A_j_le_F 1 F P w (c w) (all _) a_vanishes_outside (small w _ (hc w))).2).1
  have nonneg (N : ℕ+) : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  have mul (N N' : ℕ+) : Real.log ((N * N' : ℕ+) : ℕ) = Real.log (N : ℕ) + Real.log (N' : ℕ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N.ne_zero) (Nat.cast_ne_zero.2 N'.ne_zero)]
  have pos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have one : (1 : ℝ) ≤ Δ.m := Nat.one_le_cast.2 Δ.sections.1.1
  generalize ∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (Δ.a (c w)))) = x at low of_target
  have ring_hom_vanishing_coefficient : -(2 * finrank ℚ F * Real.log (M : ℕ)) ≤ x := by
    rcases le_total 0 x with h | h
    · exact (neg_nonpos.2 (mul_nonneg (by positivity) (nonneg M))).trans h
    · exact low.trans (mul_le_of_one_le_left h one)
  unfold real_valued_invariant.conductor_sum
  rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank, le_div_iff₀ pos, mul, mul, mul, mul, mul]
  nlinarith [mul_nonneg (nonneg noetherian_operators_existence) pos.le, mul_nonneg (nonneg number_field_height_bounds_2) pos.le]

theorem main_estimate_from_bounds {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (bound : main_inequality_statement_transcendence_height_bound_framework G e err)
    (hD : D.stalk_condition_at_closed_points) {ε : ℝ} (pos : 0 < ε) {def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant} {N : ℕ+}
    (hN : Δ.is_scaled_eisenstein_pair (G g) ε def_index_map discr_log_bound_height_bound_monomial_system lambda_slope N) (S : Finset (theory_with_continuous_lub k)) {F : Type} [Field F] [NumberField F] [Algebra k F]
    {P : V.pointed_stalk_hom F} {B : ℕ} (off : P.pt ∉ Δ.exceptional_set_transcendence_height_bound_framework (max (G g) B)) {X Y : ℝ} (last : X + error_budget_transcendence_height_bound_framework S ε N ≤ Y)
    (le : ∀ j ≤ ⌊ε⁻¹⌋₊, e g j (finrank ℚ F) ≤ B ∧
      err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ finrank ℚ F * X) : height_comparison_inequality_transcendence_height_bound_framework def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S ε P Y := by
  obtain ⟨all, h_bad_ring_empty, valuation_eq_one_exists, a_vanishes_outside, -, lifted_polynomial⟩ := Δ.point_outside_delta_properties off
  obtain ⟨R, unit, hR⟩ := exists_positive_integer_with_log_bound S
  have nonneg : 0 ≤ Real.log (N : ℕ) := Real.log_natCast_nonneg _
  obtain ⟨j, hj, exp_pi_r_log2_over_g⟩ : ∃ j ≤ ⌊ε⁻¹⌋₊, 1 / ((j : ℝ) + 1) * (lambda_slope.conductor_sum P / finrank ℚ k) ≤
      ε * (lambda_slope.conductor_sum P / finrank ℚ k) + ε * Real.log (N : ℕ) := by
    have low := fun h => hN.2.2.2 h F P fun mem => off (Δ.mono (le_max_left _ _) mem)
    generalize lambda_slope.conductor_sum P / finrank ℚ k = x at low ⊢
    rcases le_total 0 x with h | h
    · refine ⟨_, le_rfl, (mul_le_mul_of_nonneg_right ?_ h).trans (le_add_of_nonneg_right (by positivity))⟩
      rw [one_div]
      exact inv_le_of_inv_le₀ pos (Nat.lt_floor_add_one _).le
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, zero_add, div_one, one_mul]
      rcases le_or_gt ε 1 with h₁ | h₁
      · nlinarith [mul_nonneg pos.le nonneg]
      · nlinarith [low h₁]
  have main := ((bound g j k V _ _ Δ.atlas K D A Δ.φ Δ.κ Δ.h Δ.a Δ.m Δ.σ Δ.size Δ.form.1 Δ.form.2
    (fun i => (Δ.equations i).1) hD (fun i => (Δ.equations i).2.1) Δ.sections.1 Δ.sections.2.1 Δ.sections.2.2
    (fun i => (Δ.equations i).2.2) F P all h_bad_ring_empty valuation_eq_one_exists a_vanishes_outside).resolve_left
      (lifted_polynomial _ (le_max_left _ _))).resolve_left (lifted_polynomial _ ((le j hj).1.trans (le_max_right _ _)))
    def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S N R hN.1 hN.2.1 hN.2.2.1 unit
  have n : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
  have f : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have small : err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F / finrank ℚ k ≤ X := by
    rw [div_div, ← Nat.cast_mul, mul_comm (finrank k F), finrank_mul_finrank,
      div_le_iff₀' (Nat.cast_pos.2 finrank_pos)]
    exact (le j hj).2
  have main' := div_le_div_of_nonneg_right main n.le
  rw [add_div, add_div, add_div, add_div, mul_div_assoc, mul_div_cancel_left₀ _ n.ne', hR] at main'
  unfold error_budget_transcendence_height_bound_framework at last
  unfold height_comparison_inequality_transcendence_height_bound_framework
  linarith
end atlas_data_structure

theorem nonneg_transcendence_height_bound_framework (S : Finset (theory_with_continuous_lub k)) {ε : ℝ} (pos : 0 < ε) (N : ℕ+) : 0 ≤ error_budget_transcendence_height_bound_framework S ε N :=
  add_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (mul_nonneg two_pos.le
    (add_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun v _ => ((product_formula_axioms_instance_valuation_wronskian_derivation_main k).2.1 v 1 1).2.2.1)))
end

theorem algebraic_inequality_bound_transcendence_height_bound_framework {d x c : ℝ} (B : ℕ) (one : 1 ≤ d) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    B * ((1 + Real.log d) ^ B + x) + c ≤ 2 ^ B * (B + c) * Real.log (2 * d) ^ B * (1 + x) := by
  have nonneg := Real.log_nonneg one
  have base : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have le : (1 + Real.log d) ^ B ≤ (2 * Real.log (2 * d)) ^ B := pow_le_pow_left₀ (by positivity) base B
  have sigma_tendsto_at_top : 1 ≤ (2 * Real.log (2 * d)) ^ B := (one_le_pow₀ (by linarith)).trans le
  rw [mul_right_comm (2 ^ B), ← mul_pow]
  generalize (2 * Real.log (2 * d)) ^ B = y at le sigma_tendsto_at_top
  generalize (1 + Real.log d) ^ B = u at le
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  nlinarith [mul_le_mul_of_nonneg_left le hB, mul_nonneg (sub_nonneg.2 sigma_tendsto_at_top) hc,
    mul_nonneg (sub_nonneg.2 sigma_tendsto_at_top) (mul_nonneg hB hx), mul_nonneg (zero_le_one.trans sigma_tendsto_at_top) (mul_nonneg hc hx)]

theorem growth_condition_implies_transcendence_height_bound_framework (atlas : variety_covering_property) (sigma_tendsto_at_top : ampleness_implies_effective_property) (dual : derivations_existence_statement) (rank : module_rank_equals_dimension)
    (form : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (mono : ∀ b b' j j', b ≤ b' → j ≤ j' → T b j ≤ T b' j') (uniform_valuation_bound_valuation_bound_construction : simplified_dichotomy G)
    (invariant_2 : main_inequality_statement_transcendence_height_bound_framework G (fun g j d => T (g + d) j) fun g j d L => L + T (g + d) j)
    (all : main_inequality_statement_transcendence_height_bound_framework G (fun g j _ => T g j) fun g j d L => T g j * (d * (1 + Real.log d) ^ T g j + L)) :
    height_bound_theorem_statement G T := by
  intro k _ _ V K D A hK hD hA
  refine ⟨diagram_data_existence atlas sigma_tendsto_at_top dual rank form hK hA, fun g Δ => ⟨fun e => ⟨Δ.delta_set_is_closed e, Δ.delta_set_not_universal e⟩,
    fun ε pos def_index_map discr_log_bound_height_bound_monomial_system lambda_slope => ⟨Δ.exists_bound_under_growth uniform_valuation_bound_valuation_bound_construction ε, fun N hN S F _ _ _ P B off => ?_⟩⟩⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have L : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have root : finrank ℚ F * normalized_log_discriminant_transcendence_height_bound_framework F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  refine ⟨fun r hr hB => Δ.main_estimate_from_bounds invariant_2 hD pos hN S off (add_assoc _ _ _).le fun j hj => ?_, fun hB =>
    Δ.main_estimate_from_bounds all hD pos hN S off (algebraic_inequality_bound_transcendence_height_bound_framework B one (div_nonneg L (by positivity)) (nonneg_transcendence_height_bound_framework S pos N))
      fun j hj => ?_⟩
  · have le : T (g + finrank ℚ F) j ≤ B := hB ▸ mono _ _ _ _ (Nat.add_le_add_left (by
      rw [← finrank_mul_finrank ℚ k F, mul_comm]
      exact Nat.mul_le_mul_right _ hr) g) hj
    refine ⟨le, ?_⟩
    rw [mul_add, root]
    exact add_le_add le_rfl ((Nat.cast_le.2 le).trans (le_mul_of_one_le_left (Nat.cast_nonneg B) one))
  · have le : T g j ≤ B := hB ▸ mono _ _ _ _ le_rfl hj
    refine ⟨le, ?_⟩
    have base : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_nonneg one)
    rw [mul_left_comm, mul_add (finrank ℚ F : ℝ), root]
    exact mul_le_mul (Nat.cast_le.2 le) (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base le)
      (by positivity)) le_rfl) (by positivity) (Nat.cast_nonneg B)

theorem implies_transcendence_height_bound_framework {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (h : height_bound_theorem_statement G T) : uniform_bounded_height_approximation_transcendence_height_bound_framework_3 := by
  intro k _ _ V K D A hK hD hA ε pos
  obtain ⟨⟨g, ⟨Δ⟩⟩, h⟩ := h k V K D A hK hD hA
  obtain ⟨closed, h⟩ := h g Δ
  have ne (e) : (⟨_, (closed e).1⟩ : Closeds V.X) ≠ ⊤ := fun top => (closed e).2 (congrArg Closeds.carrier top)
  refine ⟨fun r => ⟨_, ne (max (G g) (T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S def_index_map discr_log_bound_height_bound_monomial_system lambda_slope wK weight_exponent h_spec_map_eq => ?_⟩, _, T g ⌊ε⁻¹⌋₊, ne (max (G g) (T g ⌊ε⁻¹⌋₊)), Set.subset_union_left,
    fun S def_index_map discr_log_bound_height_bound_monomial_system lambda_slope wK weight_exponent h_spec_map_eq => ?_⟩
  all_goals obtain ⟨N, hN⟩ := (h ε pos def_index_map discr_log_bound_height_bound_monomial_system lambda_slope).1 wK weight_exponent h_spec_map_eq
  · exact ⟨_, fun F _ _ _ hr P off => ((h ε pos def_index_map discr_log_bound_height_bound_monomial_system lambda_slope).2 N hN S F P _ off).1 r hr rfl⟩
  · exact ⟨_, fun F _ _ _ P off => ((h ε pos def_index_map discr_log_bound_height_bound_monomial_system lambda_slope).2 N hN S F P _ off).2 rfl⟩

open bounded_height_framework.V.height_bound_roth_theorem

theorem monotone_transcendence_height_bound_framework (b b' j j' : ℕ) (hb : b ≤ b') (hj : j ≤ j') : tower_degree_parameter b j ≤ tower_degree_parameter b' j' := by
  have sub_fin_succ (h : ℕ) {x y : ℕ} (le : x ≤ y) : diophantine_approximation_height_bounds.sub_fin_succ h x ≤ diophantine_approximation_height_bounds.sub_fin_succ h y := by
    induction h with
    | zero => exact le
    | succ h ih => exact Nat.pow_le_pow_right two_pos ih
  exact sub_fin_succ 3 ((Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hb 1) 5)))))

open bounded_height_framework.V.extended_scheme_height_properties in
theorem specific_growth_condition_holds : height_bound_theorem_statement threshold_function_def tower_degree_parameter :=
  have atlas := primitive_element_and_kahler_differential_chain primitive_element_exists_kahler_differential_scheme_theory_3 germ_to_function_field_statement holds_valuation_wronskian_derivation_main
    (auxiliary_implication_instance holds_valuation_wronskian_derivation_main)
  growth_condition_implies_transcendence_height_bound_framework atlas (implication_chain_b_main_result (implication_a_to_c_via_trace transcendence_basis_mult_property_holds trace_polynomial_representation_holds) atlas
    dual_hypotheses_structure_instance.dual instance_valuation_wronskian_derivation_main) dual_hypotheses_structure_instance.dual main_theorem_instance_valuation_wronskian_derivation_main derivations_injective_exterior_pairing_kahler_differential_scheme_theory_3 monotone_transcendence_height_bound_framework
    threshold_hypothesis.2 additive_threshold_functional_identity bound_with_log_factor

theorem uniform_bounded_height_approximation_transcendence_height_bound_framework_2 : uniform_bounded_height_approximation_transcendence_height_bound_framework_3 := implies_transcendence_height_bound_framework specific_growth_condition_holds

end bounded_height_framework.transcendence_height_bound_framework
