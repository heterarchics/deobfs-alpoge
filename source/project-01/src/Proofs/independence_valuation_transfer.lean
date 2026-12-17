import Proofs.height_bound_nullstellensatz
import Proofs.coefficient_valuation_bounds
import Proofs.partial_alg_independence
set_option autoImplicit false

namespace parametrization_bound_main_framework.P.dependence_transfer
end parametrization_bound_main_framework.P.dependence_transfer
namespace effective_nullstellensatz_2.P.dependence_transfer
open parametrization_bound_main_framework parametrization_bound_main_framework.P.dependence_transfer
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure Set
open Matrix hiding map map_injective
open Fintype (card)
open hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds (multi_poly_index_map)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness hilbert_function_degree_bounds.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem linear_map_preserves_reduction [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (tangent_space_structure M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (tangent_space_structure M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ witt_ideal Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → tangent_space_structure M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (matrix_bound_from_data.mem_map_iff_forall_linear_map I _).1 (mem_2 ((matrix_bound_from_data.trdeg_quotient_preserved I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show matrix_bound_from_data.eval_tuple φ _ = _ from map_sum (AddMonoidHom.mk' _ (matrix_bound_from_data.mv_polynomial_map_linear_additive φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, matrix_bound_from_data.coeff_map_mul_in_submodule, matrix_bound_from_data.mv_polynomial_map_linear_on_constant]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (aeval_homogeneous_scaling_independence_valuation (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem value_group_invariant_under_reindexing [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : value_group_of_family O (s ∘ e) = value_group_of_family O s := by
  rw [value_group_of_family, value_group_of_family, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem homogeneous_polynomial_coefficient_decomposition_independence_valuation [Algebra Ω L] {M e : ℕ} {P : tangent_space_structure M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = weighted_homogeneous_sum_height_bounds (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (main_result_6_2 h).imp fun α u x => by
  rw [← aeval_of_homogeneous_poly_eq_witness]; exact congrArg (aeval x) u.symm
theorem bounded_degree_evaluation_transfer [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : bounded_degree_representability Ω v (g + e) (weighted_homogeneous_sum_height_bounds (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold weighted_homogeneous_sum_height_bounds
  refine complex_directional_deriv_sum (s := Finset.univ) fun μ => bounded_degree_representability.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(valuation_finset_prod_independence_valuation (s := Finset.univ) fun l => valuation_pow_independence_valuation (v := v) (.inr (s l)) (μ l)).up e.le, pderiv_rename_some_eq_zero]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem approximation_char_zero_implies_rational (h : bounded_dependence_with_constant g y a) : constructed_bound ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem adjoin_algebraic_of_algebraically_independent (i : AlgebraicIndependent ℚ y) (h : bounded_dependence_with_constant g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := approximation_char_zero_implies_rational h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem monotone_in_g_independence_valuation (h : B.smooth_nonvanishing_theta_structure g y v) (l : g ≤ g') : char_zero_reduction_valuation ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (approximation_char_zero_implies_rational (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem fg_implies_finite_span (h : B.smooth_nonvanishing_theta_structure g y v) (l : g ≤ g') (e : ι ≃ τ) : B.smooth_nonvanishing_theta_structure g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (multi_poly_index_map (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.approximation_maps_construction.monotone_in_degree_ball_containment_valuation_properties l u.2.1, u.2.2⟩⟩
theorem tower_step_property (al : master_axioms) (h : char_zero_reduction_valuation ℚ g y v) (l : 1 ≤ g) (p : bounded_degree_representability ℚ v g a) : constructed_bound ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : master_axioms) (h : B.smooth_nonvanishing_theta_structure (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, bounded_degree_representability ℚ v (T n m) (s i)) : char_zero_reduction_valuation ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := T_monotone_in_both_args (tower_le_monotone (k := n) (x := m) le_rfl)
  ⟨h.1, T_monotone_in_both_args (sum_closed_under_T (le_self_add.trans h.2.1) c), fun i => (tower_step_property al (monotone_in_g_independence_valuation h le_rfl) constant_bound_in_T (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.effective_nullstellensatz_2.P.gen (al : master_axioms) (m_theorem : auxiliary_adjoin_property) (ke : subgroup_is_special) : property_extension := by
  classical
  rintro M κ δ k j G U D R hk mul_decompose_succ m hm ⟨A, w, le, tower_bound_170, co, sl, reduction_map_nonvanishing_coefficient⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, C0prime_lower_bound⟩, x0, tb, xa, sp⟩ := R.matrix_factorization_consequence m
  have valuation_ratio_of_bases := (shifted_iterate_le_self 50 j).trans hm
  have m0 : 65536 ≤ m := (shifted_iterate_satisfies_predicate 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have h_card_le : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have addition_is_invariant : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have eval_mv_poly_map : v ∘ index_reindexing_map R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ index_reindexing_map R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.fg_implies_finite_span.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (adjoin_algebraic_of_algebraically_independent R.fg_implies_finite_span.1 (R.fg_implies_finite_span.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have left_cancel_J_mul_Jprime : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.smooth_nonvanishing_theta_structure (T 3 m) (v ∘ index_reindexing_map R m) v := ⟨ty.1, sum_closed_under_T (sum_card_le_T fin_card_le_T (prod_card_le_T fin_card_le_T fin_card_le_T)) (sum_card_le_T fin_card_le_T (prod_card_le_T fin_card_le_T fin_card_le_T)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.approximation_maps_construction.monotone_in_degree_ball_containment_valuation_properties (T_lower_bound_via_x 3 valuation_ratio_of_bases) u.2.1, u.2.2⟩) (show bounded_dependence_with_constant j _ (v l) from l.rec (fun l => multi_poly_index_map (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.fg_implies_finite_span.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => multi_poly_index_map _ (Option.map_injective (left_cancel_J_mul_Jprime p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have tsum_power_series := (isTranscendenceBasis_equiv S).2 ty
  choose derivation_structure_standard_etale_charts hD using fun a => matrix_bound_from_data.existence_derivation_with_specified_values tsum_power_series fun b => if a = b then 1 else 0
  have cr : dual_transcendence_basis_transcendence_bounded_freeness ℚ derivation_structure_standard_etale_charts (v ∘ index_reindexing_map R m ∘ S) := ⟨tsum_power_series, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have exists_measurable : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine is_algebraic_adjoin_transfer (k := ℚ) (β := R.β ∘ R.S) (adjoin_algebraic_of_algebraically_independent ?_ (xa i l))
    convert ty.1.comp _ (left_cancel_J_mul_Jprime i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, dual_basis_structure_galois_valuation_descent R.Ω fun i l => P a l i := fun a i => (subfield_gen tb.1 i).imp fun K h => ⟨fun i' u l => eval_analytic_at (fun l => h.1 i' u _ (exists_measurable i' l)) _,
    linear_map_preserves_reduction R.hom R.dim K (R.holds_commutation_under_algebra_map K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => homogeneous_polynomial_coefficient_decomposition_independence_valuation (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = weighted_homogeneous_sum_height_bounds (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (weighted_homogeneous_sum_height_bounds · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have analytic_shift : ∀ a l i, bounded_degree_representability ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := bounded_degree_representability ℚ v _)
    ((bounded_degree_evaluation_transfer (c1 a l) (Prod.mk i)).up (sum_closed_under_T (j := 0) constant_bound_in_T (constant_bound_in_T (by have := a.2; omega))))
  have kronecker_2 : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, bounded_degree_representability ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (monotone_in_g_independence_valuation R.fg_implies_finite_span (T_lower_bound_via_x _ valuation_ratio_of_bases)) (fun a => by rw [← eval_mv_poly_map]; exact val al (fg_implies_finite_span F (shifted_iterate_monotone (by omega) le_rfl) (.refl _)) (T_monotone_in_both_args h) (p a)) e
    choose q field_extension_valuation_closure existence_of_t_and_pi using witt_vector_generator_root_height_bounds_3_2
    obtain rfl := funext existence_of_t_and_pi
    exact ⟨q, fun l => T_monotone_in_both_args ((field_extension_valuation_closure l).trans (tower_le_monotone le_rfl)), u1, primrec_snd_unpair⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := ideal_quotient_aeval_span (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (kronecker_2 (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (option_card_le_T (fin_card_le_T ((addition_is_invariant 1).trans le_self_add))) (fun _ => Option.rec (((valuation_pow_independence_valuation (v := v) (.inr (i₀, u.1)) 1).mul (analytic_shift 0 u.2 i₀)).up
        (T_monotone_in_both_args (sum_closed_under_T (j := 1) constant_bound_in_T le_rfl))) fun l => (pderiv_rename_some_eq_zero.sub_2 (analytic_shift 1 l i₀)).up (shifted_iterate_monotone (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, bounded_degree_representability ℚ v (T 2 m) (t a J) := fun a J => (valuation_finset_prod_independence_valuation fun i => analytic_shift a _ i).up (by simpa using product_closed_under_T (j := 1) (a := m) constant_bound_in_T le_rfl)
  have witt_index_inl : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 derivation_structure_standard_etale_charts (η * ∑ K, C₀ J K • t a K) (δ ^ m) (value_group_of_family · (succ_from_bound R (w a) m v)) := fun a => (reduction_map_nonvanishing_coefficient a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n derivation_structure_standard_etale_charts _ x cr ⟨x1, C0prime_lower_bound⟩ fun i => (S i).rec (motive := fun s => v (index_reindexing_map R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => witt_index_inl _ _⟩
  choose C₀ C1 η h_eta_ne_one choose_property_2 h_eta_4 using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := prod_card_le_T (option_card_le_T fin_card_le_T) (pi_card_le_T fin_card_le_T fin_card_le_T)
  have equiv_gamma_in_lie_algebra : ∀ a, w a ≤ T 3 m := fun a => (tower_bound_170 a).trans (product_closed_under_T constant_bound_in_T (sum_closed_under_T (sum_closed_under_T constant_bound_in_T constant_bound_in_T) constant_bound_in_T))
  have fs : ∀ a, char_zero_reduction_valuation ℚ (T (4 * m + 7 + 9) m) ((v ∘ index_reindexing_map R m) ∘ S) (succ_from_bound R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (fg_implies_finite_span F (shifted_iterate_monotone (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (T_monotone_in_both_args cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (succ_from_bound R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (height_bound_coefficient_valuation_bounds_3 R (n := m) (by omega) (by omega) le_rfl le_rfl (equiv_gamma_in_lie_algebra a) _).1, (aeval_map_algebraMap ℚ _ _).trans (aeval_X_2 R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (computable_binary_composition_computable_function_closure_5 (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (m_theorem ℚ L n derivation_structure_standard_etale_charts _ cr _ _ _ v _ (monotone_in_g_independence_valuation (fg_implies_finite_span F le_rfl S) (shifted_iterate_monotone (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (adjoin_containment_independence_valuation R.top (mul_mem (h_eta_ne_one a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        eval_analytic_at (witt_index_inl i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [value_group_invariant_under_reindexing] using h_eta_4 a J)⟩).imp fun _ h => ⟨fun o => T_monotone_in_both_args ((h.1 o).trans (sum_closed_under_T (tower_le_monotone le_rfl) (tower_le_monotone le_rfl))), h.2⟩
  obtain ⟨π, h_valuation_lt_one, pi_ne_zero_3, h_pi_prop⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have c_k_in_T : card (Fin m → Fin (A.r a)) ≤ T 2 m := pi_card_le_T fin_card_le_T (fin_card_le_T ((addition_is_invariant a).trans le_self_add))
    D_orthogonal_to_basis (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).to_function (C1 a) (mul_ne_zero pi_ne_zero_3 (choose_property_2 a)) (fun J => (h_pi_prop a J).trans (mul_assoc _ _ _).symm) (kronecker_2 _ .id (prod_card_le_T c_k_in_T c_k_in_T)
      fun J l => (cross_difference_valuation (fun K => ⟨_, h_valuation_lt_one (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (sum_closed_under_T le_rfl (shifted_iterate_monotone (by omega) le_rfl)))
  choose B box_power box_scalar_multiple card_le_two_pow_threshold using hC
  exact ⟨{
    L := L, v := v, n := n, derivation_structure_standard_etale_charts := derivation_structure_standard_etale_charts, S := S, main_result_3_2 := cr, fg_implies_finite_span := fg_implies_finite_span F (shifted_iterate_monotone (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, tower_bound_170 := tower_bound_170, c := c, P := P, hP := hP, i₀ := i₀, if_then_pick := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (addition_is_invariant a)
    generic_point_eq := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).sub_2 (Fin.castLE_injective (addition_is_invariant a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (box_scalar_multiple a))
    ne := Option.rec pi_ne_zero_3 fun s => (h_pi_prop _ _).trans_ne (mul_ne_zero pi_ne_zero_3 (mul_ne_zero (choose_property_2 _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).to_function _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using card_le_two_pow_threshold a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (T_lower_bound_via_x _ hm), d1, box_power, fun o => T_monotone_in_both_args (h_valuation_lt_one o)⟩
    reg := fun a J => by rw [h_pi_prop, mul_div_cancel_left₀ _ pi_ne_zero_3]; exact h_eta_4 a J }⟩

end
end effective_nullstellensatz_2.P.dependence_transfer
