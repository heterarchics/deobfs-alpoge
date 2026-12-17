import Proofs.iterated_derivative_taylor
import Proofs.analytic_weierstrass_division

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.analytic_weierstrass_division_and_local_homomorphisms
open Filter Topology Polynomial approximation_growth_bounds.C Asymptotics
variable {E F K Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Field K] [Fintype Y]

theorem analytic_weierstrass_division_analytic_weierstrass_division_and_local_homomorphisms (wd : local_approximation_and_group_action) {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
    (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    ∃ (q : (Option Y → ℂ) → ℂ) (W : (matrix_entrywise_analytic_complex_structure_analytic_matrices (Y → ℂ))[X]), AnalyticAt ℂ q 0 ∧ W.Monic ∧ W.map (analytic_eval_hom 0) = X ^ μ ∧
    ∀ᶠ w in 𝓝 0, q w ≠ 0 ∧ W.eval₂ (analytic_eval_hom fun y => w (some y)) (w none) = q w * P w := by
  obtain ⟨q, W, h1, h2, h3⟩ := analytic_factorization_local wd hP hμ (f := fun w => w none ^ μ) ((analyticAt_pi_iff.1 analyticAt_id _).pow μ)
  have a1 := option_elim_analytic (Y := Y) (x := fun _ _ => 0) analyticAt_id analyticAt_const
  have a0 : (fun o : Option Y => o.elim (0 : ℂ) fun _ => (0 : ℂ)) = 0 := funext fun o => by cases o <;> rfl
  obtain ⟨g, g1, -, g2⟩ := (hP.comp_of_eq a1 a0).analyticOrderAt_eq_natCast.1 hμ
  have eta2_over_eta3_cubed := (analyticAt_const (v := (1 : ℂ))).sub ((h1.comp_of_eq a1 a0).mul g1)
  have analytic_zeta_polynomial_dependence_result : ∀ᶠ u in 𝓝 (0 : ℂ), (W.map (analytic_eval_hom 0)).eval (0 + u) =
      (u - 0) ^ μ • (1 - q (fun o => o.elim u fun _ => 0) * g u) := by
    filter_upwards [(analytic_vanishing_tendsto a1 a0).eventually h3, g2] with u e1 e2
    have g_inverse_lipschitz : u ^ μ = q (fun o => o.elim u fun _ => 0) * P (fun o => o.elim u fun _ => 0) + W.eval₂ (analytic_eval_hom 0) u := e1
    have eventually_property_c_at_top : P (fun o => o.elim u fun _ => 0) = (u - 0) ^ μ * g u := e2
    rw [eval_map, zero_add, smul_eq_mul]
    linear_combination -g_inverse_lipschitz - q (fun o => o.elim u fun _ => 0) * eventually_property_c_at_top
  have integer_null_vector_existence_result : W.map (analytic_eval_hom 0) = 0 := by_contra fun h => by
    have := (natCast_le_analyticOrderAt (polynomial_eval_analytic_at_zero _ 0)).2 ⟨_, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩
    rw [analytic_order_equals_root_multiplicity h, Nat.cast_le, le_rootMultiplicity_iff h] at this
    exact (degree_map_le.trans_lt h2).not_ge (by simpa using degree_le_of_dvd this h)
  have existence_bound_lie_auxiliary := (eta2_over_eta3_cubed.frequently_zero_iff_eventually_zero.1 (((analytic_zeta_polynomial_dependence_result.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    eventually_mem_nhdsWithin).mono fun u e => (mul_eq_zero.1 (e.1.symm.trans (by simp [integer_null_vector_existence_result]))).resolve_left
      (pow_ne_zero _ (sub_ne_zero.2 e.2))).frequently).self_of_nhds
  refine ⟨q, X ^ μ - W, h1, monic_X_pow_sub h2, by simp [integer_null_vector_existence_result], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have main_hypotheses_implication_lie_lattice_entry_bounds : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := existence_bound_lie_auxiliary
  simp [a0, e] at main_hypotheses_implication_lie_lattice_entry_bounds
def height_bound_implications (φ : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* K) (h : matrix_entrywise_analytic_complex_structure_analytic_matrices E) : Prop := ∃ (α : Type) (U : Ultrafilter α) (x : α → E), Tendsto x U (𝓝 0) ∧
  (∀ f, φ f = 0 → gl_int_to_matrix_R U x f = 0) ∧ gl_int_to_matrix_R U x h ≠ 0
def Loc (φ : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* K) : Prop := ∀ f, (∀ᶠ x in 𝓝 0, analytic_eval_hom x f = 0) → φ f = 0
variable (E K) in
def efficient_domain_existence : Prop := ∀ (φ : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* K) h, Loc φ → φ h ≠ 0 → height_bound_implications φ h
theorem Loc.comp {φ : matrix_entrywise_analytic_complex_structure_analytic_matrices F →+* K} (l : Loc φ) {B : F → E} (bound_iterated : AnalyticAt ℂ B 0) (index_three : B 0 = 0) : Loc (φ.comp (polynomial_nat_bounded_by_power bound_iterated index_three)) :=
  fun _ h => l _ ((analytic_vanishing_tendsto bound_iterated index_three).eventually h)
theorem pull {A : E → F} {B : F → E} (a1 : AnalyticAt ℂ A 0) (a0 : A 0 = 0) (bound_iterated : AnalyticAt ℂ B 0) (index_three : B 0 = 0)
    (e : ∀ y, A (B y) = y) {φ : matrix_entrywise_analytic_complex_structure_analytic_matrices F →+* K} (l : Loc φ) {h : matrix_entrywise_analytic_complex_structure_analytic_matrices F}
    (H : ∀ ψ : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* K, Loc ψ → (∀ f, ψ (polynomial_nat_bounded_by_power a1 a0 f) = φ f) → height_bound_implications ψ (polynomial_nat_bounded_by_power a1 a0 h)) : height_bound_implications φ h := by
  have k : ∀ f, φ.comp (polynomial_nat_bounded_by_power bound_iterated index_three) (polynomial_nat_bounded_by_power a1 a0 f) = φ f := fun f => congrArg φ (Subtype.ext (funext fun y => congrArg f.1 (e y)))
  obtain ⟨α, U, x, a, b, c⟩ := H _ (l.comp bound_iterated index_three) k
  exact ⟨α, U, A ∘ x, (analytic_vanishing_tendsto a1 a0).comp a, fun f z => b (polynomial_nat_bounded_by_power a1 a0 f) ((k f).trans z), c⟩
theorem triv {φ : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* K} (l : Loc φ) {h : matrix_entrywise_analytic_complex_structure_analytic_matrices E} (hh : φ h ≠ 0) (H : ∀ f, φ f = 0 → ∀ᶠ x in 𝓝 0, analytic_eval_hom x f = 0) : height_bound_implications φ h := by
  have := frequently_iff_neBot.1 (not_eventually.1 (mt (l h) hh))
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝 0 ⊓ 𝓟 {x | ¬ analytic_eval_hom x h = 0})
  exact ⟨E, U, id, hU.trans inf_le_left, fun f z => germ_ring_hom_eq_zero_iff.2 ((H f z).filter_mono (hU.trans inf_le_left)),
    germ_ring_hom_eq_zero_iff.not.2 (Ultrafilter.eventually_not.1 (le_principal_iff.1 (hU.trans inf_le_right)))⟩
theorem at_4 (wd : local_approximation_and_group_action) (ih : efficient_domain_existence (Y → ℂ) K) {φ : matrix_entrywise_analytic_complex_structure_analytic_matrices (Option Y → ℂ) →+* K} (l : Loc φ) {h P} (hh : φ h ≠ 0) (p1 : φ P = 0)
    (p2 : ¬ ∀ᶠ u in 𝓝 0, P.1 (fun o => o.elim u fun _ => 0) = 0) : height_bound_implications φ h := by
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_eq_top.not.2 p2)
  choose q W q_bracket_bound _ pm_identity using fun f : matrix_entrywise_analytic_complex_structure_analytic_matrices (Option Y → ℂ) => analytic_factorization_local wd P.2 hμ.symm f.2
  obtain ⟨q0, vanishing_propagation, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := analytic_weierstrass_division_analytic_weierstrass_division_and_local_homomorphisms wd P.2 hμ.symm
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have h_valuation_lt_one : AnalyticAt ℂ (fun (w : Option Y → ℂ) y => w (some y)) 0 := analyticAt_pi_iff.2 fun y => c (some y)
  have a0 : ∀ (f q : matrix_entrywise_analytic_complex_structure_analytic_matrices (Option Y → ℂ)) (W : (matrix_entrywise_analytic_complex_structure_analytic_matrices (Y → ℂ))[X]), (∀ᶠ w in 𝓝 0, analytic_eval_hom w f = analytic_eval_hom w q * analytic_eval_hom w P +
      W.eval₂ (analytic_eval_hom fun y => w (some y)) (w none)) → W.eval₂ (φ.comp (polynomial_nat_bounded_by_power h_valuation_lt_one rfl)) (φ ⟨_, c none⟩) = φ f := fun f q W e => by
    have := l (q * P + W.eval₂ (polynomial_nat_bounded_by_power h_valuation_lt_one rfl) ⟨_, c none⟩ - f) (e.mono fun w e => by
      rw [map_sub, map_add, map_mul, e, hom_eval₂]; exact sub_self _)
    rwa [map_sub, map_add, map_mul, p1, mul_zero, zero_add, hom_eval₂, sub_eq_zero] at this
  have a1 := fun f => a0 f ⟨_, q_bracket_bound f⟩ _ (pm_identity f)
  have a2 := (a0 0 (-⟨_, w_is_grade_zero⟩) vanishing_propagation (W_cubed_zero.mono fun w e => by rw [e.2, map_neg, neg_mul]; exact (neg_add_cancel _).symm)).trans φ.map_zero
  obtain ⟨Q, t, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := integrality_transfer_through_injective_map _ ⟨vanishing_propagation, w_of_EE_identity, a2⟩ ((a1 h).trans_ne hh)
  obtain ⟨α, U, x, hx, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := ih _ _ (l.comp h_valuation_lt_one rfl) a_le_t_minus_invR_times_J_with_Q
  obtain ⟨θ, hθ⟩ := ((Ultrafilter.eventually_not.2 (germ_ring_hom_eq_zero_iff.not.1 analytic_zeta_polynomial_dependence_result)).mono fun s c => IsAlgClosed.exists_root (Q.map (analytic_eval_hom (x s))) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul c)]
    exact (natDegree_pos_iff_degree_pos.1 a3).ne')).choice
  simp only [IsRoot, eval_map] at hθ
  obtain ⟨c1, c2⟩ := ackermann_bound_by_A _ (gl_int_to_matrix_R U x) eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result (Germ.coeRingHom _ θ) (polynomial_eval_germ_iff.2 hθ)
  have W_Ex_zero_if_EE_eigen := polynomial_eval_germ_iff.1 (c1 vanishing_propagation a2)
  have card_le_two_pow_T : ∀ᶠ y in 𝓝 0, ∀ j ∈ Finset.range μ, ‖analytic_eval_hom y (vanishing_propagation.coeff j)‖ ≤ 1 :=
    (eventually_all_finset _).2 fun j hj => (analytic_composition_preserves_analyticity_analytic_weierstrass _ analyticAt_id rfl).continuousAt.norm.eventually_le_const (by
      show ‖analytic_eval_hom 0 (vanishing_propagation.coeff j)‖ < 1
      rw [← coeff_map, w_of_WEx_identity]; simp [coeff_X_pow, (Finset.mem_range.1 hj).ne])
  obtain ⟨z, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map θ) (le_principal_iff.2
    ((W_Ex_zero_if_EE_eigen.and (hx.eventually card_le_two_pow_T)).mono fun s c => by
      have m := w_of_EE_identity.map (analytic_eval_hom (x s))
      have := IsRoot.norm_lt_cauchyBound m.ne_zero ((eval_map _ _).trans c.1)
      rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one, w_of_EE_identity.natDegree_map, ← w_of_EE_identity.natDegree_map (analytic_eval_hom 0), w_of_WEx_identity,
        natDegree_X_pow] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans ((add_le_add (Finset.sup_le fun j hj =>
        by rw [coeff_map]; exact c.2 j hj) le_rfl).trans_eq one_add_one_eq_two)))))
  have block_matrix_assembly : vanishing_propagation.eval₂ (analytic_eval_hom 0) z = 0 := tendsto_nhds_unique_of_eventuallyEq ((analytic_at_ev vanishing_propagation (a := ((0 : Y → ℂ), z)) analyticAt_fst rfl
    analyticAt_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds hx hc)) tendsto_const_nhds W_Ex_zero_if_EE_eigen
  rw [← eval_map, w_of_WEx_identity, eval_pow, eval_X] at block_matrix_assembly
  obtain rfl := eq_zero_of_pow_eq_zero block_matrix_assembly
  have linear_bound_coefficient : Tendsto (fun a (o : Option Y) => o.elim (θ a) (x a)) U (𝓝 0) := tendsto_pi_nhds.2 fun o => by
    cases o
    exacts [hc, tendsto_pi_nhds.1 hx _]
  have main_result_final : ∀ f, ∀ᶠ a in U, analytic_eval_hom (fun o : Option Y => o.elim (θ a) (x a)) f = (W f).eval₂ (analytic_eval_hom (x a)) (θ a) := fun f => by
    filter_upwards [linear_bound_coefficient.eventually (W_cubed_zero.and (pm_identity f)), W_Ex_zero_if_EE_eigen] with s d1 d2
    refine d1.2.trans ?_
    rw [(mul_eq_zero.1 (d1.1.2.symm.trans d2)).resolve_left d1.1.1, mul_zero, zero_add]; rfl
  exact ⟨α, U, _, linear_bound_coefficient, fun f z => germ_ring_hom_eq_zero_iff.2 (((main_result_final f).and (polynomial_eval_germ_iff.1 (c1 _ ((a1 f).trans z)))).mono fun s d => d.1.trans d.2),
    fun d => c2 (polynomial_eval_germ_iff.2 (((main_result_final h).and (germ_ring_hom_eq_zero_iff.1 d)).mono fun s d => d.1.symm.trans d.2))⟩
theorem subgroup_finiteness_property_base (wd : local_approximation_and_group_action) (κ : Type) [Fintype κ] : efficient_domain_existence (κ → ℂ) K := by
  refine Fintype.induction_empty_option (P := fun κ _ => efficient_domain_existence (κ → ℂ) K) (fun A B _ e ih φ h l hh => ?_)
    (fun φ h l hh => triv l hh fun f z => .of_forall fun x => by_contra fun n => ?_) (fun Y _ ih φ h l hh => ?_) κ
  · let _ := Fintype.ofEquiv B e.symm
    exact pull (A := fun (w : A → ℂ) b => w (e.symm b)) (B := fun w a => w (e a))
      (analyticAt_pi_iff.2 fun b => analyticAt_pi_iff.1 analyticAt_id (e.symm b)) rfl
      (analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id (e a)) rfl (fun y => by simp) l
      fun ψ a b => ih ψ _ a ((b h).trans_ne hh)
  · have : f * ⟨fun _ => (analytic_eval_hom x f)⁻¹, analyticAt_const⟩ = 1 := Subtype.ext (funext fun y => by
      rw [Subsingleton.elim y x]; exact mul_inv_cancel₀ n)
    simpa [z] using congrArg φ this
  by_cases H : ∀ f, φ f = 0 → ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f.1 (u • v) = 0
  · exact triv l hh fun f z => row_update_single f.2 (H f z)
  simp only [not_forall] at H
  obtain ⟨P, p1, v, v0, p2⟩ := H
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have k := fun a : ℂ => (c none).mul (analyticAt_const (v := a))
  refine pull (option_elim_analytic (k (v none)) (analyticAt_pi_iff.2 fun y => (c (some y)).add (k (v (some y))))) ?_
    (option_elim_analytic (k (v none)⁻¹) (analyticAt_pi_iff.2 fun y => (c (some y)).sub (k ((v none)⁻¹ * v (some y))))) ?_ (fun y => ?_) l
    fun ψ a b => at_4 wd ih a ((b h).trans_ne hh) ((b P).trans p1) fun d => p2 (d.mono fun u e => Eq.trans (congrArg P.1 ?_) e)
  all_goals ext o; cases o <;> simp [v0, mul_assoc]

theorem analytic_nullstellensatz_local_instance : analytic_nullstellensatz_local := fun κ ι _ _ f h p hf hh z => by
  have t : AnalyticAt ℂ (fun x => p + x) 0 := analyticAt_const.add analyticAt_id
  let J : Ideal (matrix_entrywise_analytic_complex_structure_analytic_matrices (κ → ℂ)) := ⟨⟨⟨{g | g.1 =O[𝓝 0] fun x => ∑ i, ‖f i (p + x)‖}, IsBigO.add⟩, isBigO_zero _ _⟩, fun c g m =>
    ((c.2.continuousAt.tendsto.isBigO_one ℝ).mul m).congr_right fun _ => one_mul _⟩
  obtain ⟨N, hN⟩ : (⟨_, hh.comp_of_eq t (add_zero p)⟩ : matrix_entrywise_analytic_complex_structure_analytic_matrices (κ → ℂ)) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨a, b⟩
    by_contra n
    have k : ∀ g, (algebraMap _ (FractionRing (_ ⧸ P))).comp (Ideal.Quotient.mk P) g = 0 ↔ g ∈ P := fun g =>
      (IsFractionRing.to_map_eq_zero_iff (R := matrix_entrywise_analytic_complex_structure_analytic_matrices (κ → ℂ) ⧸ P)).trans Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨α, U, x, c, d, e⟩ := subgroup_finiteness_property_base analytic_weierstrass_division_claim κ _ _ (fun g y => (k g).2 (a (EventuallyEq.trans_isBigO y (isBigO_zero _ _))))
      ((k _).not.2 n)
    refine e (germ_ring_hom_eq_zero_iff.2 (((Tendsto.comp (t.continuousAt.tendsto.trans_eq (congrArg 𝓝 (add_zero p))) c).eventually z).mp
      ((eventually_all.2 fun i => germ_ring_hom_eq_zero_iff.1 (d ⟨_, (hf i).comp_of_eq t (add_zero p)⟩ ((k _).2 (a (isBigO_of_le _ fun y => ?_))))).mono
        fun _ u v => v u)))
    exact (Finset.single_le_sum (f := fun i => ‖f i (p + y)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_abs_self _)
  obtain ⟨C, hC⟩ := IsBigO.bound hN
  refine ⟨N, C, ?_⟩
  rw [← map_add_left_nhds_zero, eventually_map]
  exact hC.mono fun x e => (norm_pow _ _).ge.trans (e.trans_eq (by rw [Real.norm_of_nonneg (by positivity)]))

end almost_complex_lattice_automorphic.Z.analytic_weierstrass_division_and_local_homomorphisms
