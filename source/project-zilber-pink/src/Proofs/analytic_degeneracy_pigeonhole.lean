import Proofs.symmetric_matrix_coefficient_param
import Proofs.parameter_relation_monotone
import Proofs.analytic_dependence_pigeonhole
import Proofs.analytic_weierstrass_division
import Proofs.analytic_deformation
import Proofs.symmetric_matrix_foundation_2
import Proofs.weierstrass_l_submodule

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace good_triples_height.C.property_with_bound
open Filter Topology zero_count_main MvPolynomial
open approximation_growth_bounds (re_im_in_power_of_W degree_bound_closure_properties_approximation_growth_bounds complex_valued_function)
open approximation_growth_bounds.C (local_approximation_and_group_action elim analytic_curve_existence_analytic_weierstrass hom_preserves_smul finite_subset_determines_variety_analytic_weierstrass analytic_weierstrass_division_claim)

theorem product_property_preserved {ι : Type} (D : ℕ) : ∀ f ∈ W ([] : List (bracket_structure ι)) ^ D,
    ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x := by
  have ad : ∀ (D : ℕ) (f f' : bracket_structure ι), (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x) →
      (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f' x) →
      ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = (f + f') x :=
    fun D f f' ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', (totalDegree_add _ _).trans (max_le a a'), fun x => by simp [b, b']⟩
  induction D with
  | zero =>
    intro f hf
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_zero (W ([] : List (bracket_structure ι))) ▸ hf)
    exact ⟨C y, by simp, fun x => by simp⟩
  | succ D ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun m hm n hn => ?_) (ad _)
    obtain ⟨F, a, b⟩ := ih m hm
    obtain ⟨F', a', b'⟩ : ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ 1 ∧ ∀ x, eval x F = n x := by
      induction hn using Submodule.span_induction with
      | mem u hu =>
        rcases hu with (rfl | ⟨i, rfl⟩) | h
        exacts [⟨1, by simp, fun x => by simp⟩, ⟨X i, by simp, fun x => by simp⟩, absurd h (by simp)]
      | zero => exact ⟨0, by simp, fun x => by simp⟩
      | add u v _ _ p q => exact ad _ _ _ p q
      | smul c u _ p =>
        obtain ⟨F, a, b⟩ := p
        exact ⟨c • F, (totalDegree_smul_le _ _).trans a, fun x => by simp [b]⟩
    exact ⟨F * F', (totalDegree_mul _ _).trans (add_le_add a a'), fun x => by simp [b, b']⟩

section
variable {I A B N ν : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] {ψ : N → (A → ℂ) × (B → ℂ) → ℂ}

variable (ψ) in
def isomorphism_data_affine_map_intertwining (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧ (∀ᶠ s in 𝓝 0, ∀ n, ψ n (d s, ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, eval ![d s e, d s e'] H = 0

theorem degeneracy_from_injective_family (wd : local_approximation_and_group_action) {y : (I → ℝ) → B → ℂ} (one_le_y_x : Continuous y) (y2 : y.Injective) {G : bracket_structure (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (ψ n) (fun a => p (.inl a), y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0)
    (h : ¬ transcendence_approximation_main.local_independence_on_subset G (Finset.univ.map .inl) p) : isomorphism_data_affine_map_intertwining ψ (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have double_submodule_via_product := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := analytic_curve_existence_analytic_weierstrass wd (A ⊕ B) (N ⊕ A × A) (fun i z => i.elim
    (fun n => ψ n (fun a => p (.inl a) + z (.inl a), y (p ∘ .inr) + fun b => z (.inr b))) fun e => eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e)) (fun z => z (.inr j)) (by
      rintro (n | e)
      exacts [(h1 n).comp_of_eq ((analyticAt_pi_iff.2 a1).prod a2) (Prod.ext (funext fun _ => add_zero _) (add_zero _)),
        (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) double_submodule_via_product) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this n, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => analytic_zeta_polynomial_dependence_result (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 eta2_over_eta3_cubed).mono fun s d n => d (.inl n),
      fun e e' => ⟨R (e, e'), r1 _, (eta2_over_eta3_cubed (.inr (e, e'))).mono
        fun s d => Eq.trans (congrArg (eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem floor_log_theta_inverse_over_f [DecidableEq I] [DecidableEq A] (wd : local_approximation_and_group_action) (al : master_axioms) (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) {c S D δ : ℕ} (K : local_data_structure_local_embedding_approximation_2 c)
    {L : List (bracket_structure I)} {y : (I → ℝ) → B → ℂ} (one_le_y_x : Continuous y) (y2 : y.Injective)
    (h1 : ∀ n d t, AnalyticAt ℂ (ψ n) (d, y t)) (F : ν → complex_valued_function I) (Q : N → MvPolynomial (A ⊕ ν) ℂ)
    (h2 : ∀ k, re_im_in_power_of_W L D (F k)) (h3 : ∀ n, (Q n).totalDegree ≤ δ)
    (h4 : ∀ n d t, eval (Sum.elim d fun k => F k t) (Q n) = 0 ↔ ψ n (d, y t) = 0) (D1 : 1 ≤ D) (hD : 2 * (δ * D) ≤ S)
    (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I)))) {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ)
    (hP : ∀ t ∈ P, (∀ n, ψ n (fun a => v t a, y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : iterated_power_tower_bounded_height_finiteness (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, isomorphism_data_affine_map_intertwining ψ (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  have mem : ∀ (L' : List (bracket_structure (A ⊕ I))) (F' : ν → complex_valued_function (A ⊕ I)), (∀ k, re_im_in_power_of_W L' D (F' k)) →
      (∑ n, fun x : A ⊕ I → ℝ => ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F' k x) (Q n)‖ ^ 2) ∈ W L' ^ S :=
    fun L' F' h => sum_mem fun n _ => (al.1 _ L' 0 _).1 S hD (by
      have := ((h_degree_bound_3 _ L' _ 0 _ 0).2.2.1 ((h_degree_bound_3 _ L' D δ 0 0).2.2.2.1 _
        (Sum.elim (fun a (x : A ⊕ I → ℝ) => (x (.inl a) : ℂ)) F') (Q n) (by
          rintro (a | k)
          exacts [(h_degree_bound_3 _ L' D 0 0 0).2.1 (fun x => x (.inl a)) ((al.1 _ L' 0 1).1 D D1 (by
            rw [pow_one]; exact Submodule.subset_span (.inl (.inr ⟨_, rfl⟩)))), h k]) (h3 n))).2.2.2.1
      convert this using 6 with x
      funext o; cases o <;> rfl)
  obtain ⟨G, hG⟩ : ∃ G : bracket_structure (A ⊕ I), G = ∑ n, fun x : A ⊕ I → ℝ =>
    ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F k (x ∘ .inr)) (Q n)‖ ^ 2 := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0 := fun x => by
    rw [hG, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [h4]
  have nat_poly_bound_growth_bound_predicates : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := matrix_to_complex c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 (by simpa using (hP t ht).1),
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · exact hG ▸ mem _ (fun k x => F k (x ∘ .inr)) fun k =>
      ⟨(al.1 I L 0 D).2.2.1 _ _ _ (h2 k).1, (al.1 I L 0 D).2.2.1 _ _ _ (h2 k).2⟩
  · obtain ⟨H, a, b⟩ := product_property_preserved S _ (mem [] (fun k _ => F k (p ∘ .inr)) fun k => (h_degree_bound_3 _ [] D 0 0 0).1 _)
    exact ⟨H, a, fun x => by rw [b, hG, nat_poly_bound_growth_bound_predicates, Finset.sum_apply, Finset.sum_apply]; rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2 a, _, rfl⟩
  · rw [nat_poly_bound_growth_bound_predicates] at d
    simpa using degeneracy_from_injective_family wd one_le_y_x y2 (fun n => h1 n _ _) (fun x => (g1 x).1) d

end

open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra Matrix
open approximation_growth_bounds (E Le)

theorem analytic_at_sym_composition_analytic_degeneracy_pigeonhole {g r : ℕ} (z : upper_triangle_function (g + r)) : AnalyticAt ℂ (fun z : upper_triangle_function (g + r) => restrict_upper (delta_i (sym z))) z :=
  analyticAt_pi_iff.2 fun _ => sym_entry_analytic analyticAt_id _ _

theorem symm_membership_iff {g r : ℕ} {T : triplet_structure (g + r)} (h : T.IsSymm) : restrict_upper (delta_i T) ∈ transcendence_flatness_framework g ↔ T ∈ extended_siegel_domain g r := by
  rw [transcendence_flatness_framework, Set.mem_setOf_eq, sym_is_symm_inv (A := delta_i T) (h.submatrix _)]
  exact (and_iff_right h).symm

theorem analytic_at_coe_map (coe : coefficient_integral_formula) (hahn_banach_instance : affine_functional_hahn_banach) {g r : ℕ} (M : ℕ) {z : upper_triangle_function (g + r)} (h : sym z ∈ extended_siegel_domain g r) (k : coefficient_sum_type g r M) :
    AnalyticAt ℂ (fun z => theta_series_lie_algebra.co M (sym z) k) z := by
  have m : ∀ (n : ℕ) (e : Fin n → Fin (g + r)) (i : Fin n), AnalyticAt ℂ
      (fun z : upper_triangle_function (g + r) => ((sym z).submatrix e (Fin.natAdd g) *ᵥ map_submodule_by_linear k.1) i) z := fun n e i =>
    Finset.analyticAt_fun_sum .univ fun j _ =>
      (sym_entry_analytic analyticAt_id (e i) (Fin.natAdd g j)).mul (analyticAt_const (v := map_submodule_by_linear k.1 j))
  have a := fun a b => (hahn_banach_instance g 1 a b (fun _ => 1) (restrict_upper (delta_i (sym z)), (2 * Real.pi * Complex.I : ℂ) • twist_unit (sym z) *ᵥ map_submodule_by_linear k.1)
    one_pos ⟨1, fun u => by simp⟩ ((symm_membership_iff h.1).2 h)).1.comp_of_eq ((analytic_at_sym_composition_analytic_degeneracy_pigeonhole z).prod
      (analyticAt_pi_iff.2 fun i => (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ))).mul (m g (Fin.castAdd r) i))) rfl
  simp only [one_mul] at a
  rw [funext fun z => coe g r M (sym z) k (sym_matrix_is_symmetric z)]
  exact (analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (m r (Fin.natAdd g) i)).div_const)).cexp.mul (analyticAt_const.mul (a _ _))

theorem opaque_prop_from_hypotheses (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) (h_main_implication : strip_domain_existence) : central_finiteness_implies_main := by
  classical
  intro good coe hahn_banach_instance central_element_fixed_point_implies_adjoin_generation g M lv r R amf_construction δ e ι equiv_data_structure_approximation_exponent_transfer β _ Y S v f Q he hY hf hQ hS hc
  obtain ⟨I, _, _, L, K, τ, s, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final, main_classification_result, secondary_classification_result⟩ := central_element_fixed_point_implies_adjoin_generation g r M _ R (good _ M lv.bounded_succ_instance)
    ((approximation_growth_bounds.E_mono_left (by norm_num) M).trans amf_construction.1) amf_construction.2
  obtain ⟨F, f1, f2⟩ := finite_subset_determines_variety_analytic_weierstrass (Set.range f)
  obtain ⟨F', q_bracket_bound, pm_identity⟩ := finite_subset_determines_variety_analytic_weierstrass (Set.range Q)
  have h_block_diag_support : approximation_growth_bounds.growth_param_conditions (E 8 R) := (lv.product_with_multiplier.mono ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1)).E 8
  have implies_nine_le : E 8 R ≤ E 9 R := approximation_growth_bounds.E_mono_left (by norm_num) R
  generalize E 8 R = b at c1 c2 main_classification_result secondary_classification_result h_block_diag_support implies_nine_le
  generalize E 9 R = b' at hc implies_nine_le
  obtain ⟨X, x1, c0_prime_bound, n_is_positive_choice_cardinality_bounds⟩ : ∃ X, δ + e + Fintype.card ι + b' ≤ X ∧ 2 * (δ * b) ≤ X ∧
      approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (Fintype.card ι + 14 + 11) X = approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (Fintype.card ι + 40) (δ + e + Fintype.card ι + b') :=
    ⟨approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 15 _, approximation_growth_bounds.iterate_extensive _ _, (Le.mul Le.rational_num_bound (Le.mul (j := 13) (Le.le_of_le_R (by omega)) (Le.le_of_le_R (by omega))))
      (h_block_diag_support.mono (by omega)), approximation_growth_bounds.polynomial_ring_hom_composition _ _ _⟩
  have witt_trunc_lift : ∀ t, sym (restrict_upper (τ t)) = τ t := fun t => sym_is_symm_inv (linear_bound_coefficient t).1.1
  choose k unit_shift_lemma pair_four_eq_neg_2 using fun n : F => show ∃ k ≤ δ, n.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n.2
    exact hj ▸ (hf j).1
  choose! tt ht using fun p hp => main_result_final p (hS p hp).1
  obtain ⟨_, a1, _, a2, d, ζ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds⟩ := floor_log_theta_inverse_over_f (N := F ⊕ F')
    (ψ := Sum.elim (fun n z => eval (theta_series_lie_algebra.co M (sym z.2)) n.1) fun n z => eval (Sum.elim z.1 (eval_grid_pair (sym z.2))) n.1)
    analytic_weierstrass_division_claim zero_count_main.A.number_field_extension_bound_main h_degree_bound_3 matrix_to_complex K (y := fun t => restrict_upper (τ t)) (continuous_pi fun p => abs_le_one_cases.matrix_elem _ _)
    (fun t t' h => main_result_step_three ((witt_trunc_lift t).symm.trans ((congrArg sym h).trans (witt_trunc_lift t')))) (by
      rintro (n | n) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          (analytic_at_coe_map coe hahn_banach_instance M ((witt_trunc_lift t).symm ▸ (linear_bound_coefficient t).1) i).comp_of_eq analyticAt_snd rfl)
      · refine (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, sym_entry_analytic analyticAt_snd _ _])
    (Sum.elim (fun i t => s t * theta_series_lie_algebra.co M (τ t) i) fun (i : grid_pair (g + r)) t => τ t i.1 i.2)
    (Sum.elim (fun n => rename (.inr ∘ .inl) n.1) fun n => rename (Sum.map id .inr) n.1)
    (by rintro (i | i); exacts [secondary_classification_result i, main_classification_result _ _]) (by
      rintro (n | n) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (pair_four_eq_neg_2 n).totalDegree_le.trans (unit_shift_lemma n)
      · obtain ⟨j, hj⟩ := q_bracket_bound n.2
        exact hj ▸ hQ j) (by
      rintro (n | n) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, witt_trunc_lift]
      · exact (congrArg (· = 0) (hom_preserves_smul (pair_four_eq_neg_2 n) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (linear_bound_coefficient t).2))
      · exact (congrArg (eval · n.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (le_trans (by norm_num) h_block_diag_support) c0_prime_bound (c2 _ .inr X (by omega) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t)) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (n | n) <;> simp only [Sum.elim_inl, Sum.elim_inr, witt_trunc_lift] <;> rw [ht p hp]
      · obtain ⟨j, hj⟩ := f1 n.2
        exact hj ▸ (hS p hp).2.1 j
      · obtain ⟨j, hj⟩ := q_bracket_bound n.2
        exact hj ▸ (hS p hp).2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)),
        ← approximation_growth_bounds.unfolding_x, n_is_positive_choice_cardinality_bounds]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega)))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have s0 : sym (ζ 0) = p := by rw [eta2_over_eta3_cubed, witt_trunc_lift, ht p hp]
  obtain ⟨T, d', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp⟩ := theta_series_lie_algebra.galois_descent_framework.vanishing_implies_Q_holds (d₀ := v q) (p := p)
    (Q := fun d T => T ∈ extended_siegel_domain g r ∧ (∀ k, eval (theta_series_lie_algebra.co M T) (f k) = 0) ∧ ∀ l, eval (Sum.elim d (eval_grid_pair T)) (Q l) = 0)
    ⟨d, fun s => sym (ζ s), g1, sym_entry_analytic g2, s0, by rw [analytic_zeta_polynomial_dependence_result, ht q hq], fun h => integer_null_vector_existence_result (h.mono fun s e =>
      (sym_injective_analytic_parametrization (e.trans s0.symm)).trans eta2_over_eta3_cubed), (existence_bound_lie_auxiliary.and (((analytic_at_sym_composition_analytic_degeneracy_pigeonhole _).comp g2).continuousAt.eventually_mem
        ((h_main_implication g).1.mem_nhds ((symm_membership_iff (sym_matrix_is_symmetric _)).2 (s0 ▸ (hS p hp).1.1))))).mono fun s h =>
          ⟨sym_matrix_is_symmetric _, (symm_membership_iff (sym_matrix_is_symmetric _)).1 h.2, fun k => f2 _ (fun n => h.1 (.inl n)) _ ⟨k, rfl⟩,
            fun l => pm_identity _ (fun n => h.1 (.inr n)) _ ⟨l, rfl⟩⟩, main_hypotheses_implication_lie_lattice_entry_bounds⟩ one_pos
  exact ⟨p, hp, q, hq, T, d', ⟨fun i => bound_iterated i.1 i.2, fun t ht => (p_adic_quotient_comp t ht).2.2.1⟩, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance,
    fun t ht => (p_adic_quotient_comp t ht).2.2.2⟩

end good_triples_height.C.property_with_bound
