import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.C
open Filter Topology Polynomial

def local_approximation_and_group_action : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (E) in
def matrix_entrywise_analytic_complex_structure_analytic_matrices : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  neg_mem' := AnalyticAt.neg
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const

def analytic_eval_hom (x : E) : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* ℂ := (Pi.evalRingHom _ x).comp (matrix_entrywise_analytic_complex_structure_analytic_matrices E).subtype

theorem analytic_composition_preserves_analyticity_analytic_weierstrass (f : matrix_entrywise_analytic_complex_structure_analytic_matrices E) {x : F → E} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0) :
    AnalyticAt ℂ (fun t => analytic_eval_hom (x t) f) a := AnalyticAt.comp_of_eq f.2 hx h0

def polynomial_nat_bounded_by_power {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : matrix_entrywise_analytic_complex_structure_analytic_matrices E →+* matrix_entrywise_analytic_complex_structure_analytic_matrices F :=
  (Pi.ringHom fun t => analytic_eval_hom (x t)).codRestrict _ fun f => analytic_composition_preserves_analyticity_analytic_weierstrass f hx h0

theorem analytic_at_ev (W : (matrix_entrywise_analytic_complex_structure_analytic_matrices E)[X]) {x : F → E} {y : F → ℂ} {a : F} (hx : AnalyticAt ℂ x a) (h0 : x a = 0)
    (hy : AnalyticAt ℂ y a) : AnalyticAt ℂ (fun t => W.eval₂ (analytic_eval_hom (x t)) (y t)) a := by
  simp only [eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analytic_composition_preserves_analyticity_analytic_weierstrass _ hx h0).mul (hy.pow i)

theorem analytic_vanishing_tendsto {x : F → E} (hx : AnalyticAt ℂ x 0) (h0 : x 0 = 0) : Tendsto x (𝓝 0) (𝓝 0) :=
  hx.continuousAt.tendsto.trans_eq (congrArg 𝓝 h0)

theorem polynomial_eval_analytic_at_zero (p : ℂ[X]) (c : ℂ) : AnalyticAt ℂ (fun u => p.eval (c + u)) 0 :=
  (p.differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id)

theorem analytic_order_equals_root_multiplicity {p : ℂ[X]} (h : p ≠ 0) (c : ℂ) :
    analyticOrderAt (fun u => p.eval (c + u)) 0 = p.rootMultiplicity c := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p h c
  refine (polynomial_eval_analytic_at_zero p c).analyticOrderAt_eq_natCast.2 ⟨_, polynomial_eval_analytic_at_zero q c, by simpa [dvd_iff_isRoot] using h2,
    .of_forall fun u => ?_⟩
  generalize p.rootMultiplicity c = n at h1
  simp [h1]

theorem option_elim_analytic {Y : Type} [Fintype Y] {y : F → ℂ} {x : F → Y → ℂ} (hy : AnalyticAt ℂ y 0) (hx : AnalyticAt ℂ x 0) :
    AnalyticAt ℂ (fun t (o : Option Y) => o.elim (y t) (x t)) 0 :=
  analyticAt_pi_iff.2 fun o => by cases o; exacts [hy, analyticAt_pi_iff.1 hx _]

section
variable (wd : local_approximation_and_group_action) {Y : Type} [Fintype Y] {P : (Option Y → ℂ) → ℂ} {μ : ℕ} (hP : AnalyticAt ℂ P 0)
  (hμ : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞))
include wd hP hμ

theorem analytic_factorization_local {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) : ∃ (q : (Option Y → ℂ) → ℂ) (W : (matrix_entrywise_analytic_complex_structure_analytic_matrices (Y → ℂ))[X]),
    AnalyticAt ℂ q 0 ∧ W.degree < μ ∧ ∀ᶠ w in 𝓝 0, f w = q w * P w + W.eval₂ (analytic_eval_hom fun y => w (some y)) (w none) := by
  obtain ⟨q, r, h1, h2, h3⟩ := wd Y P μ hP hμ f hf
  refine ⟨q, _, h1, degree_sum_fin_lt fun i => ⟨r i, h2 i⟩, h3.mono fun w e => e.trans ?_⟩
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

theorem independence_of_combined_map : ∃ (q : (Option Y → ℂ) → ℂ) (W : (matrix_entrywise_analytic_complex_structure_analytic_matrices (Y → ℂ))[X]), W.Monic ∧ W.map (analytic_eval_hom 0) = X ^ μ ∧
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
  refine ⟨q, X ^ μ - W, monic_X_pow_sub h2, by simp [integer_null_vector_existence_result], ((h1.continuousAt.eventually_ne fun e : q 0 = 0 => ?_).and
    h3).mono fun w e => ⟨e.1, by rw [eval₂_sub, eval₂_X_pow, e.2, add_sub_cancel_right]⟩⟩
  have main_hypotheses_implication_lie_lattice_entry_bounds : 1 - q (fun o => o.elim (0 : ℂ) fun _ => 0) * g 0 = 0 := existence_bound_lie_auxiliary
  simp [a0, e] at main_hypotheses_implication_lie_lattice_entry_bounds

end

theorem power_analytic_at_zero (e : ℕ) : AnalyticAt ℂ (fun t : ℂ => t ^ e) 0 := analyticAt_id.pow e

theorem scaling (a : ℕ → matrix_entrywise_analytic_complex_structure_analytic_matrices ℂ) (w : ℕ → ℕ) (s : Finset ℕ) (hw : ∀ j ∈ s, 0 < w j)
    (h : ∃ j ∈ s, ¬ ∀ᶠ t in 𝓝 0, analytic_eval_hom t (a j) = 0) : ∃ (e r : ℕ) (b : ℕ → matrix_entrywise_analytic_complex_structure_analytic_matrices ℂ), e ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ j ∈ s, analytic_eval_hom (t ^ e) (a j) = t ^ (r * w j) * analytic_eval_hom t (b j)) ∧ (∃ j ∈ s, analytic_eval_hom 0 (b j) ≠ 0) ∧
      ∀ j, a j = 0 → b j = 0 := by
  classical
  choose! n g g1 g2 eta2_over_eta3_cubed using fun j => (analytic_composition_preserves_analyticity_analytic_weierstrass (a j) analyticAt_id rfl).exists_eventuallyEq_pow_smul_nonzero_iff.2
  obtain ⟨k, hk, hm⟩ := (s.filter fun j => ¬ ∀ᶠ t in 𝓝 0, analytic_eval_hom t (a j) = 0).exists_min_image (fun j => (n j : ℚ) / w j)
    (h.imp fun j => Finset.mem_filter.2)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := Finset.mem_filter.1 hk
  have e0 := (hw k matrix_right_inverse).ne'
  refine ⟨w k, n k, fun j => if h : ∀ᶠ t in 𝓝 0, analytic_eval_hom t (a j) = 0 then 0 else ⟨fun t => t ^ (w k * n j - n k * w j) *
    g j (t ^ w k), (power_analytic_at_zero _).mul ((g1 j h).comp_of_eq (power_analytic_at_zero _) (zero_pow e0))⟩, e0,
    (eventually_all_finset s).2 fun j hj => ?_, ⟨k, matrix_right_inverse, ?_⟩, fun j e => dif_pos (by simp [e])⟩
  · beta_reduce
    split_ifs with h
    · simpa using (analytic_vanishing_tendsto (power_analytic_at_zero _) (zero_pow e0)).eventually h
    have h1 := hm j (Finset.mem_filter.2 ⟨hj, h⟩)
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (hw k matrix_right_inverse)) (Nat.cast_pos.2 (hw j hj)), mul_comm (n j : ℚ)] at h1
    refine ((analytic_vanishing_tendsto (power_analytic_at_zero _) (zero_pow e0)).eventually (eta2_over_eta3_cubed j h)).mono fun t e => e.trans ?_
    show (t ^ w k - 0) ^ n j * _ = _ * (_ * _)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by exact_mod_cast h1), sub_zero, pow_mul]
  · beta_reduce
    rw [dif_neg matrix_left_inverse]
    show (0 : ℂ) ^ _ * _ ≠ 0
    rw [mul_comm (w k), Nat.sub_self, pow_zero, one_mul, zero_pow e0]
    exact g2 k matrix_left_inverse

theorem hensel_unique_root (wd : local_approximation_and_group_action) (m : ℕ) : ∀ (W : (matrix_entrywise_analytic_complex_structure_analytic_matrices ℂ)[X]) (c : ℂ), (W.map (analytic_eval_hom 0)).rootMultiplicity c = m + 1 →
    ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, W.eval₂ (analytic_eval_hom (s ^ e)) (y s) = 0 := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro W c hc
  obtain ⟨q, ax_schining_main, h1, h2, h3⟩ := independence_of_combined_map wd (analytic_at_ev W (x := fun w : Option Unit → ℂ => w (some ())) (y := fun w => c + w none)
    (analyticAt_pi_iff.1 analyticAt_id _) rfl (analyticAt_const.add (analyticAt_pi_iff.1 analyticAt_id _)))
    (μ := m + 1) (by
      rw [← hc, ← analytic_order_equals_root_multiplicity fun e => by simp [e] at hc]
      simp only [eval_map]; rfl)
  have d1 : ax_schining_main.natDegree = m + 1 := by rw [← h1.natDegree_map (analytic_eval_hom 0), h2, natDegree_X_pow]
  have u1 : AnalyticAt ℂ (fun (s : ℂ) (_ : Unit) => s) 0 := analyticAt_pi_iff.2 fun _ => analyticAt_id
  obtain ⟨a, ha⟩ : ∃ a : matrix_entrywise_analytic_complex_structure_analytic_matrices (Unit → ℂ), ax_schining_main.coeff m + (m + 1 : ℕ) * a = 0 :=
    ⟨-ax_schining_main.coeff m * ⟨fun _ => ((m + 1 : ℕ) : ℂ)⁻¹, analyticAt_const⟩, Subtype.ext (funext fun x => by
      show (ax_schining_main.coeff m).1 x + ((m + 1 : ℕ) : ℂ) * (-(ax_schining_main.coeff m).1 x * _) = 0
      field_simp; ring)⟩
  obtain ⟨descent_approximation_framework, W_cubed_zero⟩ : ∃ U, U = (taylor a ax_schining_main).map (polynomial_nat_bounded_by_power u1 rfl) := ⟨_, rfl⟩
  have ad_J_is_idempotent_cubed : (taylor a ax_schining_main).Monic := (leadingCoeff_taylor _ _).trans h1
  have d3 : descent_approximation_framework.natDegree = m + 1 := by rw [W_cubed_zero, ad_J_is_idempotent_cubed.natDegree_map, natDegree_taylor, d1]
  have abs_le_one_cases : descent_approximation_framework.coeff m = 0 := by
    rw [W_cubed_zero, coeff_map, taylor_coeff, eval_eq_sum_range' (n := 2) ((natDegree_hasseDeriv_le _ _).trans_lt (by omega))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add, add_comm 1 m, Nat.choose_self,
      Nat.choose_succ_self_right, (d1 ▸ h1.coeff_natDegree : ax_schining_main.coeff (m + 1) = 1), Nat.cast_one, one_mul, mul_one,
      pow_zero, pow_one, ha, map_zero]
  suffices H : ∃ (e : ℕ) (y : ℂ → ℂ), e ≠ 0 ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 0, descent_approximation_framework.eval₂ (analytic_eval_hom (s ^ e)) (y s) = 0 by
    obtain ⟨e, y, e0, one_le_y_x, y2⟩ := H
    have double_submodule_via_product := u1.comp_of_eq (power_analytic_at_zero e) (zero_pow e0)
    have triple_product_of_t_minus_one_is_zero : (fun _ : Unit => (0 : ℂ) ^ e) = 0 := funext fun _ => zero_pow e0
    have h_zero_set_cover := one_le_y_x.add (analytic_composition_preserves_analyticity_analytic_weierstrass a double_submodule_via_product triple_product_of_t_minus_one_is_zero)
    have def_delta_weighted_term : ∀ᶠ s in 𝓝 0, ax_schining_main.eval₂ (analytic_eval_hom fun _ => s ^ e) (y s + analytic_eval_hom (fun _ => s ^ e) a) = 0 := y2.mono fun s e => by
      rwa [W_cubed_zero, eval₂_map, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at e
    have h_self_of_nhds_2 := def_delta_weighted_term.self_of_nhds
    rw [← eval_map, show ax_schining_main.map (analytic_eval_hom fun _ => (0 : ℂ) ^ e) = _ from triple_product_of_t_minus_one_is_zero ▸ h2, eval_pow, eval_X] at h_self_of_nhds_2
    refine ⟨e, _, e0, (analyticAt_const (v := c)).add h_zero_set_cover, (((analytic_vanishing_tendsto (option_elim_analytic h_zero_set_cover double_submodule_via_product) (funext fun o => by
      cases o; exacts [eq_zero_of_pow_eq_zero h_self_of_nhds_2, zero_pow e0])).eventually h3).and def_delta_weighted_term).mono fun s e => ?_⟩
    exact (mul_eq_zero.1 (e.1.2.symm.trans e.2)).resolve_left e.1.1
  by_cases h0 : ∀ᶠ t in 𝓝 0, analytic_eval_hom t (descent_approximation_framework.coeff 0) = 0
  · exact ⟨1, fun _ => 0, one_ne_zero, analyticAt_const, by simpa [eval₂_at_zero] using h0⟩
  obtain ⟨e, r, b, e0, bound_iterated, ⟨k, matrix_right_inverse, matrix_left_inverse⟩, card_le_two_pow_T⟩ := scaling descent_approximation_framework.coeff (fun j => m + 1 - j) (Finset.range (m + 1))
    (fun j hj => Nat.sub_pos_of_lt (Finset.mem_range.1 hj)) ⟨0, by simp, h0⟩
  obtain ⟨smoothness_elimination_density, W_Ex_zero_if_EE_eigen⟩ : ∃ U : (matrix_entrywise_analytic_complex_structure_analytic_matrices ℂ)[X], U = X ^ (m + 1) + ∑ j : Fin (m + 1), C (b j) * X ^ (j : ℕ) := ⟨_, rfl⟩
  have galois_division_valuation : (smoothness_elimination_density.map (analytic_eval_hom 0)).IsMonicOfDegree (m + 1) := by
    have := monic_X_pow_add (degree_sum_fin_lt fun j : Fin (m + 1) => b j)
    refine ⟨?_, W_Ex_zero_if_EE_eigen ▸ this.map _⟩
    rw [W_Ex_zero_if_EE_eigen, this.natDegree_map, natDegree_add_eq_left_of_degree_lt ((degree_sum_fin_lt _).trans_eq
      (degree_X_pow _).symm), natDegree_X_pow]
  have main_result_step_three : ∀ j < m + 1, (smoothness_elimination_density.map (analytic_eval_hom 0)).coeff j = analytic_eval_hom 0 (b j) := fun j hj => by
    rw [coeff_map, W_Ex_zero_if_EE_eigen, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j]
    simp [coeff_X_pow, hj.ne, hj, Nat.lt_succ_iff.1 hj]
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_root (smoothness_elimination_density.map (analytic_eval_hom 0)) (natDegree_pos_iff_degree_pos.1 (galois_division_valuation.1 ▸ m.succ_pos)).ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos galois_division_valuation.2.ne_zero).2 hc').ne'
  obtain ⟨e', z, e1, integer_matrix_one, total_scale⟩ := ih n (not_le.1 fun l => matrix_left_inverse (by
    have a1 := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C c').pow (m + 1)) galois_division_valuation.2
      ((le_rootMultiplicity_iff galois_division_valuation.2.ne_zero).1 (hn ▸ Nat.succ_le_succ l)) (by simp [galois_division_valuation.1])
    have a2 := main_result_step_three m m.lt_succ_self
    rw [card_le_two_pow_T m abs_le_one_cases, a1, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at a2
    rw [← main_result_step_three k (Finset.mem_range.1 matrix_right_inverse), a1, show c' = 0 by simpa [Nat.cast_add_one_ne_zero] using a2]
    simp [coeff_X_pow, (Finset.mem_range.1 matrix_right_inverse).ne])) smoothness_elimination_density c' hn
  refine ⟨e' * e, fun s => (s ^ e') ^ r * z s, mul_ne_zero e1 e0, ((power_analytic_at_zero e').pow r).mul integer_matrix_one,
    (((analytic_vanishing_tendsto (power_analytic_at_zero _) (zero_pow e1)).eventually bound_iterated).and total_scale).mono fun s h => ?_⟩
  beta_reduce
  rw [pow_mul]
  generalize s ^ e' = t at h
  refine Eq.trans ?_ (mul_eq_zero_of_right ((t ^ r) ^ (m + 1)) h.2)
  conv_lhs => rw [eval₂_eq_sum_range, d3, Finset.sum_range_succ, add_comm, mul_pow,
    (d3 ▸ (W_cubed_zero ▸ ad_J_is_idempotent_cubed.map _ : descent_approximation_framework.Monic).coeff_natDegree : descent_approximation_framework.coeff (m + 1) = 1), map_one, one_mul]
  rw [W_Ex_zero_if_EE_eigen, Fin.sum_univ_eq_sum_range fun j => C (b j) * X ^ j, eval₂_add, eval₂_finsetSum, mul_add, Finset.mul_sum,
    eval₂_X_pow]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
  rw [h.1 j hj, eval₂_mul, eval₂_C, eval₂_X_pow, pow_mul, ← pow_sub_mul_pow (t ^ r) (Finset.mem_range.1 hj).le]
  ring

end approximation_growth_bounds.C
