import Proofs.multiplicity_chart_invariance
import Proofs.analytic_function_alg

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private def pullback_linear_independence_bound (n : ℕ) : Prop := ∀ (k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U : structure_with_polynomial_data X n) (π : X' → X) (W : Fin r → X → ℂ), U.valid_branch_chart → U.degree_d_covering π d → 0 < k → (∀ i, U.holomorphic_on_chart (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).degree_submodule ((U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))


private theorem differentiable_on_whole_space_lemma (f : complex_vector_main_multivariable_approximation 0 → ℂ) (O : Set (complex_vector_main_multivariable_approximation 0)) : DifferentiableOn ℂ f O := by
  have hf : f = fun _ => f 0 := funext fun y => congrArg f (Subsingleton.elim y 0)
  rw [hf]
  exact differentiableOn_const _

private theorem vanishing_implies_component_vanishing {X : Type} {r : ℕ} {W : Fin r → X → ℂ} {x : X} (h : le_sq_bound W x = 0) (i : Fin r) :
    W i x = 0 := by
  unfold le_sq_bound squared_norm_sum_main_multivariable_approximation at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖W j x‖)).1 h i (Finset.mem_univ i)
  simpa using this

private theorem pullback_bound_base_case : pullback_linear_independence_bound 0 := by
  classical
  intro k r d X X' _ _ U π W hU hπ hk hW hind
  have sym_implies : U.Ω.Finite := by
    have last_component_3 : U.fiber_of_p 0 = U.Ω := by
      ext x
      simp [structure_with_polynomial_data.fiber_of_p, Subsingleton.elim (U.p x) 0]
    rw [← last_component_3]
    exact hU.2.2.2 0
  set S : Finset X := sym_implies.toFinset.filter (fun x => le_sq_bound W x ≠ 0) with hS
  have h_mem_omega : ∀ x ∈ S, x ∈ U.Ω := fun x hx => by
    simp only [hS, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact hx.1
  have hr : r ≤ S.card := by
    have hli : LinearIndependent ℂ (fun i (x : S) => W i x) := by
      rw [Fintype.linearIndependent_iff] at hind ⊢
      intro g hg
      apply hind g
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hy : y ∈ U.Ω
      · by_cases hy' : le_sq_bound W y = 0
        · simp [Set.indicator_of_mem hy, vanishing_implies_component_vanishing hy']
        · have hyS : y ∈ S := by simp [hS, hy, hy']
          have := congrFun hg ⟨y, hyS⟩
          simpa [Finset.sum_apply, Set.indicator_of_mem hy] using this
      · simp [Set.indicator_of_notMem hy]
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have last_component_3 : ∀ x : S, ∃ e : Fin d → X', Function.Injective e ∧ ∀ i, π (e i) = (x : X) := by
    intro x
    have h := hπ.2 (x : X) (h_mem_omega x x.2)
    have hfin : (π ⁻¹' {(x : X)}).Finite := Set.finite_of_encard_eq_coe h
    have hcard : hfin.toFinset.card = d := by
      have := hfin.encard_eq_coe_toFinset_card
      rw [h] at this
      exact_mod_cast this.symm
    let eqv := Finset.equivFinOfCardEq hcard
    refine ⟨fun i => (eqv.symm i).1, fun i j hij => eqv.symm.injective (Subtype.ext hij), fun i => ?_⟩
    exact hfin.mem_toFinset.1 (eqv.symm i).2
  choose e e_injective_3 chosen_element using last_component_3
  have existence_special_eigenvector : Function.Injective (fun p : S × Fin d => e p.1 p.2) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only at h
    have hxy : x = y := Subtype.ext (by rw [← chosen_element x i, ← chosen_element y j, h])
    subst hxy
    rw [e_injective_3 x h]
  have hG : LinearIndependent ℂ (fun p : S × Fin d => fun z : X' => if z = e p.1 p.2 then (1 : ℂ) else 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have := congrFun hg (e q.1 q.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single q] at this
    · simpa using this
    · intro b _ hb
      split_ifs with h
      · exact absurd (existence_special_eigenvector h).symm hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ q) h
  let eqv := Fintype.equivFin (S × Fin d)
  refine ⟨Fintype.card (S × Fin d), fun j z => if z = e (eqv.symm j).1 (eqv.symm j).2 then 1 else 0, ?_,
    hG.comp _ eqv.symm.injective, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, pow_zero, one_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right d hr
  intro j
  set p := eqv.symm j
  set z₀ := e p.1 p.2 with hz₀
  have h_pi_z_eq_p : π z₀ = p.1 := chosen_element p.1 p.2
  have h_proj_in_set : π z₀ ∈ S := by rw [h_pi_z_eq_p]; exact p.1.2
  refine ⟨fun O σ _ => differentiable_on_whole_space_lemma _ O, fun z hz => ?_, ?_⟩
  · show (if z = z₀ then (1 : ℂ) else 0) = 0
    split_ifs with h
    · exact absurd (h ▸ h_mem_omega _ h_proj_in_set) hz
    · rfl
  set D := (U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) z₀ with hD
  have galois_stab_snd : D ≠ ⊤ := by
    have hpos : 0 < le_sq_bound (fun i => W i ∘ π) z₀ := by
      have h1 : le_sq_bound W (π z₀) ≠ 0 := by
        have := h_proj_in_set
        simp only [hS, Finset.mem_filter] at this
        exact this.2
      have h2 : 0 ≤ le_sq_bound W (π z₀) := by unfold le_sq_bound squared_norm_sum_main_multivariable_approximation; positivity
      exact lt_of_le_of_ne h2 (Ne.symm h1)
    simp only [hD, structure_with_polynomial_data.integrand]
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero ?_ ENNReal.ofReal_ne_top) ?_
    · exact (ENNReal.ofReal_pos.2 hpos).ne'
    · exact ENNReal.ofReal_ne_top
  have hbound : ∀ z, ‖(if z = z₀ then (1 : ℂ) else 0)‖ₑ ^ 2 * (U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) z ≤
      if z = z₀ then D else 0 := by
    intro z
    by_cases h : z = z₀
    · subst h
      simp
      exact le_rfl
    · simp [h]
  unfold structure_with_polynomial_data.top_val
  calc (∫⁻ ξ, ∑' x : (U.pull π).fiber_of_p ξ, ‖(if (x : X') = z₀ then (1 : ℂ) else 0)‖ₑ ^ 2 *
        (U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) x)
      ≤ ∫⁻ _ : complex_vector_main_multivariable_approximation 0, D := by
        refine lintegral_mono fun ξ => ?_
        calc _ ≤ ∑' x : (U.pull π).fiber_of_p ξ, (if (x : X') = z₀ then D else 0) :=
              ENNReal.tsum_le_tsum fun x => hbound x
          _ ≤ ∑' z : X', (if z = z₀ then D else 0) :=
              ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun z => if z = z₀ then D else 0)
          _ = D := tsum_ite_eq z₀ (fun _ => D)
    _ < ⊤ := by
        rw [lintegral_const, volume_pi, Measure.pi_univ]
        simpa using galois_stab_snd.lt_top

private theorem slice_preserves_valuation_dimension_and_covering_bounds {n d : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {U : structure_with_polynomial_data X (n + 1)} {π : X' → X} (a : complex_vector_main_multivariable_approximation (n + 1)) (h : U.degree_d_covering π d) : (U.slice a).degree_d_covering π d :=
  ⟨fun x hx => h.1 x hx.1, fun x hx => h.2 x hx.1⟩

private theorem norm_bound_valuation_dimension_and_covering_bounds {n : ℕ} {X : Type} (U : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) (x : X) :
    ‖U.submodule_x a x‖ ^ 2 ≤ (1 + ∑ i, ‖a i‖) ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by
  have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  set R := √(1 + squared_norm_sum_main_multivariable_approximation (U.p x)) with r_def
  have hR1 : 1 ≤ R := Real.one_le_sqrt.2 (by linarith)
  have hp : ∀ j, ‖U.p x j‖ ≤ R := fun j => by
    rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
    have : ‖U.p x j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) :=
      Finset.single_le_sum (f := fun i => ‖U.p x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    linarith
  have hT : ∑ i : Fin n, ‖a i.succ‖ * ‖U.p x i.succ‖ ≤ (∑ i : Fin n, ‖a i.succ‖) * R := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)
  have ha0 : ‖a 0‖ ≤ ‖a 0‖ * R := le_mul_of_one_le_right (norm_nonneg _) hR1
  have group_convolution_form : ‖U.submodule_x a x‖ ≤ (1 + ∑ i, ‖a i‖) * R := by
    unfold structure_with_polynomial_data.submodule_x
    have h1 : ‖U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)‖ ≤
        ‖U.p x 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ‖ * ‖U.p x i.succ‖) := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add le_rfl ?_)))
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    rw [Fin.sum_univ_succ]
    nlinarith [hp 0]
  have valuation_compat : R ^ 2 = 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := Real.sq_sqrt (by linarith)
  calc ‖U.submodule_x a x‖ ^ 2 ≤ ((1 + ∑ i, ‖a i‖) * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) group_convolution_form 2
    _ = (1 + ∑ i, ‖a i‖) ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by rw [mul_pow, valuation_compat]

private theorem phi_power_inequality {φ : ℝ} {u w k : ℕ} (hk : 0 < k) (hu : u ≤ k * w) (hw : k * w < u + k) (hφ : 0 < φ) :
    φ ^ (2 * w) * (φ ^ (2 * u)) ^ (-(k : ℝ)⁻¹) ≤ 1 + φ ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (u : ℝ) ≤ k * w := by exact_mod_cast hu
  have hw' : (k : ℝ) * w ≤ u + k := by exact_mod_cast hw.le
  have he : φ ^ (2 * w) * (φ ^ (2 * u)) ^ (-(k : ℝ)⁻¹) = φ ^ ((2 * w : ℝ) - 2 * u / k) := by
    rw [← Real.rpow_natCast φ (2 * u), ← Real.rpow_mul hφ.le, ← Real.rpow_natCast φ (2 * w),
      ← Real.rpow_add hφ]
    congr 1
    push_cast
    ring
  have he0 : 0 ≤ (2 * w : ℝ) - 2 * u / k := by
    rw [sub_nonneg, div_le_iff₀ hk']
    nlinarith
  have e2_intertwining : (2 * w : ℝ) - 2 * u / k ≤ 2 := by
    have : (2 * w : ℝ) - 2 ≤ 2 * u / k := by
      rw [le_div_iff₀ hk']
      nlinarith
    linarith
  rw [he]
  rcases le_total φ 1 with h1 | h1
  · have := Real.rpow_le_one hφ.le h1 he0
    nlinarith [sq_nonneg φ]
  · have := Real.rpow_le_rpow_of_exponent_le h1 e2_intertwining
    rw [Real.rpow_two] at this
    linarith

private theorem ennreal_power_inequality {φ A B C P M : ℝ} {u w k m : ℕ} (hk : 0 < k) (hu : u ≤ k * w)
    (hw : k * w < u + k) (hφ : 0 ≤ φ) (hB : 0 ≤ B) (hC : 0 < C) (hP : 0 < P)
    (hM : 1 + φ ^ 2 ≤ M * P) (h : φ ^ (2 * u) * B ≤ C * A) (E : ℝ≥0∞) :
    ENNReal.ofReal (φ ^ (2 * w)) * E * (ENNReal.ofReal A ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((P ^ (m + 1))⁻¹)) ≤
      ENNReal.ofReal C ^ (k : ℝ)⁻¹ * ENNReal.ofReal M *
        (E * (ENNReal.ofReal B ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((P ^ m)⁻¹))) := by
  set c : ℝ := (k : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hA' : ENNReal.ofReal A ^ (-c) ≤
      ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) * ENNReal.ofReal B ^ (-c) * ENNReal.ofReal C ^ c := by
    have h1 : ENNReal.ofReal (φ ^ (2 * u) * B * C⁻¹) ≤ ENNReal.ofReal A := by
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, div_le_iff₀ hC]
      linarith
    have h2 : ENNReal.ofReal A ^ (-c) ≤ ENNReal.ofReal (φ ^ (2 * u) * B * C⁻¹) ^ (-c) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hc0)
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hC]
    have h_divisibility_2 : (ENNReal.ofReal C)⁻¹ ^ (-c) = ENNReal.ofReal C ^ c := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    rw [h_divisibility_2]
  have hφ' : ENNReal.ofReal (φ ^ (2 * w)) * ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) ≤ ENNReal.ofReal (M * P) := by
    rcases hφ.eq_or_lt with h0 | h0
    · subst h0
      rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · subst hw0
        have hu0 : u = 0 := by omega
        subst hu0
        simp only [mul_zero, pow_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · rw [zero_pow (by omega), ENNReal.ofReal_zero, zero_mul]
        exact zero_le
    · rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((phi_power_inequality hk hu hw h0).trans hM)
  have hm_applied : ENNReal.ofReal (M * P) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) =
      ENNReal.ofReal M * ENNReal.ofReal ((P ^ m)⁻¹) := by
    have omega1_relation : 0 ≤ M := by
      have : 0 < M * P := by nlinarith [sq_nonneg φ]
      exact (pos_of_mul_pos_left this hP.le).le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul omega1_relation]
    congr 1
    rw [pow_succ]
    field_simp
  calc ENNReal.ofReal (φ ^ (2 * w)) * E * (ENNReal.ofReal A ^ (-c) * ENNReal.ofReal ((P ^ (m + 1))⁻¹))
      ≤ ENNReal.ofReal (φ ^ (2 * w)) * E * ((ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) * ENNReal.ofReal B ^ (-c) *
          ENNReal.ofReal C ^ c) * ENNReal.ofReal ((P ^ (m + 1))⁻¹)) := by gcongr
    _ = (ENNReal.ofReal (φ ^ (2 * w)) * ENNReal.ofReal (φ ^ (2 * u)) ^ (-c)) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) *
          (ENNReal.ofReal C ^ c * (E * ENNReal.ofReal B ^ (-c))) := by ring
    _ ≤ ENNReal.ofReal (M * P) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) *
          (ENNReal.ofReal C ^ c * (E * ENNReal.ofReal B ^ (-c))) := by gcongr
    _ = ENNReal.ofReal C ^ c * ENNReal.ofReal M * (E * (ENNReal.ofReal B ^ (-c) * ENNReal.ofReal ((P ^ m)⁻¹))) := by
          rw [hm_applied]; ring

private theorem pull_preserves_holomorphic_mul_coord_pow {n w : ℕ} {X X' : Type} [TopologicalSpace X'] {U : structure_with_polynomial_data X (n + 1)}
    {π : X' → X} (a : complex_vector_main_multivariable_approximation (n + 1)) {F : X' → ℂ} (hF : (U.pull π).holomorphic_on_chart F) :
    (U.pull π).holomorphic_on_chart (fun z => U.submodule_x a (π z) ^ w * F z) := by
  intro O σ hσ
  have hF' := hF O σ hσ
  have hdiff : DifferentiableOn ℂ
      (fun ξ : complex_vector_main_multivariable_approximation (n + 1) => (ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) ^ w * (F ∘ σ) ξ) O :=
    DifferentiableOn.mul (Differentiable.differentiableOn (by fun_prop)) hF'
  refine hdiff.congr fun ξ hξ => ?_
  have hp : U.p (π (σ ξ)) = ξ := (hσ.2.2 ξ hξ).2
  simp [structure_with_polynomial_data.submodule_x, hp]

private theorem slice_pullback_extension_bound (l : entropy_admissibility) (x : structure_embedding) {n k r d m u w : ℕ} {X X' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] {U : structure_with_polynomial_data X (n + 1)} {π : X' → X} {W : Fin r → X → ℂ}
    {g : Fin m → X → ℂ} {a : complex_vector_main_multivariable_approximation (n + 1)} {C : ℝ} (hU : U.valid_branch_chart) (hπ : U.degree_d_covering π d) (hk : 0 < k)
    (ha : (U.slice a).Δ ≠ 0) (hg : ∀ i, U.holomorphic_on_chart (g i)) (hu : u ≤ k * w) (hw : k * w < u + k)
    (hC : ∀ x ∈ U.Ω, ‖U.submodule_x a x‖ ^ (2 * u) * le_sq_bound g x ≤ C * le_sq_bound W x) {G : X' → ℂ}
    (hG : G ∈ ((U.slice a).pull π).degree_submodule (((U.slice a).pull π).integrand (fun i => g i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))) :
    ∃ F : X' → ℂ, (U.pull π).holomorphic_on_chart F ∧ (∀ z ∉ (U.pull π).Ω, F z = 0) ∧ (∀ z ∈ ((U.slice a).pull π).Ω, F z = G z) ∧
      (fun z => U.submodule_x a (π z) ^ w * F z) ∈
        (U.pull π).degree_submodule ((U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1)) := by
  have hcov := l.cover (n + 1) X X' U π d hU hπ
  have hV : (U.pull π).valid_branch_chart := hcov.1
  have gap_eq : ∀ i, (U.pull π).holomorphic_on_chart (g i ∘ π) := fun i => hcov.2.2.1 _ (hg i)
  obtain ⟨C0, valuation_compat_4⟩ := x n
  obtain ⟨F, hF, hFG, -⟩ := valuation_compat_4 X' (U.pull π) a (Fin m) (fun i => g i ∘ π) (k : ℝ)⁻¹ (2 * n + 1) hV ha gap_eq
    (by positivity) (by omega) G hG
  refine ⟨F, hF.1, hF.2.1, fun z hz => hFG hz, pull_preserves_holomorphic_mul_coord_pow a hF.1, fun z hz => by simp [hF.2.1 z hz], ?_⟩
  set c : ℝ := (k : ℝ)⁻¹ with hc
  set C1 : ℝ := max C 1 with spectrum_map_comp_2
  set T : ℝ := ∑ i, ‖a i‖ with hT
  set K : ℝ≥0∞ := ENNReal.ofReal C1 ^ c * ENNReal.ofReal (1 + (1 + T) ^ 2) with hK
  have h_goal : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → X → ℂ) (x : X), 0 ≤ le_sq_bound v x := fun v x =>
    Finset.sum_nonneg fun i _ => by positivity
  have existence_special_eigenvector : ∀ z, ‖U.submodule_x a (π z) ^ w * F z‖ₑ ^ 2 * (U.pull π).integrand (fun i => W i ∘ π) c (2 * (n + 1) + 1) z ≤
      K * (‖F z‖ₑ ^ 2 * (U.pull π).integrand (fun i => g i ∘ π) c (2 * n + 1 + 1) z) := by
    intro z
    by_cases hz : π z ∈ U.Ω
    · have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p (π z)) := Finset.sum_nonneg fun i _ => by positivity
      have hφ := norm_bound_valuation_dimension_and_covering_bounds U a (π z)
      have h1 : ‖U.submodule_x a (π z)‖ ^ (2 * u) * le_sq_bound g (π z) ≤ C1 * le_sq_bound W (π z) :=
        (hC (π z) hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)   (hsq W _))
      have hM : 1 + ‖U.submodule_x a (π z)‖ ^ 2 ≤ (1 + (1 + T) ^ 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p (π z))) := by nlinarith
      have key := ennreal_power_inequality (m := 2 * n + 1 + 1) hk hu hw (norm_nonneg        _) (hsq g (π z))
        (lt_of_lt_of_le one_pos (le_max_right C 1)) (by linarith) hM h1     (‖F z‖ₑ ^ 2)
      have hE : ‖U.submodule_x a (π z) ^ w * F z‖ₑ ^ 2 =
          ENNReal.ofReal (‖U.submodule_x a (π z)‖ ^ (2 * w)) * ‖F z‖ₑ ^ 2 := by
        rw [enorm_mul, mul_pow, enorm_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm w 2]
      have hm : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
      simp only [structure_with_polynomial_data.integrand]
      rw [hE, hm]
      exact key
    · have : F z = 0 := hF.2.1 z hz
      simp [this]
  calc (U.pull π).top_val (fun z => ‖U.submodule_x a (π z) ^ w * F z‖ₑ ^ 2 *
        (U.pull π).integrand (fun i => W i ∘ π) c (2 * (n + 1) + 1) z)
      ≤ (U.pull π).top_val (fun z => K * (‖F z‖ₑ ^ 2 * (U.pull π).integrand (fun i => g i ∘ π) c (2 * n + 1 + 1) z)) :=
        lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun z => existence_special_eigenvector z
    _ = K * (U.pull π).top_val (fun z => ‖F z‖ₑ ^ 2 * (U.pull π).integrand (fun i => g i ∘ π) c (2 * n + 1 + 1) z) := by
        simp only [structure_with_polynomial_data.top_val, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' K _ h_goal
    _ < ⊤ := ENNReal.mul_lt_top h_goal.lt_top hF.2.2

private theorem holomorphic_add {n : ℕ} {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : V.holomorphic_on_chart f)
    (hg : V.holomorphic_on_chart g) : V.holomorphic_on_chart (fun x => f x + g x) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

private theorem analytic_on_mul {n : ℕ} {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : V.holomorphic_on_chart f)
    (hg : V.holomorphic_on_chart g) : V.holomorphic_on_chart (fun x => f x * g x) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private theorem analytic_on_const {n : ℕ} {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} (b : ℂ) : V.holomorphic_on_chart (fun _ => b) :=
  fun _ _ _ => differentiableOn_const b

private theorem analytic_finset_sum {n : ℕ} {X ι : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i, V.holomorphic_on_chart (f i)) : V.holomorphic_on_chart (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_on_const (V := V) 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using holomorphic_add (hf i) ih

private theorem holomorphic_pow {n : ℕ} {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n} {f : X → ℂ} (hf : V.holomorphic_on_chart f)
    (e : ℕ) : V.holomorphic_on_chart (fun x => f x ^ e) := by
  induction e with
  | zero => simpa using analytic_on_const (V := V) 1
  | succ e ih => simpa [pow_succ] using analytic_on_mul ih hf

private theorem analytic_coordinate {n : ℕ} {X : Type} [TopologicalSpace X] (V : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) :
    V.holomorphic_on_chart (V.submodule_x a) := by
  intro O σ h
  have hd : DifferentiableOn ℂ (fun ξ : complex_vector_main_multivariable_approximation (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) O := by
    fun_prop
  refine hd.congr fun ξ hξ => ?_
  simp [structure_with_polynomial_data.submodule_x, (h.2.2 ξ hξ).2]

private theorem zero_divides_implies_zero (c : full_structural_bundle_height_bound_conjectures_3) {n : ℕ} {X : Type} [TopologicalSpace X]
    {V : structure_with_polynomial_data X (n + 1)} {a : complex_vector_main_multivariable_approximation (n + 1)} (hV : V.valid_branch_chart) (e : ℕ) :
    ∀ f : X → ℂ, V.holomorphic_on_chart f → (∀ x ∈ V.Ω, V.submodule_x a x ^ e * f x = 0) → ∀ x ∈ V.Ω, f x = 0 := by
  induction e with
  | zero => intro f _ h x hx; simpa using h x hx
  | succ e ih =>
    intro f hf h
    have h' := ih (fun x => V.submodule_x a x * f x) (analytic_on_mul (analytic_coordinate V a) hf)
      (fun x hx => by rw [← mul_assoc, ← pow_succ]; exact h x hx)
    exact (c.cond_implication_b n X V a f hV hf).1 h'

private theorem linear_independent_coord_mul (c : full_structural_bundle_height_bound_conjectures_3) {n N : ℕ} {X : Type} [TopologicalSpace X]
    {V : structure_with_polynomial_data X (n + 1)} {a : complex_vector_main_multivariable_approximation (n + 1)} (hV : V.valid_branch_chart) {w : Fin N → ℕ} (hw : Function.Injective w)
    {s : Fin N → ℕ} {F : ∀ i, Fin (s i) → X → ℂ} (hF : ∀ i j, V.holomorphic_on_chart (F i j))
    (hind : ∀ i, LinearIndependent ℂ (fun j => (V.slice a).Ω.indicator (F i j))) :
    LinearIndependent ℂ (fun p : Σ i, Fin (s i) => fun z => V.submodule_x a z ^ w p.1 * F p.1 p.2 z) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c' hc
  by_contra kernel_nonzero
  obtain ⟨p, hp⟩ := not_forall.1 kernel_nonzero
  set I : Finset (Fin N) := Finset.univ.filter (fun i => ∃ j, c' ⟨i, j⟩ ≠ 0)
  have h_card_bound_8 : I.Nonempty := ⟨p.1, by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨p.2, hp⟩⟩
  obtain ⟨i₀, min_image_x, exists_orthogonal_nilpotent_element⟩ := I.exists_min_image w h_card_bound_8
  set h : Fin N → X → ℂ := fun i z => ∑ j, c' ⟨i, j⟩ * F i j z
  have hrel : ∀ z, ∑ i, V.submodule_x a z ^ w i * h i z = 0 := by
    intro z
    have := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_sigma] at this
    simpa [h, Finset.mul_sum, mul_left_comm] using this
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∉ I, ∀ z, h i z = 0 := by
    intro i hi z
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    simp [h, hi]
  set H : X → ℂ := fun z => ∑ i, V.submodule_x a z ^ (w i - w i₀) * h i z
  have h_homogeneous_in_ideal : ∀ z, V.submodule_x a z ^ w i₀ * H z = 0 := by
    intro z
    rw [← hrel z]
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (exists_orthogonal_nilpotent_element i hi)]
    · simp [house_zero_eq_zero_house_function_and_theta_polynomials i hi z]
  have minimal_bound_result : V.holomorphic_on_chart H := analytic_finset_sum _ fun i =>
    analytic_on_mul (holomorphic_pow (analytic_coordinate V a) _) (analytic_finset_sum _ fun j => analytic_on_mul (analytic_on_const _) (hF i j))
  have h_alg_indep_apply : ∀ z ∈ V.Ω, H z = 0 := zero_divides_implies_zero c hV (w i₀) H minimal_bound_result (fun z _ => h_homogeneous_in_ideal z)
  have h_diff_on : ∀ z ∈ (V.slice a).Ω, h i₀ z = 0 := by
    intro z hz
    have hf : V.submodule_x a z = 0 := by
      simp only [structure_with_polynomial_data.slice] at hz
      simp [structure_with_polynomial_data.submodule_x, hz.2]
    have norm_nonneg_z := h_alg_indep_apply z hz.1
    simp only [H] at norm_nonneg_z
    rw [Finset.sum_eq_single i₀] at norm_nonneg_z
    · simpa using norm_nonneg_z
    · intro i _ hi
      by_cases h_upper_bound_12 : i ∈ I
      · have hpos : 0 < w i - w i₀ :=
          Nat.sub_pos_of_lt (lt_of_le_of_ne (exists_orthogonal_nilpotent_element i h_upper_bound_12) (fun e => hi (hw e.symm)))
        simp [hf, zero_pow hpos.ne']
      · simp [house_zero_eq_zero_house_function_and_theta_polynomials i h_upper_bound_12 z]
    · simp
  have hc0 := (Fintype.linearIndependent_iff.1 (hind i₀)) (fun j => c' ⟨i₀, j⟩) (by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hz : z ∈ (V.slice a).Ω
    · simp only [Set.indicator_of_mem hz]
      exact h_diff_on z hz
    · simp [Set.indicator_of_notMem hz])
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at min_image_x
  obtain ⟨j, hj⟩ := min_image_x
  exact hj (hc0 j)

private theorem inductive_step_main_valuation_dimension_and_covering_bounds (l : entropy_admissibility) (c : full_structural_bundle_height_bound_conjectures_3) (x : structure_embedding) {n : ℕ} (ih : pullback_linear_independence_bound n) :
    pullback_linear_independence_bound (n + 1) := by
  intro k r d X X' _ _ U π W hU hπ hk hW hind
  have : (ae (volume : Measure (complex_vector_main_multivariable_approximation (n + 1)))).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨a, ha⟩ : ∃ a : complex_vector_main_multivariable_approximation (n + 1), (U.slice a).Δ ≠ 0 := (l.slice n X U hU).1.exists
  have hS := (l.slice n X U hU).2 a ha
  obtain ⟨N, w, u, m, g, C, hw_mem, hwu, hg, h_main_divisibility, hC, hr⟩ := smooth_approximation_tools_2.analytic_function_algebra.geometric_data_bundle.main_divisibility_decomposition c hU ha hk hW hind
  have hG := fun i => ih k (m i) d X X' (U.slice a) π (g i) hS.1 (slice_preserves_valuation_dimension_and_covering_bounds a hπ) hk
    (fun j => hS.2.2.1 _ (hg i j)) (h_main_divisibility i)
  choose s G hsG h_group_2 hg_extra using hG
  have hF := fun i j => slice_pullback_extension_bound l x hU hπ hk ha (hg i) (hwu i).1 (hwu i).2 (hC i) (hg_extra i j)
  choose F h_f_property_2 hF0 h_f_eq_enreal h_property_3 using hF
  have hV := (l.cover (n + 1) X X' U π d hU hπ).1
  refine ⟨∑ i, s i, fun j => (fun p : Σ i, Fin (s i) => fun z => U.submodule_x a (π z) ^ w p.1 * F p.1 p.2 z)
    (finSigmaFinEquiv.symm j), ?_, ?_, fun j => h_property_3 _ _⟩
  · calc d * r ≤ d * (k * ∑ i, m i) := Nat.mul_le_mul_left _ hr
      _ = k * ∑ i, d * m i := by rw [← Finset.mul_sum]; ring
      _ ≤ k * ∑ i, k ^ n * s i := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => hsG i)
      _ = k ^ (n + 1) * ∑ i, s i := by rw [← Finset.mul_sum]; ring
  · have h_diff_on : ∀ i, LinearIndependent ℂ (fun j => ((U.pull π).slice a).Ω.indicator (F i j)) := by
      intro i
      convert h_group_2 i using 1
      funext j z
      by_cases hz : z ∈ ((U.slice a).pull π).Ω
      · exact (Set.indicator_of_mem hz _).trans (h_f_eq_enreal i j z hz)
      · exact (Set.indicator_of_notMem hz _).trans ((hg_extra i j).2.1 z hz).symm
    exact (linear_independent_coord_mul c (V := U.pull π) (a := a) hV hw_mem h_f_property_2 h_diff_on).comp _
      finSigmaFinEquiv.symm.injective

theorem main_result_prop_l : prop_pullback_linear_independence_chain := by
  intro l c x n
  induction n with
  | zero => exact pullback_bound_base_case
  | succ n ih => exact inductive_step_main_valuation_dimension_and_covering_bounds l c x ih

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
