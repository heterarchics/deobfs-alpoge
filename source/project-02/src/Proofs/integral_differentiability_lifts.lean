import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace integral_differentiability_lifts

theorem fiber_integral_congr {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x = g' x) : U.top_val g = U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  congr 1
  funext ξ
  exact tsum_congr fun x => hg x.1 x.2.1

theorem integral_monotone_in_g {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ g' x) : U.top_val g ≤ U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => hg x.1 x.2.1

theorem integral_smul_left {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.top_val (fun x => c * g x) = c * U.top_val g := by
  unfold structure_with_polynomial_data.top_val
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem integral_smul_right_integral_differentiability_lifts {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.top_val (fun x => g x * c) = U.top_val g * c := by
  rw [mul_comm, ← integral_smul_left U c hc]
  congr 1
  funext x
  exact mul_comm _ _

theorem differentiableAt_finset_prod {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → lifting_data_valuation_ring_axioms m → ℂ} {w₀ : lifting_data_valuation_ring_axioms m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) w₀ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem differentiableAt_finset_sum {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → lifting_data_valuation_ring_axioms m → ℂ} {w₀ : lifting_data_valuation_ring_axioms m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) w₀ :=
  DifferentiableAt.fun_sum hf

theorem differentiableAt_pair_extraction {m : ℕ} (a b : Fin m) (w₀ : lifting_data_valuation_ring_axioms m) :
    DifferentiableAt ℂ (fun w : lifting_data_valuation_ring_axioms m => (![w a, w b] : lifting_data_valuation_ring_axioms 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) a w₀
  · exact differentiableAt_apply (𝕜 := ℂ) b w₀

theorem differentiableAt_const_pair (c : ℂ) (w₀ : lifting_data_valuation_ring_axioms 1) :
    DifferentiableAt ℂ (fun w : lifting_data_valuation_ring_axioms 1 => (![w 0, c] : lifting_data_valuation_ring_axioms 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
  · exact differentiableAt_const c

theorem differentiableAt_matrix_det {g : ℕ} {M : lifting_data_valuation_ring_axioms 1 → Matrix (Fin g) (Fin g) ℂ} {w₀ : lifting_data_valuation_ring_axioms 1}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) w₀) :
    DifferentiableAt ℂ (fun w => (M w).det) w₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact differentiableAt_finset_sum _ fun s _ =>
    (differentiableAt_const _).mul (differentiableAt_finset_prod _ fun i _ => hM _ _)

def det_of_eval_matrix {Y : Type} {g : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) : ℂ :=
  (Matrix.of fun i j => h i (y j)).det

theorem continuousOn_norm_sq_mul_ennreal {X : Type} [TopologicalSpace X] {s : Set X} {F : X → ℂ} {r : X → ℝ}
    (hF : ContinuousOn F s) (hr : ContinuousOn r s) :
    ContinuousOn (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) s := by
  have he : (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) =
      fun z => ((‖F z‖₊ ^ 2 * (r z).toNNReal : NNReal) : ℝ≥0∞) := by
    funext z
    simp [ENNReal.ofReal, enorm_eq_nnnorm]
  rw [he]
  exact ENNReal.continuous_coe.comp_continuousOn
    (((continuous_nnnorm.comp_continuousOn hF).pow 2).mul
      (continuous_real_toNNReal.comp_continuousOn hr))

theorem local_section_exists_integral_differentiability_lifts (h_approx_cond_2 : covering_basic_properties) {X : Type} [TopologicalSpace X] {n : ℕ}
    {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.local_section O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := h_approx_cond_2 n X U hU
  have h0 : U.monodromy_around_circle fun _ => 0 := fun O σ _ => differentiableOn_const (0 : ℂ)
  obtain ⟨O, σ, h1, h2, h3, -⟩ := (h5 _).1 h0 x hx
  exact ⟨O, σ, h1, h2, h3⟩

theorem differentiableAt_composition_section (h_approx_cond_2 : covering_basic_properties) {X : Type} [TopologicalSpace X] {n m : ℕ} {U : structure_with_polynomial_data X n}
    (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.monodromy_around_circle f) {ρ : lifting_data_valuation_ring_axioms m → X} {A : lifting_data_valuation_ring_axioms m → lifting_data_valuation_ring_axioms n}
    {w₀ : lifting_data_valuation_ring_axioms m} (hρ : ContinuousAt ρ w₀) (hA : DifferentiableAt ℂ A w₀)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 w₀, ρ w ∈ U.Ω ∧ U.p (ρ w) = A w) :
    DifferentiableAt ℂ (fun w => f (ρ w)) w₀ := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := h_approx_cond_2 n X U hU
  have hx : ρ w₀ ∈ U.Ω := homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhds.1
  obtain ⟨O, σ, hσ, w_pow_in_ring, h_val_ge_one, hd⟩ := (h5 f).1 hf (ρ w₀) hx
  have h_poly_coeff_nonneg : A w₀ = U.p (ρ w₀) := homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhds.2.symm
  have ht : Tendsto ρ (𝓝 w₀) (𝓝[U.Ω] (ρ w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ, homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => hw.1⟩
  have h_a4_ne_zero : ∀ᶠ x in 𝓝[U.Ω] (ρ w₀), σ (U.p x) = x := by
    have := h4 O σ hσ _ w_pow_in_ring
    rwa [h_val_ge_one] at this
  have mult_to_add_valuation : DifferentiableAt ℂ (f ∘ σ) (A w₀) := by
    rw [h_poly_coeff_nonneg]
    exact hd.differentiableAt (hσ.1.mem_nhds w_pow_in_ring)
  refine (mult_to_add_valuation.comp w₀ hA).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually h_a4_ne_zero, homogeneous_form_eval_diophantine_approximation_main_2] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h2.2, h1]

theorem lift_single_point_continuous (h_approx_cond_2 : covering_basic_properties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : structure_with_polynomial_data B 1} {T : structure_with_polynomial_data Y 2} {q : Y → B} (hS : valid_fibration_data C T q)
    {O : Set (lifting_data_valuation_ring_axioms 1)} {σ : lifting_data_valuation_ring_axioms 1 → B} (hσ : C.local_section O σ) {w₀ : lifting_data_valuation_ring_axioms 1} (hw₀ : w₀ ∈ O)
    {y₁ : Y} (hy₁ : y₁ ∈ T.Ω) (hq : q y₁ = σ w₀) :
    ∃ τ : lifting_data_valuation_ring_axioms 1 → Y, τ w₀ = y₁ ∧ ContinuousAt τ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, τ w ∈ T.Ω ∧ q (τ w) = σ w ∧ T.p (τ w) = ![w 0, T.p y₁ 1] := by
  obtain ⟨hC, hT, hqc, h_analyticity_2, -⟩ := hS
  obtain ⟨O', τ', hτ', h_obtain_result_5, h_tau_ne_zero⟩ := local_section_exists_integral_differentiability_lifts h_approx_cond_2 hT hy₁
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := h_approx_cond_2 1 B C hC
  have sigma_fixes_w : C.p (σ w₀) = w₀ := (hσ.2.2 w₀ hw₀).2
  let L : lifting_data_valuation_ring_axioms 1 → lifting_data_valuation_ring_axioms 2 := fun w => ![w 0, T.p y₁ 1]
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have l_pos : L w₀ = T.p y₁ := by
    funext i
    fin_cases i
    · show w₀ 0 = T.p y₁ 0
      rw [(h_analyticity_2 y₁ hy₁).2, hq, sigma_fixes_w]
    · rfl
  have h_comap_bound : O' ∈ 𝓝 (L w₀) := hτ'.1.mem_nhds (l_pos ▸ h_obtain_result_5)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 w₀, L w ∈ O' := hLc.continuousAt.preimage_mem_nhds h_comap_bound
  have h_scaling_factor : ContinuousAt (fun w => τ' (L w)) w₀ :=
    (hτ'.2.1.continuousAt h_comap_bound).comp hLc.continuousAt
  have g_nonzero_tau : τ' (L w₀) = y₁ := by rw [l_pos, h_tau_ne_zero]
  have eventually_in_t : ∀ᶠ w in 𝓝 w₀, τ' (L w) ∈ T.Ω ∧ T.p (τ' (L w)) = L w :=
    homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => hτ'.2.2 _ hw
  have h_coeff_eq_15 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝 y₁) := by
    rw [← g_nonzero_tau]
    exact h_scaling_factor
  have h1 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝[T.Ω] y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨h_coeff_eq_15, eventually_in_t.mono fun w hw => hw.1⟩
  have ht : Tendsto (fun w => q (τ' (L w))) (𝓝 w₀) (𝓝[C.Ω] (σ w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_in_t.mono fun w hw => (h_analyticity_2 _ hw.1).1⟩
    rw [← hq]
    exact (hqc y₁ hy₁).tendsto.comp h1
  refine ⟨fun w => τ' (L w), g_nonzero_tau, h_scaling_factor, ?_⟩
  filter_upwards [eventually_in_t, ht.eventually (h4 O σ hσ w₀ hw₀)] with w hw hw'
  refine ⟨hw.1, ?_, hw.2⟩
  have hp : C.p (q (τ' (L w))) = w := by
    funext i
    rw [Fin.fin_one_eq_zero i, ← (h_analyticity_2 _ hw.1).2, hw.2]
    rfl
  rw [← hw', hp]

theorem lift_finite_family_continuous (h_approx_cond_2 : covering_basic_properties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : structure_with_polynomial_data B 1} {T : structure_with_polynomial_data Y 2} {q : Y → B} (hS : valid_fibration_data C T q)
    {O : Set (lifting_data_valuation_ring_axioms 1)} {σ : lifting_data_valuation_ring_axioms 1 → B} (hσ : C.local_section O σ) {w₀ : lifting_data_valuation_ring_axioms 1} (hw₀ : w₀ ∈ O)
    {ι : Type} [Finite ι] {y : ι → Y} (hy : ∀ j, y j ∈ T.Ω ∧ q (y j) = σ w₀) :
    ∃ indexed_scalar_family : lifting_data_valuation_ring_axioms 1 → ι → Y, indexed_scalar_family w₀ = y ∧ ContinuousAt indexed_scalar_family w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ j,
      indexed_scalar_family w j ∈ T.Ω ∧ q (indexed_scalar_family w j) = σ w ∧ T.p (indexed_scalar_family w j) = ![w 0, T.p (y j) 1] := by
  choose τ h1 h2 h3 using fun j => lift_single_point_continuous h_approx_cond_2 hS hσ hw₀ (hy j).1 (hy j).2
  exact ⟨fun w j => τ j w, funext h1, continuousAt_pi.2 h2, eventually_all.2 h3⟩

theorem differentiableAt_F_composed_with_lift (h_approx_cond_2 : covering_basic_properties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : structure_with_polynomial_data B 1} {T : structure_with_polynomial_data Y 2} {q : Y → B} {N : ℕ}
    (hP : (joint_family_construction C T q N).valid_branch_chart) {F : B × (Fin N → Y) → ℂ}
    (hF : (joint_family_construction C T q N).monodromy_around_circle F) {O : Set (lifting_data_valuation_ring_axioms 1)} {σ : lifting_data_valuation_ring_axioms 1 → B}
    (hσ : C.local_section O σ) {w₀ : lifting_data_valuation_ring_axioms 1} (hw₀ : w₀ ∈ O) {indexed_scalar_family : lifting_data_valuation_ring_axioms 1 → Fin N → Y}
    {c : Fin N → ℂ} (hc : ContinuousAt indexed_scalar_family w₀)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 w₀, ∀ j, indexed_scalar_family w j ∈ T.Ω ∧ q (indexed_scalar_family w j) = σ w ∧ T.p (indexed_scalar_family w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => F (σ w, indexed_scalar_family w)) w₀ := by
  have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
  refine differentiableAt_composition_section h_approx_cond_2 hP hF (ρ := fun w => (σ w, indexed_scalar_family w))
    (A := fun w => (Fin.cons (w 0) c : lifting_data_valuation_ring_axioms (N + 1)))
    ((hσ.2.1.continuousAt hO).prodMk hc) ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
    · simpa using differentiableAt_const (c j)
  · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hO] with w h1 h2
    obtain ⟨h3, h4⟩ := hσ.2.2 w h2
    refine ⟨⟨h3, fun j => ⟨(h1 j).1, (h1 j).2.1⟩⟩, ?_⟩
    show (Fin.cons (C.p (σ w) 0) fun j => T.p (indexed_scalar_family w j) 1 : lifting_data_valuation_ring_axioms (N + 1)) = Fin.cons (w 0) c
    rw [h4]
    congr 1
    funext j
    exact (h1 j).2.2

theorem differentiableAt_symmetrized_F_lift (h_approx_cond_2 : covering_basic_properties) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : structure_with_polynomial_data B 1} {T : structure_with_polynomial_data Y 2} {q : Y → B} {g l : ℕ}
    (hP : (joint_family_construction C T q (l * g)).valid_branch_chart) {F : B × (Fin (l * g) → Y) → ℂ}
    (hF : (joint_family_construction C T q (l * g)).monodromy_around_circle F) {O : Set (lifting_data_valuation_ring_axioms 1)} {σ : lifting_data_valuation_ring_axioms 1 → B}
    (hσ : C.local_section O σ) {w₀ : lifting_data_valuation_ring_axioms 1} (hw₀ : w₀ ∈ O) {indexed_scalar_family : lifting_data_valuation_ring_axioms 1 → Fin g → Y}
    {c : Fin g → ℂ} (hc : ContinuousAt indexed_scalar_family w₀)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 w₀, ∀ j, indexed_scalar_family w j ∈ T.Ω ∧ q (indexed_scalar_family w j) = σ w ∧ T.p (indexed_scalar_family w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => alternation_sum (l := l) (fun z => F (σ w, z)) (indexed_scalar_family w)) w₀ := by
  unfold alternation_sum
  refine differentiableAt_finset_sum _ fun s _ => DifferentiableAt.const_mul ?_ _
  exact differentiableAt_F_composed_with_lift h_approx_cond_2 hP hF hσ hw₀
    (indexed_scalar_family := fun w j => indexed_scalar_family w (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (c := fun j => c (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (continuousAt_pi.2 fun j => continuousAt_pi.1 hc _) (homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw j => hw _)

theorem differentiableAt_det_eval_lift (h_approx_cond_2 : covering_basic_properties) {Y : Type} [TopologicalSpace Y] {T : structure_with_polynomial_data Y 2}
    (hT : T.valid_branch_chart) {g : ℕ} {h : Fin g → Y → ℂ} (hh : ∀ i, T.monodromy_around_circle (h i))
    {indexed_scalar_family : lifting_data_valuation_ring_axioms 1 → Fin g → Y} {c : Fin g → ℂ} {w₀ : lifting_data_valuation_ring_axioms 1} (hc : ContinuousAt indexed_scalar_family w₀)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 w₀, ∀ j, indexed_scalar_family w j ∈ T.Ω ∧ T.p (indexed_scalar_family w j) = ![w 0, c j]) :
    DifferentiableAt ℂ (fun w => det_of_eval_matrix h (indexed_scalar_family w)) w₀ :=
  differentiableAt_matrix_det (M := fun w => Matrix.of fun i j => h i (indexed_scalar_family w j)) fun i j =>
    differentiableAt_composition_section h_approx_cond_2 hT (hh i) (continuousAt_pi.1 hc j) (differentiableAt_const_pair (c j) w₀)
      (homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => hw j)

theorem product_over_fin_mul_eq_power {Y : Type} {g l : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) :
    alternation_sum (l := l) (fun z : Fin (l * g) → Y => ∏ j, h (finProdFinEquiv.symm j).2 (z j)) y =
      det_of_eval_matrix h y ^ l := by
  unfold alternation_sum det_of_eval_matrix
  have key : ∀ s : Fin l → Equiv.Perm (Fin g),
      (∏ j : Fin (l * g), h (finProdFinEquiv.symm j).2
        (y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) =
        ∏ m, ∏ i, h i (y (s m i)) := by
    intro s
    rw [Equiv.prod_comp finProdFinEquiv.symm (fun p => h p.2 (y (s p.1 p.2))),
      Fintype.prod_prod_type]
  simp_rw [key, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (m : Fin l) (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ i, h i (y (τ i)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Matrix.det_transpose,
    Matrix.det_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end integral_differentiability_lifts

theorem integral_differentiability_lifts : slice_to_fibered_to_determinant_to_integrability_implication := by
  intro hL h_sup_le_sup hPL hAB g l B Y _ _ C T q h H hS hh hbasis t
  classical
  have h_approx_cond_2 := hL.lintegral_tsum_ite_eq_change_of_vars
  have group_action_jet_smoothness := hL.slice
  have hC := hS.1
  have hT := hS.2.1
  have h_analyticity_2 := hS.2.2.2.1
  obtain ⟨hP, h_pl_bound, hPx⟩ := hPL (l * g) B Y C T q hS
  by_cases kernel_nonzero : (C.fiber_of_p t).Nonempty
  swap
  · refine ⟨fun _ => 0, fun O σ _ => differentiableOn_const (0 : ℂ),
      fun x hx => absurd ⟨x, hx⟩ kernel_nonzero, ?_⟩
    simp [structure_with_polynomial_data.top_val]
  obtain ⟨x₀, x_property, h_kernel_4⟩ := kernel_nonzero
  obtain ⟨-, -, h_sum_def_3, -, h_last_28⟩ := hPx x₀ x_property
  set P := joint_family_construction C T q (l * g) with h_p_def_4
  set S := P.slice (Pi.single 0 (C.p x₀ 0)) with h_s_def_3
  let pair_zero_eq_encode_decode_state : B × (Fin (l * g) → Y) → ℂ := fun z => ∏ j, h (finProdFinEquiv.symm j).2 (z.2 j)
  let f : B × (Fin (l * g) → Y) → ℂ := fun z => if z ∈ S.Ω then pair_zero_eq_encode_decode_state z else 0
  have rational_in_zmultiples_implies_zero : P.monodromy_around_circle pair_zero_eq_encode_decode_state := by
    intro O σ hσ w hw
    have hO : O ∈ 𝓝 w := hσ.1.mem_nhds hw
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => ∏ j, h (finProdFinEquiv.symm j).2 ((σ w).2 j)) w
    refine integral_differentiability_lifts.differentiableAt_finset_prod _ fun j _ => ?_
    refine integral_differentiability_lifts.differentiableAt_composition_section h_approx_cond_2 hT (hh _) (ρ := fun w => (σ w).2 j)
      (A := fun w => ![w 0, w j.succ])
      ((continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (hσ.2.1.continuousAt hO)))
      (integral_differentiability_lifts.differentiableAt_pair_extraction 0 j.succ w) ?_
    filter_upwards [hO] with v frame_derivative_formula
    obtain ⟨⟨-, h2⟩, h3⟩ := hσ.2.2 v frame_derivative_formula
    have t_pow_bound : C.p (σ v).1 0 = v 0 := by simpa [h_p_def_4, joint_family_construction] using congrFun h3 0
    have h3s : T.p ((σ v).2 j) 1 = v j.succ := by
      simpa [h_p_def_4, joint_family_construction] using congrFun h3 j.succ
    refine ⟨(h2 j).1, ?_⟩
    funext i
    fin_cases i
    · show T.p ((σ v).2 j) 0 = v 0
      rw [(h_analyticity_2 _ (h2 j).1).2, (h2 j).2, t_pow_bound]
    · exact h3s
  have neg_v_cont_on : ContinuousOn pair_zero_eq_encode_decode_state P.Ω := (h_approx_cond_2 _ _ P hP).2.2.2.2.2.1 pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero
  have bilinear_form_action_on_f_i : S.monodromy_around_circle f := by
    intro O σ hσ
    refine (((group_action_jet_smoothness _ _ P hP).2 _ h_sum_def_3).2.2.1 pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero O σ hσ).congr fun w hw => ?_
    have hm : σ w ∈ S.Ω := (hσ.2.2 w hw).1
    simp only [Function.comp_apply, f, if_pos hm]
  have hfm : S.top_val (fun z => ‖f z‖ₑ ^ 2) < ⊤ := by
    rw [integral_differentiability_lifts.fiber_integral_congr S (g' := fun z => ‖pair_zero_eq_encode_decode_state z‖ₑ ^ 2)
      fun z hz => by simp only [f, if_pos hz]]
    rw [h_last_28 (fun z => ‖pair_zero_eq_encode_decode_state z‖ₑ ^ 2) ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn neg_v_cont_on))]
    have hfin : (C.fiber_of_p (C.p x₀)).Finite := hC.2.2.2 _
    have := hfin.to_subtype
    have := Fintype.ofFinite (C.fiber_of_p (C.p x₀))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun x' _ => ?_
    exact (hAB g l Y (fiber_construction_hahn_series_approximation C T q x'.1) h (H x'.1) (hPx x'.1 x'.2.1).1
      (hbasis x'.1 x'.2.1)).2.1
  have f_in_adjoin : f ∈ S.submatrix_adjugate_row 0 := by
    refine ⟨bilinear_form_action_on_f_i, fun z hz => by simp only [f, if_neg hz], ?_⟩
    simpa using hfm
  obtain ⟨F, h_adjoin_2, hFf⟩ := h_sup_le_sup (l * g) _ P (C.p x₀ 0) hP h_sum_def_3 f f_in_adjoin
  obtain ⟨h_f_property_2, -, top_val_bound⟩ := h_adjoin_2
  have hFc : ContinuousOn F P.Ω := (h_approx_cond_2 _ _ P hP).2.2.2.2.2.1 F h_f_property_2
  let wt : B → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
  let m : B → ℝ≥0∞ := fun x =>
    (omega_tprod (fiber_construction_hahn_series_approximation C T q x) (l * g)).top_val fun y => ‖F (x, y)‖ₑ ^ 2
  have wt_nonneg : ∀ x, wt x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h_wt_ne_top : ∀ x, wt x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hk : C.top_val (fun x => m x * wt x) < ⊤ := by
    have hG : ContinuousOn (fun z => ‖F z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) P.Ω := by
      refine integral_differentiability_lifts.continuousOn_norm_sq_mul_ennreal hFc ?_
      have hp : ContinuousOn (fun z => P.p z 0) P.Ω :=
        (continuous_apply 0).comp_continuousOn (h_approx_cond_2 _ _ P hP).1
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.mul ?_))
      refine ContinuousOn.log
        (continuousOn_const.add ((continuous_norm.comp_continuousOn hp).pow 2)) ?_
      intro z _
      positivity
    have h1 := h_pl_bound _ hG
    calc C.top_val (fun x => m x * wt x) = P.top_val (fun z => ‖F z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) := by
          rw [h1]
          congr 1
          funext x
          rw [← integral_differentiability_lifts.integral_smul_right_integral_differentiability_lifts _ _ (h_wt_ne_top x)]
          congr 1
      _ < ⊤ := top_val_bound
  have K1 : ∀ x ∈ C.Ω, m x < ⊤ → ∃ index_map_2 : ℂ, (∀ y : Fin g → Y,
      (∀ j, y j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) →
        alternation_sum (l := l) (fun z => F (x, z)) y = index_map_2 * integral_differentiability_lifts.det_of_eval_matrix h y ^ l) ∧
      ENNReal.ofReal (‖index_map_2‖ ^ 2 * (H x).det.re ^ l) ≤ g.factorial ^ l * m x := by
    intro x hx hm
    obtain ⟨hFs, -, -, minimal_bound_result, -⟩ := hPx x hx
    obtain ⟨-, -, h3⟩ := hAB g l Y (fiber_construction_hahn_series_approximation C T q x) h (H x) hFs (hbasis x hx)
    obtain ⟨index_map_2, h4, h5⟩ := h3 (fun z => F (x, z)) (minimal_bound_result F h_f_property_2) hm
    exact ⟨index_map_2, h4, h5⟩
  have bounded_degree_property_approximation_growth_bounds : ∀ x ∈ C.Ω, ∀ y y' : Fin g → Y, (∀ j, y j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) →
      (∀ j, y' j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) →
      alternation_sum (l := l) (fun z => F (x, z)) y * integral_differentiability_lifts.det_of_eval_matrix h y' ^ l =
        alternation_sum (l := l) (fun z => F (x, z)) y' * integral_differentiability_lifts.det_of_eval_matrix h y ^ l := by
    intro x hx y y' hy hy'
    obtain ⟨O, σ, hσ, h_x_ne_zero, h_val_ge_one⟩ := integral_differentiability_lifts.local_section_exists_integral_differentiability_lifts h_approx_cond_2 hC hx
    obtain ⟨indexed_scalar_family, h_scalar_family, family_continuous, h_lift_cont⟩ := integral_differentiability_lifts.lift_finite_family_continuous h_approx_cond_2 hS hσ h_x_ne_zero (y := y)
      fun j => ⟨(hy j).1, (hy j).2.trans h_val_ge_one.symm⟩
    obtain ⟨h_lift_5, h_lift_continuity, h_continuous_5, lift_continuous⟩ := integral_differentiability_lifts.lift_finite_family_continuous h_approx_cond_2 hS hσ h_x_ne_zero (y := y')
      fun j => ⟨(hy' j).1, (hy' j).2.trans h_val_ge_one.symm⟩
    have e1 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, indexed_scalar_family w j ∈ T.Ω ∧ q (indexed_scalar_family w j) = σ w ∧
        T.p (indexed_scalar_family w j) 1 = T.p (y j) 1 :=
      h_lift_cont.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have h_finrank_sum_eq : ∀ᶠ w in 𝓝 (C.p x), ∀ j, h_lift_5 w j ∈ T.Ω ∧ q (h_lift_5 w j) = σ w ∧
        T.p (h_lift_5 w j) 1 = T.p (y' j) 1 :=
      lift_continuous.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have d1 := integral_differentiability_lifts.differentiableAt_symmetrized_F_lift h_approx_cond_2 hP h_f_property_2 hσ h_x_ne_zero family_continuous e1
    have valuation_ring_result := integral_differentiability_lifts.differentiableAt_symmetrized_F_lift h_approx_cond_2 hP h_f_property_2 hσ h_x_ne_zero h_continuous_5 h_finrank_sum_eq
    have d2 := integral_differentiability_lifts.differentiableAt_det_eval_lift h_approx_cond_2 hT hh family_continuous
      (h_lift_cont.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have n_k_plus_deriv_le_degree_bound := integral_differentiability_lifts.differentiableAt_det_eval_lift h_approx_cond_2 hT hh h_continuous_5
      (lift_continuous.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hΦ := (d1.mul (n_k_plus_deriv_le_degree_bound.pow l)).sub (valuation_ring_result.mul (d2.pow l))
    by_contra kernel_nonzero
    have h0 : alternation_sum (l := l) (fun z => F (σ (C.p x), z)) (indexed_scalar_family (C.p x)) *
        integral_differentiability_lifts.det_of_eval_matrix h (h_lift_5 (C.p x)) ^ l -
        alternation_sum (l := l) (fun z => F (σ (C.p x), z)) (h_lift_5 (C.p x)) *
        integral_differentiability_lifts.det_of_eval_matrix h (indexed_scalar_family (C.p x)) ^ l ≠ 0 := by
      rw [h_val_ge_one, h_scalar_family, h_lift_continuity]
      exact sub_ne_zero.2 kernel_nonzero
    have homogeneous_form_eval_diophantine_approximation_main_2 := hΦ.continuousAt.eventually_ne h0
    have h_det_norm_lower_bound : ∀ᶠ w in 𝓝 (C.p x), ∑' x' : C.fiber_of_p w, m x' * wt x' = ⊤ := by
      filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, h_lift_cont, lift_continuous, hσ.1.mem_nhds h_x_ne_zero] with w hw h1 h2 h3
      obtain ⟨h4, h5⟩ := hσ.2.2 w h3
      have hmem : σ w ∈ C.fiber_of_p w := ⟨h4, h5⟩
      refine eq_top_iff.2 (le_trans ?_ (ENNReal.le_tsum (⟨σ w, hmem⟩ : C.fiber_of_p w)))
      show ⊤ ≤ m (σ w) * wt (σ w)
      by_cases hm : m (σ w) = ⊤
      · rw [hm, ENNReal.top_mul (wt_nonneg _)]
      · exfalso
        obtain ⟨index_map_2, neg_varpi_le_xi, -⟩ := K1 (σ w) h4 (lt_top_iff_ne_top.2 hm)
        apply hw
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [neg_varpi_le_xi _ fun j => ⟨(h1 j).1, (h1 j).2.1⟩, neg_varpi_le_xi _ fun j => ⟨(h2 j).1, (h2 j).2.1⟩]
        ring
    obtain ⟨V, h_mem_nhds_2, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h_det_norm_lower_bound
    have hpos : 0 < volume V := hVo.measure_pos volume ⟨_, hxV⟩
    have htop : C.top_val (fun x => m x * wt x) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, V.indicator (fun _ => ⊤) w := by
            rw [lintegral_indicator_const hVo.measurableSet, ENNReal.top_mul hpos.ne']
        _ ≤ C.top_val (fun x => m x * wt x) := by
            unfold structure_with_polynomial_data.top_val
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ V
            · rw [Set.indicator_of_mem hw]
              exact (h_mem_nhds_2 hw).ge
            · rw [Set.indicator_of_notMem hw]
              exact bot_le
    exact hk.ne htop
  have cone_satisfaction : ∀ x ∈ C.Ω, ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) ∧
      integral_differentiability_lifts.det_of_eval_matrix h y ≠ 0 := fun x hx =>
    (hAB g l Y (fiber_construction_hahn_series_approximation C T q x) h (H x) (hPx x hx).1 (hbasis x hx)).1
  have exists_section : ∃ ξ : B → ℂ, ∀ x ∈ C.Ω, ∀ y : Fin g → Y, (∀ j, y j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) →
      integral_differentiability_lifts.det_of_eval_matrix h y ≠ 0 →
        ξ x = alternation_sum (l := l) (fun z => F (x, z)) y / integral_differentiability_lifts.det_of_eval_matrix h y ^ l := by
    refine ⟨fun x => if hx : ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) ∧
      integral_differentiability_lifts.det_of_eval_matrix h y ≠ 0 then alternation_sum (l := l) (fun z => F (x, z)) hx.choose /
        integral_differentiability_lifts.det_of_eval_matrix h hx.choose ^ l else 0, fun x hx y hy hd => ?_⟩
    have he : ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber_construction_hahn_series_approximation C T q x).Ω) ∧
        integral_differentiability_lifts.det_of_eval_matrix h y ≠ 0 := ⟨y, hy, hd⟩
    simp only [dif_pos he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    rw [div_eq_div_iff (pow_ne_zero _ h2) (pow_ne_zero _ hd)]
    exact bounded_degree_property_approximation_growth_bounds x hx _ _ h1 hy
  obtain ⟨ξ, hξ⟩ := exists_section
  refine ⟨ξ, ?_, ?_, ?_⟩
  ·
    intro O σ hσ w₀ hw₀
    have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
    obtain ⟨hx, -⟩ := hσ.2.2 w₀ hw₀
    obtain ⟨y, hy, hd⟩ := cone_satisfaction _ hx
    obtain ⟨indexed_scalar_family, h_scalar_family, family_continuous, h_lift_cont⟩ := integral_differentiability_lifts.lift_finite_family_continuous h_approx_cond_2 hS hσ hw₀ (y := y)
      fun j => ⟨(hy j).1, (hy j).2⟩
    have e1 : ∀ᶠ w in 𝓝 w₀, ∀ j, indexed_scalar_family w j ∈ T.Ω ∧ q (indexed_scalar_family w j) = σ w ∧
        T.p (indexed_scalar_family w j) 1 = T.p (y j) 1 :=
      h_lift_cont.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hA := integral_differentiability_lifts.differentiableAt_symmetrized_F_lift h_approx_cond_2 hP h_f_property_2 hσ hw₀ family_continuous e1
    have hD := integral_differentiability_lifts.differentiableAt_det_eval_lift h_approx_cond_2 hT hh family_continuous
      (h_lift_cont.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have moller_character_formula : integral_differentiability_lifts.det_of_eval_matrix h (indexed_scalar_family w₀) ≠ 0 := by rw [h_scalar_family]; exact hd
    have h_analytic_5 : DifferentiableAt ℂ (fun w => integral_differentiability_lifts.det_of_eval_matrix h (indexed_scalar_family w) ^ l) w₀ :=
      hD.pow l
    have hx0 : integral_differentiability_lifts.det_of_eval_matrix h (indexed_scalar_family w₀) ^ l ≠ 0 := pow_ne_zero _ moller_character_formula
    have hR : DifferentiableAt ℂ (fun w => alternation_sum (l := l) (fun z => F (σ w, z)) (indexed_scalar_family w) /
        integral_differentiability_lifts.det_of_eval_matrix h (indexed_scalar_family w) ^ l) w₀ := by
      simp only [div_eq_mul_inv]
      exact hA.mul (h_analytic_5.fun_inv hx0)
    refine (hR.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO, h_lift_cont, hD.continuousAt.eventually_ne moller_character_formula] with w hw h1 h2
    exact hξ _ (hσ.2.2 w hw).1 _ (fun j => ⟨(h1 j).1, (h1 j).2.1⟩) h2
  ·
    intro x hxt
    obtain ⟨hx, hxp⟩ := hxt
    obtain ⟨y, hy, hd⟩ := cone_satisfaction x hx
    rw [hξ x hx y hy hd]
    have hpx : C.p x = C.p x₀ := hxp.trans h_kernel_4.symm
    have halt : alternation_sum (l := l) (fun z => F (x, z)) y = integral_differentiability_lifts.det_of_eval_matrix h y ^ l := by
      rw [← integral_differentiability_lifts.product_over_fin_mul_eq_power h y]
      unfold alternation_sum
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hmem : (x, fun j => y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
          ∈ S.Ω := by
        refine ⟨⟨hx, fun j => ⟨(hy _).1, (hy _).2⟩⟩, ?_⟩
        simp [h_p_def_4, joint_family_construction, hpx]
      beta_reduce
      rw [hFf hmem]
      simp only [f, pair_zero_eq_encode_decode_state, if_pos hmem]
    rw [halt, div_self (pow_ne_zero _ hd)]
  ·
    refine lt_of_le_of_lt (integral_differentiability_lifts.integral_monotone_in_g C
      (g' := fun x => (g.factorial ^ l : ℝ≥0∞) * (m x * wt x)) ?_) ?_
    · intro x hx
      by_cases hm : m x = ⊤
      · rw [hm, ENNReal.top_mul (wt_nonneg x), ENNReal.mul_top (pow_ne_zero _ (by
          exact_mod_cast (Nat.factorial_pos g).ne'))]
        exact le_top
      · obtain ⟨index_map_2, neg_varpi_le_xi, hb⟩ := K1 x hx (lt_top_iff_ne_top.2 hm)
        obtain ⟨y, hy, hd⟩ := cone_satisfaction x hx
        have he : ξ x = index_map_2 := by
          rw [hξ x hx y hy hd, neg_varpi_le_xi y hy, mul_div_assoc, div_self (pow_ne_zero _ hd), mul_one]
        rw [he, div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity), ← mul_assoc]
        refine mul_le_mul' hb (le_of_eq ?_)
        have hb1 : 0 < 1 + ‖C.p x 0‖ ^ 2 := by positivity
        show ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ 2)⁻¹ =
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
        congr 1
        have hn : squared_norm_sum_main_multivariable_approximation (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [squared_norm_sum_main_multivariable_approximation]
        rw [hn, Real.exp_neg, show 2 * Real.log (1 + ‖C.p x 0‖ ^ 2) =
          Real.log ((1 + ‖C.p x 0‖ ^ 2) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    · rw [integral_differentiability_lifts.integral_smul_left C _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top hk

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
