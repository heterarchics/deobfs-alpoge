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

namespace product_fiber_local_sections

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem mem_product_fiber_iff {F : structure_with_polynomial_data Y 1} {N : ℕ} {ξ : lifting_data_valuation_ring_axioms N} {y : Fin N → Y} :
    y ∈ (omega_tprod F N).fiber_of_p ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [structure_with_polynomial_data.fiber_of_p, omega_tprod, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem singleton_fin_eq_id (ξ : lifting_data_valuation_ring_axioms 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem mem_fiber_single_iff {F : structure_with_polynomial_data Y 1} {t : ℂ} {x : Y} :
    x ∈ F.fiber_of_p (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [structure_with_polynomial_data.fiber_of_p, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← singleton_fin_eq_id (F.p x), h2]⟩

theorem local_section_exists_single (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.local_section O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, homogeneous_form_eval_diophantine_approximation_main_2, non_splitting_chain, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (non_splitting_chain 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := homogeneous_form_eval_diophantine_approximation_main_2 O τ hs (F.p x) hO
  rwa [hτ] at this

theorem product_fiber_succ_construction {F : structure_with_polynomial_data Y 1} {N : ℕ} {h_valuation_subring_7 : Set (lifting_data_valuation_ring_axioms 1)} {τ : lifting_data_valuation_ring_axioms 1 → Y}
    {O : Set (lifting_data_valuation_ring_axioms N)} {σ : lifting_data_valuation_ring_axioms N → Fin N → Y} (h₀ : F.local_section h_valuation_subring_7 τ)
    (h : (omega_tprod F N).local_section O σ) :
    (omega_tprod F (N + 1)).local_section {ξ | (fun _ => ξ 0) ∈ h_valuation_subring_7 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : lifting_data_valuation_ring_axioms (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : lifting_data_valuation_ring_axioms (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : lifting_data_valuation_ring_axioms (N + 1) | (fun _ => ξ 0) ∈ h_valuation_subring_7 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [omega_tprod, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem p_singleton_eta (F : structure_with_polynomial_data Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := singleton_fin_eq_id _

theorem product_map_continuous_on (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) (N : ℕ) :
    ContinuousOn (omega_tprod F N).p (omega_tprod F N).Ω := by
  obtain ⟨hpc, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem product_local_section_exists (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (omega_tprod F N).Ω → ∃ O σ, (omega_tprod F N).local_section O σ ∧
      (omega_tprod F N).p y ∈ O ∧ σ ((omega_tprod F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(omega_tprod F N).Ω] y, σ ((omega_tprod F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨h_valuation_subring_7, τ, h₀, h_exists_14, hτ, h_total_degree_5⟩ := local_section_exists_single l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := product_local_section_exists l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (omega_tprod F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => p_singleton_eta F (y' 0)
    have existence_special_eigenvector : ∀ y' : Fin (N + 1) → Y, Fin.tail ((omega_tprod F (N + 1)).p y') =
      (omega_tprod F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, product_fiber_succ_construction h₀ h, ⟨by rw [hp0]; exact h_exists_14, by rw [existence_special_eigenvector]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, existence_special_eigenvector, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(omega_tprod F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(omega_tprod F (N + 1)).Ω] y)
          (𝓝[(omega_tprod F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually h_total_degree_5, tt.eventually homogeneous_form_eval_diophantine_approximation_main_2] with y' h1 h2
      simp only [hp0, existence_special_eigenvector, h1, h2, Fin.cons_self_tail]

theorem holomorphic_on_product_continuous (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (omega_tprod F N).monodromy_around_circle G) : ContinuousOn G (omega_tprod F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := product_local_section_exists l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((omega_tprod F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (product_map_continuous_on l hF N y hy)
  refine this.congr_of_eventuallyEq (homogeneous_form_eval_diophantine_approximation_main_2.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem analytic_finset_sum {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.monodromy_around_circle (f i)) : U.monodromy_around_circle fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem analytic_on_mul {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {f g : X → ℂ}
    (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) : U.monodromy_around_circle fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem analytic_on_const {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} (c : ℂ) :
    U.monodromy_around_circle fun _ => c := fun _ _ _ => differentiableOn_const c

theorem holomorphic_sub {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {f g : X → ℂ}
    (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) : U.monodromy_around_circle fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem holomorphic_cons_first_var (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (omega_tprod F (N + 1)).monodromy_around_circle G) {y' : Fin N → Y}
    (hy' : y' ∈ (omega_tprod F N).Ω) : F.monodromy_around_circle fun residual_vector => G (Fin.cons residual_vector y') := by
  intro h_valuation_subring_7 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := product_local_section_exists l hF N y' hy'
  have hd := hG _ _ (product_fiber_succ_construction h₀ h)
  let L : lifting_data_valuation_ring_axioms 1 → lifting_data_valuation_ring_axioms (N + 1) := fun ξ => Fin.cons (ξ 0) ((omega_tprod F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, singleton_fin_eq_id]
    exact ⟨hξ, hO⟩
  · simp [L, singleton_fin_eq_id, hσ]

theorem holomorphic_cons_point (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (omega_tprod F (N + 1)).monodromy_around_circle G) {z : Y} (hz : z ∈ F.Ω) :
    (omega_tprod F N).monodromy_around_circle fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨h_valuation_subring_7, τ, h₀, h_exists_14, hτ, -⟩ := local_section_exists_single l hF hz
  have hd := hG _ _ (product_fiber_succ_construction h₀ h)
  let L : lifting_data_valuation_ring_axioms N → lifting_data_valuation_ring_axioms (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, p_singleton_eta]
    exact ⟨h_exists_14, hξ⟩
  · simp [L, p_singleton_eta, hτ]


theorem fiber_finite_product_fiber_local_sections {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) (N : ℕ) (ξ : lifting_data_valuation_ring_axioms N) :
    ((omega_tprod F N).fiber_of_p ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.fiber_of_p (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact mem_fiber_single_iff.2 (mem_product_fiber_iff.1 hy j)

theorem measurable_sum_over_fiber_single (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : lifting_data_valuation_ring_axioms 1 => ∑' x : F.fiber_of_p ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem measurable_sum_over_fiber_multi (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (omega_tprod F N).Ω) :
    Measurable fun ξ : lifting_data_valuation_ring_axioms N => ∑' y : (omega_tprod F N).fiber_of_p ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  set V : Set (lifting_data_valuation_ring_axioms N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with h_eval_5
  have hD : IsOpen {η : lifting_data_valuation_ring_axioms 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : lifting_data_valuation_ring_axioms N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : lifting_data_valuation_ring_axioms N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : lifting_data_valuation_ring_axioms 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [h_eval_5]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : lifting_data_valuation_ring_axioms N => ∑' y : (omega_tprod F N).fiber_of_p ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [h_eval_5, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := mem_product_fiber_iff.1 y.2 j
    rw [← this.2, p_singleton_eta]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : lifting_data_valuation_ring_axioms 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 ball_in_set using hr
    have hs : ∀ j, ∃ σ : Fin F.degree_2 → lifting_data_valuation_ring_axioms 1 → Y,
        (∀ i, F.local_section (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.fiber_of_p η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => ball_in_set j hη
    choose σ hσ hbij using hs
    set t : Set (lifting_data_valuation_ring_axioms N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with t_def
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : lifting_data_valuation_ring_axioms N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [t_def]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have h_nhds_witness_2 : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, h_nhds_witness_2, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.degree_2,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.degree_2,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (omega_tprod F N).fiber_of_p η := by
        intro K
        refine mem_product_fiber_iff.2 fun j => ?_
        exact mem_fiber_single_iff.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.degree_2) → (omega_tprod F N).fiber_of_p η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (mem_fiber_single_iff.2 (mem_product_fiber_iff.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (omega_tprod F N).fiber_of_p η, g y = _
      rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
      rfl
    refine ContinuousOn.congr ?_ fun η hη => heq η hη.2
    refine (continuousOn_finsetSum _ fun K _ => ?_).mono Set.inter_subset_right
    refine hg.comp (continuousOn_pi.2 fun j => ?_) ?_
    · exact (hσ j (K j)).2.1.comp (hcj j).continuousOn (s := t) fun η hη => hη j
    · intro η hη j
      exact ((hσ j (K j)).2.2 _ (hη j)).1
  have : Φ = V.piecewise Φ 0 := by
    funext ξ
    by_cases h : ξ ∈ V
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, hoff ξ h]
  show Measurable Φ
  rw [this]
  exact hon.measurable_piecewise continuousOn_const hV.measurableSet


theorem fiber_sum_cons_decompose (F : structure_with_polynomial_data Y 1) (N : ℕ) (t : ℂ) (ξ : lifting_data_valuation_ring_axioms N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (omega_tprod F (N + 1)).fiber_of_p (Fin.cons t ξ), g y =
      ∑' y' : (omega_tprod F N).fiber_of_p ξ, ∑' residual_vector : F.fiber_of_p (fun _ => t), g (Fin.cons residual_vector y') := by
  let e : F.fiber_of_p (fun _ => t) × (omega_tprod F N).fiber_of_p ξ ≃ (omega_tprod F (N + 1)).fiber_of_p (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, mem_product_fiber_iff.2 fun j => Fin.cases
        (by simpa using mem_fiber_single_iff.1 p.1.2) (fun k => by simpa using mem_product_fiber_iff.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, mem_fiber_single_iff.2 (by simpa using mem_product_fiber_iff.1 y.2 0)⟩,
        ⟨Fin.tail y.1, mem_product_fiber_iff.2 fun k => by simpa [Fin.tail] using mem_product_fiber_iff.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem normalized_schur_complement (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (omega_tprod F (N + 1)).Ω) :
    Measurable (fun ξ : lifting_data_valuation_ring_axioms N => ∑' y' : (omega_tprod F N).fiber_of_p ξ,
      F.top_val fun residual_vector => g (Fin.cons residual_vector y')) ∧
    (omega_tprod F (N + 1)).top_val g =
      ∫⁻ ξ, ∑' y' : (omega_tprod F N).fiber_of_p ξ, F.top_val fun residual_vector => g (Fin.cons residual_vector y') := by
  have hΦ := measurable_sum_over_fiber_multi l hF (N + 1) hg
  set Φ := fun ξ : lifting_data_valuation_ring_axioms (N + 1) => ∑' y : (omega_tprod F (N + 1)).fiber_of_p ξ, g y with mobius_periodicity_diff
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (lifting_data_valuation_ring_axioms N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t index_map_2, e.symm (t, index_map_2) = Fin.cons t index_map_2 := fun t index_map_2 => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have opaque_X_property_from_group_data : ∀ index_map_2, ∫⁻ t, Φ (e.symm (t, index_map_2)) =
      ∑' y' : (omega_tprod F N).fiber_of_p index_map_2, F.top_val fun residual_vector => g (Fin.cons residual_vector y') := by
    intro index_map_2
    have : Countable ((omega_tprod F N).fiber_of_p index_map_2) := (fiber_finite_product_fiber_local_sections hF N index_map_2).countable.to_subtype
    simp_rw [he, mobius_periodicity_diff, fiber_sum_cons_decompose]
    have hmeas : ∀ y' : (omega_tprod F N).fiber_of_p index_map_2,
        Measurable fun ξ : lifting_data_valuation_ring_axioms 1 => ∑' residual_vector : F.fiber_of_p ξ, g (Fin.cons residual_vector y'.1) := by
      intro y'
      have hcons : Continuous fun residual_vector : Y => (Fin.cons residual_vector y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact measurable_sum_over_fiber_single l hF (f := fun residual_vector => g (Fin.cons residual_vector y'.1)) (hg.comp hcons.continuousOn
        fun residual_vector hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (mem_product_fiber_iff.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (omega_tprod F N).fiber_of_p index_map_2) (t : ℂ) =>
      ∑' residual_vector : F.fiber_of_p (fun _ => t), g (Fin.cons residual_vector y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold structure_with_polynomial_data.top_val
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from singleton_fin_eq_id ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, opaque_X_property_from_group_data] using this
  · have h1 : (omega_tprod F (N + 1)).top_val g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext index_map_2
    exact opaque_X_property_from_group_data index_map_2


theorem fiber_integral_zero (F : structure_with_polynomial_data Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (omega_tprod F 0).top_val f = f default := by
  have hs : ∀ ξ : lifting_data_valuation_ring_axioms 0, (omega_tprod F 0).fiber_of_p ξ = univ := fun ξ => by
    ext y; simp [mem_product_fiber_iff]
  unfold structure_with_polynomial_data.top_val
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem fiber_integral_congr {X : Type} {n : ℕ} {U : structure_with_polynomial_data X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.top_val f = U.top_val f' := by
  unfold structure_with_polynomial_data.top_val
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem ofReal_quadratic_form_eq_sum_sq_norm {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem star_mulVec_identity_real_part (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = squared_norm_sum_main_multivariable_approximation c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, squared_norm_sum_main_multivariable_approximation]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem fiber_integral_sq_norm_linear_comb {F : structure_with_polynomial_data Y 1} {h : Fin g → Y → ℂ} (hb : positive_definite_span_condition F h 1) (c : Fin g → ℂ) :
    F.top_val (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation c) := by
  rw [hb.2.2.2 c, star_mulVec_identity_real_part]

theorem continuousOn_sq_norm_complex {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem continuousOn_multilinear_product_sum {F : structure_with_polynomial_data Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (omega_tprod F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem sum_reindexing_lemma {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem transition_sum_vanishes {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (residual_vector : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons residual_vector y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i residual_vector := by
  rw [sum_reindexing_lemma]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem fiber_integral_sq_norm_multilinear (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {h : Fin g → Y → ℂ}
    (hb : positive_definite_span_condition F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (omega_tprod F N).top_val (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation d)
  | 0, d => by
    rw [fiber_integral_zero, ofReal_quadratic_form_eq_sum_sq_norm]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(normalized_schur_complement l hF N (continuousOn_sq_norm_complex (continuousOn_multilinear_product_sum hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with h_c_def_4
    have opaque_X_property_from_group_data : ∀ y' : Fin N → Y,
        F.top_val (fun residual_vector => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons residual_vector y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [transition_sum_vanishes]
      rw [← ofReal_quadratic_form_eq_sum_sq_norm, ← fiber_integral_sq_norm_linear_comb hb]
    simp only [opaque_X_property_from_group_data]
    have hswap : ∀ ξ : lifting_data_valuation_ring_axioms N, ∑' y' : (omega_tprod F N).fiber_of_p ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (omega_tprod F N).fiber_of_p ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      measurable_sum_over_fiber_multi l hF N (continuousOn_sq_norm_complex (continuousOn_multilinear_product_sum hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (omega_tprod F N).fiber_of_p ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation fun I' => d (Fin.cons i I')) := fun i =>
      fiber_integral_sq_norm_multilinear l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => squared_norm_sum_main_multivariable_approximation fun I' => d (Fin.cons i I'))
      fun i _ => by unfold squared_norm_sum_main_multivariable_approximation; positivity]
    congr 1
    unfold squared_norm_sum_main_multivariable_approximation
    rw [sum_reindexing_lemma]


theorem algebraic_independent_cons {F : structure_with_polynomial_data Y 1} {h : Fin g → Y → ℂ} (hb : positive_definite_span_condition F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.top_val (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [fiber_integral_congr (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [structure_with_polynomial_data.top_val]
  rw [fiber_integral_sq_norm_linear_comb hb, ENNReal.ofReal_eq_zero] at h0
  unfold squared_norm_sum_main_multivariable_approximation at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem upper_range_set {F : structure_with_polynomial_data Y 1} {h : Fin g → Y → ℂ} (hb : positive_definite_span_condition F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, h_lin_indep_9, h_deformation, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => h_lin_indep_9 (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => algebraic_independent_cons hb c fun x hx => ?_⟩
  have corollary_Q : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v frame_derivative_formula
    have h1 := hc (e ⟨v, frame_derivative_formula⟩)
    have h2 := hy (e ⟨v, frame_derivative_formula⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, frame_derivative_formula⟩)) = v := h2
    rw [← h2']
    exact h1
  have homogeneous_submodule_as_span : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v frame_derivative_formula
    induction frame_derivative_formula using Submodule.span_induction with
    | mem x hx => exact corollary_Q x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [h_deformation]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact homogeneous_submodule_as_span _ hφ

theorem finite_basis_expansion_product_fiber_local_sections (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) {h : Fin g → Y → ℂ}
    (hb : positive_definite_span_condition F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (omega_tprod F N).monodromy_around_circle G →
    (omega_tprod F N).top_val (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (omega_tprod F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := upper_range_set hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have h_eval_eq_15 : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← h_eval_eq_15, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have h_witness_85 : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have supported_by_k : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (h_witness_85 _ i).symm
    have diff_at_zero_3 : ∀ i, (omega_tprod F N).monodromy_around_circle (c i) := fun i =>
      analytic_finset_sum _ fun m => analytic_on_mul (analytic_on_const _) (holomorphic_cons_point l hF hG (hz m))
    have h_continuous_on_4 : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (omega_tprod F (N + 1)).Ω :=
      continuousOn_sq_norm_complex (holomorphic_on_product_continuous l hF hG)
    obtain ⟨hmeas, schur_complement_nonneg⟩ := normalized_schur_complement l hF N h_continuous_on_4
    rw [schur_complement_nonneg] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have cone_satisfaction : ∀ y' : Fin N → Y, y' ∈ (omega_tprod F N).Ω →
        F.top_val (fun residual_vector => ‖G (Fin.cons residual_vector y')‖ₑ ^ 2) < ⊤ →
        ∀ residual_vector ∈ F.Ω, G (Fin.cons residual_vector y') = ∑ i, c i y' * h i residual_vector := by
      intro y' hy' hfin
      let f : Y → ℂ := fun residual_vector => if residual_vector ∈ F.Ω then G (Fin.cons residual_vector y') else 0
      have hf : f ∈ F.submatrix_adjugate_row 0 := by
        refine ⟨fun O τ hτ => ?_, fun residual_vector hy0 => by simp [f, hy0], ?_⟩
        · refine (holomorphic_cons_first_var l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact fiber_integral_congr fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have complex_sign_to_zmod2 : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, h_eval_eq_15]
      have hcc : (fun i => c i y') = c' := by
        rw [supported_by_k, complex_sign_to_zmod2, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro residual_vector hy0
      have := hc' residual_vector hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have cubic_diophantine_bound_for_helper_fn : ∀ y' ∈ (omega_tprod F N).Ω, ∀ residual_vector ∈ F.Ω, G (Fin.cons residual_vector y') = ∑ i, c i y' * h i residual_vector := by
      intro y' hy' residual_vector hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons residual_vector y') - ∑ i, c i y' * h i residual_vector
      have hD : (omega_tprod F N).monodromy_around_circle D :=
        holomorphic_sub (holomorphic_cons_point l hF hG hy0) (analytic_finset_sum _ fun i => analytic_on_mul (diff_at_zero_3 i) (analytic_on_const _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := product_local_section_exists l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : lifting_data_valuation_ring_axioms N | ∑' y' : (omega_tprod F N).fiber_of_p ξ,
        F.top_val (fun residual_vector => ‖G (Fin.cons residual_vector y')‖ₑ ^ 2) < ⊤} with h_s_def_3
      have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨h_ball_exists, hξ⟩
        have hmem : σ ξ ∈ (omega_tprod F N).fiber_of_p ξ := ⟨(hs.2.2 ξ h_ball_exists).1, (hs.2.2 ξ h_ball_exists).2⟩
        have hfin : F.top_val (fun residual_vector => ‖G (Fin.cons residual_vector (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (omega_tprod F N).fiber_of_p ξ =>
            F.top_val fun residual_vector => ‖G (Fin.cons residual_vector y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, cone_satisfaction (σ ξ) (hs.2.2 ξ h_ball_exists).1 hfin residual_vector hy0]
      have h_second_component_17 : Dense S := Measure.dense_of_ae hae
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (omega_tprod F N).p y' ∈ closure (O ∩ S) := h_second_component_17.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact house_zero_eq_zero_house_function_and_theta_polynomials ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have preservation : ∀ i, (omega_tprod F N).top_val (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (omega_tprod F N).fiber_of_p ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (omega_tprod F N).Ω := fun j => (mem_product_fiber_iff.1 y'.2 j).1
      rw [fiber_integral_congr (f' := fun residual_vector => ‖∑ i, c i y'.1 * h i residual_vector‖ₑ ^ 2)
        fun residual_vector hy0 => by rw [cubic_diophantine_bound_for_helper_fn _ hy' _ hy0], fiber_integral_sq_norm_linear_comb hb, ofReal_quadratic_form_eq_sum_sq_norm]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose one_then_delta iterated_deriv_eq using fun i => finite_basis_expansion_product_fiber_local_sections l hF hb N (c i) (diff_at_zero_3 i) (preservation i)
    refine ⟨fun I => one_then_delta (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (omega_tprod F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, cubic_diophantine_bound_for_helper_fn _ hy' _ (hy 0), transition_sum_vanishes]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterated_deriv_eq i _ hy']
    simp

end product_fiber_local_sections

theorem product_fiber_local_sections : single_object_property := by
  intro l g N Y _ F h hF hb
  exact ⟨product_fiber_local_sections.fiber_integral_sq_norm_multilinear l hF hb N,
    fun G hG hm => product_fiber_local_sections.finite_basis_expansion_product_fiber_local_sections l hF hb N G hG hm⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
