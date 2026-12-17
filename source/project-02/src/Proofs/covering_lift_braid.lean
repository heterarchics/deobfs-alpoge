import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

variable {P B G : Type} [TopologicalSpace P] [Group G] {K : B → B → G}

private lemma cocycle_condition_root_continuation_monodromy.lift_right_mul_const {x : P → B} {f : P → G} (hf : cocycle_condition_root_continuation_monodromy K x f) (c : G) :
    cocycle_condition_root_continuation_monodromy K x (fun p => f p * c) := fun p =>
  (hf p).mono fun p' hp' => by simp only [hp', mul_assoc]

private lemma cocycle_condition_root_continuation_monodromy.comp {Q : Type} [TopologicalSpace Q] {x : P → B} {f : P → G}
    (hf : cocycle_condition_root_continuation_monodromy K x f) {φ : Q → P} (hφ : Continuous φ) : cocycle_condition_root_continuation_monodromy K (x ∘ φ) (f ∘ φ) :=
  fun q => hφ.continuousAt.eventually (hf (φ q))

private lemma cocycle_condition_root_continuation_monodromy.lift_unique_preconnected [PreconnectedSpace P] {x : P → B} {f f' : P → G}
    (hf : cocycle_condition_root_continuation_monodromy K x f) (hf' : cocycle_condition_root_continuation_monodromy K x f') {p₀ : P} (h₀ : f p₀ = f' p₀) : f = f' := by
  have hopen : IsOpen {p | f p = f' p} := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2, hp]
  have hclosed : IsOpen {p | f p = f' p}ᶜ := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_compl_iff, mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2]
      exact fun h' => hp (mul_left_cancel h')
  have huniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hclosed, hopen⟩ ⟨p₀, h₀⟩
  funext p
  have hp : p ∈ {p | f p = f' p} := huniv ▸ mem_univ p
  exact hp

private lemma cocycle_condition_root_continuation_monodromy.lift_exists_simply_connected [TopologicalSpace B] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (hcov : covering_map_from_cocycle) (hK : cone_ring_condition K) {x : P → B} (hx : Continuous x) (p₀ : P) :
    ∃ f : P → G, cocycle_condition_root_continuation_monodromy K x f ∧ f p₀ = 1 := by
  obtain ⟨t, block_to_move_alt, hnhds⟩ := hcov B G G K hK
  let := t
  obtain ⟨F, ⟨hF₀, h_nonzero_16⟩, -⟩ := block_to_move_alt.existsUnique_continuousMap_lifts ⟨x, hx⟩ p₀ (x p₀, 1) rfl
  have hfst : ∀ p, (F p).1 = x p := fun p => congrFun h_nonzero_16 p
  refine ⟨fun p => (F p).2, fun p => ?_, by simp [hF₀]⟩
  have h : Tendsto F (𝓝 p) (map (fun x' => (x', K (F p).1 x' • (F p).2)) (𝓝 (F p).1)) := by
    rw [← hnhds]
    exact F.continuous.continuousAt
  filter_upwards [h range_mem_map] with p' hp'
  obtain ⟨x', hx'⟩ := hp'
  have h1 : x' = x p' := by rw [← hfst p', ← hx']
  have h2 : (F p').2 = K (F p).1 x' • (F p).2 := by rw [← hx']
  rw [h2, h1, hfst p, smul_eq_mul]

private lemma monodromy_around_circle.unique_2 {x : ℝ → B} {g g' : G} (h : monodromy_around_circle K x g) (h' : monodromy_around_circle K x g') : g = g' := by
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, rfl⟩ := h
  obtain ⟨f', hf', h_equiv_eq, rfl⟩ := h'
  rw [hf.lift_unique_preconnected hf' (p₀ := 0) (rational_in_zmultiples_implies_zero.trans h_equiv_eq.symm)]

private lemma cocycle_condition_root_continuation_monodromy.lift_periodic_add {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi)) {f : ℝ → G}
    (hf : cocycle_condition_root_continuation_monodromy K x f) (rational_in_zmultiples_implies_zero : f 0 = 1) (θ : ℝ) :
    f (θ + 2 * Real.pi) = f θ * f (2 * Real.pi) := by
  have h := hf.comp (continuous_add_const (2 * Real.pi))
  rw [show (x ∘ fun θ => θ + 2 * Real.pi) = x from funext hx] at h
  have := h.lift_unique_preconnected (hf.lift_right_mul_const (f (2 * Real.pi))) (p₀ := 0) (by simp [rational_in_zmultiples_implies_zero])
  exact congrFun this θ

private lemma cocycle_condition_root_continuation_monodromy.lift_periodic_integer {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi))
    {f : ℝ → G} (hf : cocycle_condition_root_continuation_monodromy K x f) (rational_in_zmultiples_implies_zero : f 0 = 1) (n : ℤ) :
    f (n * (2 * Real.pi)) = f (2 * Real.pi) ^ n := by
  refine Int.induction_on n (by simp [rational_in_zmultiples_implies_zero]) (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hf.lift_periodic_add hx rational_in_zmultiples_implies_zero, ih, zpow_add_one]
  · have h := hf.lift_periodic_add hx rational_in_zmultiples_implies_zero (((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

theorem main_conclusion_braid_group_monodromy : covering_map_to_braid_monodromy_implication := by
  intro hcov B G _ _ K hK
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := cocycle_condition_root_continuation_monodromy.lift_exists_simply_connected hcov hK hx (0 : ℝ)
    exact ⟨f (2 * Real.pi), ⟨f, hf, rational_in_zmultiples_implies_zero, rfl⟩, fun g' h' => h'.unique_2 ⟨f, hf, rational_in_zmultiples_implies_zero, rfl⟩⟩
  · rintro g hper ⟨f, hf, rational_in_zmultiples_implies_zero, rfl⟩ n
    exact ⟨fun θ => f (n * θ), hf.comp (continuous_const_mul _), by simp [rational_in_zmultiples_implies_zero],
      hf.lift_periodic_integer hper rational_in_zmultiples_implies_zero n⟩
  · rintro x g g' hx hp1 hp2 ⟨f1, hf1, h_eq_rep, rfl⟩ ⟨f2, hf2, h_hessian_eq, rfl⟩
    obtain ⟨φ, hφ, phi_bound⟩ := cocycle_condition_root_continuation_monodromy.lift_exists_simply_connected hcov hK hx ((0, 0) : ℝ × ℝ)
    have r1 : φ (2 * Real.pi, 0) = f1 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_id.prodMk continuous_const : Continuous fun θ : ℝ => (θ, (0 : ℝ)))).lift_unique_preconnected
        hf1 (p₀ := 0) (by simp [phi_bound, h_eq_rep])) _
    have r2 : φ (0, 2 * Real.pi) = f2 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_const.prodMk continuous_id : Continuous fun θ : ℝ => ((0 : ℝ), θ))).lift_unique_preconnected
        hf2 (p₀ := 0) (by simp [phi_bound, h_hessian_eq])) _
    have shift : ∀ c : ℝ × ℝ, Function.Periodic x c → ∀ q, φ (q + c) = φ q * φ c := by
      intro c hc q
      have h := hφ.comp (continuous_add_const c)
      rw [show (x ∘ fun q => q + c) = x from funext hc] at h
      exact congrFun (h.lift_unique_preconnected (hφ.lift_right_mul_const (φ c)) (p₀ := 0) (by simp; exact phi_bound)) q
    have d1 : φ (2 * Real.pi, 2 * Real.pi) = f2 (2 * Real.pi) * f1 (2 * Real.pi) := by
      have := shift _ hp1 (0, 2 * Real.pi)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    have d2 : φ (2 * Real.pi, 2 * Real.pi) = f1 (2 * Real.pi) * f2 (2 * Real.pi) := by
      have := shift _ hp2 (2 * Real.pi, 0)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    refine ⟨d2.symm.trans d1, fun θ => φ (θ, θ),
      hφ.comp (continuous_id.prodMk continuous_id : Continuous fun θ : ℝ => (θ, θ)), ?_, d1⟩
    exact phi_bound

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
