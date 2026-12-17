import Proofs.vanishing_order_bump_functions

noncomputable section

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core.core_approximation_spaces.core_approximation_vanishing_order

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {x : X} {D : ℕ}

def core_approx_def (U : structure_with_polynomial_data X n) (x : X) (D : ℕ) (f : X → ℂ) (q : MvPolynomial (Fin n) ℂ) : Prop :=
  U.integral_element_at_point (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x D

theorem vanishing_add {f g : X → ℂ} (hf : U.integral_element_at_point f x D) (hg : U.integral_element_at_point g x D) :
    U.integral_element_at_point (fun z => f z + g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem core_approx_sub {f g : X → ℂ} (hf : U.integral_element_at_point f x D) (hg : U.integral_element_at_point g x D) :
    U.integral_element_at_point (fun z => f z - g z) x D := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, (h₁.and h₂).mono fun z hz => ?_⟩
  calc ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C₁ * ‖U.p z - U.p x‖ ^ D + C₂ * ‖U.p z - U.p x‖ ^ D := add_le_add hz.1 hz.2
    _ = (C₁ + C₂) * ‖U.p z - U.p x‖ ^ D := by ring

theorem vanishing_order_congr {f g : X → ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z) (hf : U.integral_element_at_point f x D) :
    U.integral_element_at_point g x D := by
  obtain ⟨C, h⟩ := hf
  refine ⟨C, (h.and self_mem_nhdsWithin).mono fun z hz => ?_⟩
  rw [← hfg z hz.2]
  exact hz.1

theorem vanishing_order_mul_continuous_core_approximation_vanishing_order {f g : X → ℂ} (hg : ContinuousWithinAt g U.Ω x) (hf : U.integral_element_at_point f x D) :
    U.integral_element_at_point (fun z => g z * f z) x D := by
  obtain ⟨C, h⟩ := hf
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ < ‖g x‖ + 1 := hg.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨(‖g x‖ + 1) * C, (h.and hb).mono fun z hz => ?_⟩
  have h0 : 0 ≤ C * ‖U.p z - U.p x‖ ^ D := (norm_nonneg _).trans hz.1
  calc ‖g z * f z‖ = ‖g z‖ * ‖f z‖ := norm_mul _ _
    _ ≤ (‖g x‖ + 1) * (C * ‖U.p z - U.p x‖ ^ D) :=
        mul_le_mul hz.2.le hz.1 (norm_nonneg _) (by positivity)
    _ = (‖g x‖ + 1) * C * ‖U.p z - U.p x‖ ^ D := by ring

theorem vanishing_order_decrease_core_approximation_vanishing_order (hp : ContinuousWithinAt U.p U.Ω x) {f : X → ℂ} {d : ℕ} (h_finrank_pos : d ≤ D)
    (hf : U.integral_element_at_point f x D) : U.integral_element_at_point f x d := by
  obtain ⟨C, h⟩ := hf
  have hq : ContinuousWithinAt (fun z => U.p z - U.p x) U.Ω x := hp.sub continuousWithinAt_const
  have hb : ∀ᶠ z in 𝓝[U.Ω] x, ‖U.p z - U.p x‖ < 1 := by
    have := hq.norm.eventually (gt_mem_nhds (show ‖U.p x - U.p x‖ < 1 by simp))
    exact this
  refine ⟨max C 0, (h.and hb).mono fun z hz => ?_⟩
  calc ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ D := hz.1
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ‖U.p z - U.p x‖ ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz.2.le h_finrank_pos) (le_max_right _ _)

theorem eval_mv_poly_continuous_within (hp : ContinuousWithinAt U.p U.Ω x) (q : MvPolynomial (Fin n) ℂ) :
    ContinuousWithinAt (fun z => MvPolynomial.eval (U.p z - U.p x) q) U.Ω x := by
  exact (MvPolynomial.continuous_eval q).continuousAt.comp_continuousWithinAt (hp.sub continuousWithinAt_const)

theorem product_powers_continuous_within {r : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (β : Fin r → ℕ) : ContinuousWithinAt (fun z => ∏ i, g i z ^ β i) U.Ω x := by
  exact tendsto_finsetProd _ fun i _ => (hg i).pow (β i)

theorem eval_mv_poly_vanishing_order (q : MvPolynomial (Fin n) ℂ) :
    core_approx_def U x D (fun z => MvPolynomial.eval (U.p z - U.p x) q) q := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem vanishing_order_mv_congr {f g : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (hfg : ∀ z ∈ U.Ω, f z = g z)
    (h : core_approx_def U x D f q) : core_approx_def U x D g q := by
  exact vanishing_order_congr (fun z hz => by simp only [hfg z hz]) h

theorem vanishing_order_zero : core_approx_def U x D (fun _ => 0) 0 := by
  exact ⟨0, Eventually.of_forall fun z => by simp⟩

theorem vanishing_order_mv_add {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ} (hf : core_approx_def U x D f q)
    (hg : core_approx_def U x D g r) : core_approx_def U x D (fun z => f z + g z) (q + r) := by
  refine vanishing_order_congr (fun z _ => ?_) (vanishing_add hf hg)
  simp only [map_add]
  ring

theorem vanishing_order_mv_smul (a : ℂ) {f : X → ℂ} {q : MvPolynomial (Fin n) ℂ} (h : core_approx_def U x D f q) :
    core_approx_def U x D (fun z => a * f z) (a • q) := by
  refine vanishing_order_congr (fun z _ => ?_) (vanishing_order_mul_continuous_core_approximation_vanishing_order (g := fun _ => a) continuousWithinAt_const h)
  simp only [MvPolynomial.smul_eval]
  ring

theorem vanishing_order_mv_finset_sum {ι : Type} (s : Finset ι) {f : ι → X → ℂ} {q : ι → MvPolynomial (Fin n) ℂ}
    (h : ∀ i ∈ s, core_approx_def U x D (f i) (q i)) : core_approx_def U x D (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (vanishing_order_zero : core_approx_def U x D (fun _ => 0) 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact vanishing_order_mv_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem vanishing_order_mv_mul (hp : ContinuousWithinAt U.p U.Ω x) {f g : X → ℂ} {q r : MvPolynomial (Fin n) ℂ}
    (hg : ContinuousWithinAt g U.Ω x) (hf : core_approx_def U x D f q) (hgr : core_approx_def U x D g r) :
    core_approx_def U x D (fun z => f z * g z) (q * r) := by
  have h₁ := vanishing_order_mul_continuous_core_approximation_vanishing_order hg hf
  have h₂ := vanishing_order_mul_continuous_core_approximation_vanishing_order (eval_mv_poly_continuous_within hp q) hgr
  refine vanishing_order_congr (fun z _ => ?_) (vanishing_add h₁ h₂)
  simp only [map_mul]
  ring

theorem vanishing_order_mv_product_powers (hp : ContinuousWithinAt U.p U.Ω x) {r : ℕ} {g : Fin r → X → ℂ}
    {G : Fin r → MvPolynomial (Fin n) ℂ} (hg : ∀ i, ContinuousWithinAt (g i) U.Ω x)
    (hG : ∀ i, core_approx_def U x D (g i) (G i)) (β : Fin r → ℕ) :
    core_approx_def U x D (fun z => ∏ i, g i z ^ β i) (∏ i, G i ^ β i) := by
  classical
  have house_pow_le_pow_house : ∀ i (k : ℕ), core_approx_def U x D (fun z => g i z ^ k) (G i ^ k) := by
    intro i k
    induction k with
    | zero => simpa using eval_mv_poly_vanishing_order (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
    | succ k ih =>
      simpa only [pow_succ] using vanishing_order_mv_mul hp (hg i) ih (hG i)
  suffices ∀ s : Finset (Fin r), core_approx_def U x D (fun z => ∏ i ∈ s, g i z ^ β i) (∏ i ∈ s, G i ^ β i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using eval_mv_poly_vanishing_order (U := U) (x := x) (D := D) (1 : MvPolynomial (Fin n) ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact vanishing_order_mv_mul hp (tendsto_finsetProd _ fun i _ => (hg i).pow (β i)) (house_pow_le_pow_house a (β a)) ih

end bounded_height_framework.height_bound_conjectures_2.Core.core_approximation_spaces.core_approximation_vanishing_order
