module
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.additive_to_multiplicative_transfer_data

open MvPolynomial Filter Topology

def sum_component_weight (α β : Type) : α ⊕ β → ℕ := Sum.elim (fun _ => 0) fun _ => 1

private lemma weighted_homogeneous_scaling_frame_existence_vanishing_bounds_2 {α β : Type} [Fintype α] [Fintype β] {F : MvPolynomial (α ⊕ β) ℤ}
    {i : ℕ} (hF : IsWeightedHomogeneous (sum_component_weight α β) F i) (x : α → ℂ) (y : β → ℂ) (s : ℂ) :
    aeval (Sum.elim x (s • y)) F = s ^ i * aeval (Sum.elim x y) F := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight (sum_component_weight α β) d = i := hF (mem_support_iff.1 hd)
  have hsum : Finsupp.weight (sum_component_weight α β) d = ∑ b, d (Sum.inr b) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun v n => n • sum_component_weight α β v) (fun _ => zero_smul _ _), Fintype.sum_sum_type]
    simp [sum_component_weight]
  rw [← hw, hsum, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private lemma aeval_continuous_frame_existence_vanishing_bounds {α β : Type} (F : MvPolynomial (α ⊕ β) ℤ) {x : ℝ → α → ℂ}
    {y : ℝ → β → ℂ} {x₀ : α → ℂ} {y₀ : β → ℂ} (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun t => aeval (Sum.elim (x t) (y t)) F) atTop (𝓝 (aeval (Sum.elim x₀ y₀) F)) := by
  have hc : Continuous fun f : α ⊕ β → ℂ => aeval f F := by
    simp only [aeval_def, ← eval_map]
    exact continuous_eval _
  refine (hc.tendsto _).comp (tendsto_pi_nhds.2 fun v => ?_)
  cases v with
  | inl a => exact tendsto_pi_nhds.1 hx a
  | inr b => exact tendsto_pi_nhds.1 hy b

theorem vanishing_weighted_component {α β : Type} [Fintype α] [Fintype β] {P : MvPolynomial (α ⊕ β) ℤ}
    {j : ℕ} (diag_conjugator_low_eigenvalue : ∀ i < j, weightedHomogeneousComponent (sum_component_weight α β) i P = 0) (a : ℝ → α → ℂ)
    (b : ℝ → β → ℂ) (q : ℝ → ℂ) (a₀ : α → ℂ) (b₀ : β → ℂ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto (fun t => (q t)⁻¹ • b t) atTop (𝓝 b₀))
    (hq : Tendsto q atTop (𝓝 0)) (zero_character_bounded_denominator : ∀ᶠ t in atTop, q t ≠ 0)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ᶠ t in atTop, aeval (Sum.elim (a t) (b t)) P = 0) :
    aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (sum_component_weight α β) j P) = 0 := by
  classical
  set c : ℝ → β → ℂ := fun t => (q t)⁻¹ • b t
  set E : ℕ → ℝ → ℂ := fun i t => aeval (Sum.elim (a t) (c t)) (weightedHomogeneousComponent (sum_component_weight α β) i P)
  set s : Finset ℕ := P.support.image (Finsupp.weight (sum_component_weight α β)) ∪ Finset.range (j + 1)
  have h_frobenius_defect_eq : P = ∑ i ∈ s, weightedHomogeneousComponent (sum_component_weight α β) i P := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent (sum_component_weight α β) P]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    by_contra hms
    refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hms ?_)
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨d, hd, hdm⟩)
  have hj : j ∈ s := Finset.mem_union_right _ (Finset.mem_range.2 (Nat.lt_succ_self j))
  set g : ℝ → ℂ := fun t => ∑ i ∈ s, q t ^ (i - j) * E i t
  have hg0 : ∀ᶠ t in atTop, g t = 0 := by
    filter_upwards [zero_character_bounded_denominator, house_zero_eq_zero_house_function_and_theta_polynomials] with t ht hz
    have hb : b t = q t • c t := by simp [c, smul_smul, mul_inv_cancel₀ ht]
    have hsum : q t ^ j * g t = aeval (Sum.elim (a t) (b t)) P := by
      conv_rhs => rw [h_frobenius_defect_eq, hb, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [weighted_homogeneous_scaling_frame_existence_vanishing_bounds_2 (weightedHomogeneousComponent_isWeightedHomogeneous i P)]
      rcases lt_or_ge i j with hij | hij
      · simp [E, diag_conjugator_low_eigenvalue i hij]
      · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
    rw [hz] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ ht)
  have hlim : Tendsto g atTop (𝓝 (∑ i ∈ s, (0 : ℂ) ^ (i - j) *
      aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (sum_component_weight α β) i P))) :=
    tendsto_finsetSum _ fun i _ =>
      (hq.pow _).mul (aeval_continuous_frame_existence_vanishing_bounds _ ha hb)
  have complex_sign_to_zmod2 : (∑ i ∈ s, (0 : ℂ) ^ (i - j) * aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (sum_component_weight α β) i P)) =
      aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (sum_component_weight α β) j P) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · simp [diag_conjugator_low_eigenvalue i h]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
    · exact fun h => absurd hj h
  rw [← complex_sign_to_zmod2]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hg0.mono fun t ht => ht.symm))

end bounded_height_framework.gaussian_theta_transformations.additive_to_multiplicative_transfer_data
