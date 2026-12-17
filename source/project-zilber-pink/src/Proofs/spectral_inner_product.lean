module

public import Proofs.approximation_limit_structure_2
public import Proofs.orthogonality_inner_product

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

def approximate_function (p : ℕ) (t x : ℝ) : ℝ := if x ≤ t then p else 1
theorem measure_property_holds {n : Measure ℝ} [IsFiniteMeasure n] (t : ℝ) : good_sequence_properties n (approximate_function p t) :=
  good_sequence_properties.bounded_lp2_nonneg_algebraic_closure (Measurable.ite measurableSet_Iic measurable_const measurable_const) p
    (.of_forall fun x => by unfold approximate_function; split_ifs <;> simp [(Fact.out : p.Prime).one_le])

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
structure Spec (X : full_equivalence_data a) (lo : ℝ) where
  n : Measure ℝ
  [fin : IsFiniteMeasure n]
  supp : ∀ᵐ x ∂n, x ∈ Icc lo (p * lo)
  J : Integral a n
  base : ∀ {φ}, good_sequence_properties n φ → all_four_evals_vanish (J.I φ) X
  lift_to_non_T_sigma : (J.I fun _ => 1).is_extremal_condition
  lower : ∀ t ≤ p * lo, Le (t.toNNReal • X) (J.I (approximate_function p t))
  upper : ∀ t, lo ≤ t → Le (J.I (approximate_function p t)) ((p * t).toNNReal • X)

theorem approximation_data_structure_inner_product_convergence.spec_nonempty_dense [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {X P₀ : full_equivalence_data a} {lo : ℝ} {D : Set ℝ}
    (R₀ : approximation_data_structure_inner_product_convergence X P₀ lo D) (hD : Dense D) (hP : P₀.is_extremal_condition) : Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.exists_continuous_E_under_dense hD
  let G : StieltjesFunction ℝ :=
    ⟨fun t => f_zero_distance (R.E t) (R.E t), fun s t h => R.E_monotone_in_D trivial trivial h, hR⟩
  have h0 : Tendsto G atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have hG : ∀ t, p * lo ≤ t → G t = f_zero_distance P₀ P₀ := fun t h =>
    inner_eqv_invariant (R.top t trivial h) (R.top t trivial h)
  have h1 : Tendsto G atTop (𝓝 (f_zero_distance P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun t h => (hG t h).symm)
  have := G.isFiniteMeasure h0 h1
  obtain ⟨J, left_kernel_of_one_minus_eps, hW⟩ := integral_diagonal_preservation (n := G.measure) R.E
    (fun s t => R.compat s trivial t trivial)
    (fun s t h => R.mono s trivial t trivial h) fun s t h => by
      rw [R.multidim_character_sum s trivial t trivial h, measureReal_def, G.measure_Iic h0, sub_zero]
      exact (ENNReal.toReal_ofReal (inner_product_nonnegativity_inner_product_convergence _)).symm
  have hlo : G.measure (Iio lo) = 0 := by
    rw [G.measure_Iio h0, leftLim_eq_of_tendsto
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t h =>
        (R.bot t trivial h).symm))]
    simp
  have hhi : G.measure (Ioi (p * lo)) = 0 := by rw [G.measure_Ioi h1, hG _ le_rfl]; simp
  have hs : ∀ᵐ x ∂G.measure, x ∈ Icc lo (p * lo) := ae_iff.2 <| measure_mono_null
    (fun x hx => by by_contra h; simp at h; exact hx ⟨h.1, h.2⟩) (measure_union_null hlo hhi)
  have hA : good_sequence_properties G.measure fun _ => (1 : ℝ) := good_sequence_properties.const zero_le_one
  have hI : ∀ t, good_sequence_properties G.measure ((Iic t).indicator 1) := fun t => hA.pred_dom_indicator measurableSet_Iic
  have h1P : Eqv (J.I fun _ => 1) P₀ := equiv_trans_inner_product_convergence (J.box_eqv (hI (p * lo)) hA
    (hs.mono fun x hx => by simp [hx.2]))
    (equiv_trans_inner_product_convergence (left_kernel_of_one_minus_eps (p * lo)) (R.top _ trivial le_rfl))
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le)]; simp
  have hQ : ∀ t, Eqv (J.I (approximate_function p t)) (R.Q t) := fun t => by
    have hs := J.integral_additivity_integral_properties hA ((hI t).smul ((p : ℝ≥0) - 1)) (measure_property_holds (p := p) t)
      (.of_forall fun x => by
      by_cases hx : x ≤ t <;> simp [approximate_function, hx, hc])
    exact between_unique_eqv (respects_eqv hs h1P (equiv_trans_inner_product_convergence (J.equivariant_smul_preserves_equivariance _ (hI t) ((hI t).smul _)
      (.of_forall fun _ => rfl)) (equivariant_smul_preserves_equivariance (left_kernel_of_one_minus_eps t) _)) (eqv_is_reflexive _)) (R.sum t trivial)
  have le_transitivity : ∀ {A B C : full_equivalence_data a}, Le A B → Eqv B C → Le A C := fun ⟨D, h⟩ e =>
    ⟨D, respects_eqv h (eqv_is_reflexive _) (eqv_is_reflexive _) e⟩
  have le_trans_eqv : ∀ {A B C : full_equivalence_data a}, Le B A → Eqv B C → Le C A := fun ⟨D, h⟩ e =>
    ⟨D, respects_eqv h e (eqv_is_reflexive _) (eqv_is_reflexive _)⟩
  exact ⟨{ n := G.measure, supp := hs, J := J
           base := fun hφ => hW X (fun t => R.base t trivial) _ hφ
           lift_to_non_T_sigma := hP.congr hM (equiv_symm_inner_product_convergence h1P)
           lower := fun t ht => le_transitivity (by simpa only [min_eq_left ht] using R.lower t trivial)
             (equiv_symm_inner_product_convergence (hQ t))
           upper := fun t ht => le_trans_eqv (R.upper t trivial ht) (equiv_symm_inner_product_convergence (hQ t)) }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
