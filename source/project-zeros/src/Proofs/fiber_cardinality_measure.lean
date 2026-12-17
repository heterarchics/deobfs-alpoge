module
public import Proofs.convex_sum_pairing_bounds
public import Proofs.independent_family_props
import Proofs.injective_lift_bijection
import Proofs.equidistribution_convolution
import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.fiber_cardinality_and_measure_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

theorem modular_arithmetic_bound_fiber_cardinality_and_measure_bounds {m g j b : ℕ} (hg : g < m) (hj : j < b / m) : g + m * j < b := by
  have h1 : m * (j + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hj
  have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
  nlinarith

theorem fiber_cardinality_lower_bound_fiber_cardinality_and_measure_bounds {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)]
    (m : ℕ) [NeZero m] (γ : Pl → ZMod m) :
    Fintype.card Γ * ∏ π, (q π / m) ≤
      Fintype.card {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} := by
  classical
  let g : Γ × (∀ π, Fin (q π / m)) →
      {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} :=
    fun x => ⟨(fun π => (((γ π).val + m * (x.2 π : ℕ) : ℕ) : ZMod (q π)), x.1), by
      funext π
      have hlt : (γ π).val + m * (x.2 π : ℕ) < q π := modular_arithmetic_bound_fiber_cardinality_and_measure_bounds (ZMod.val_lt _) (x.2 π).2
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast
      simp [ZMod.natCast_self, ZMod.natCast_zmod_val]⟩
  have hg : Function.Injective g := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (funext fun π => ?_)
    have e := congrArg ZMod.val (congrFun h1 π)
    have hlt := modular_arithmetic_bound_fiber_cardinality_and_measure_bounds (ZMod.val_lt (γ π)) (j π).2
    have hlt' := modular_arithmetic_bound_fiber_cardinality_and_measure_bounds (ZMod.val_lt (γ π)) (j' π).2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at e
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using this

theorem one_minus_product_le_sum {ι : Type} (s : Finset ι) (a b : ι → ℝ) (corollary_Q : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hab : ∀ i ∈ s, 1 - a i ≤ b i) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => corollary_Q i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => corollary_Q i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hbj := hab j (Finset.mem_insert_self j s)
    have h_b1_at_j := hb1 j (Finset.mem_insert_self j s)
    have hc := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr h_b1_at_j)
    nlinarith

theorem outer_measure_monotone_uniform_zmod_outer_measure {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem approximation_by_finite_set {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl]
    [Fintype Γ] [Nonempty Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)] (m : ℕ) [NeZero m] (X : product_finite_type → ∀ π, ZMod (q π))
    (Y : product_finite_type → Γ) (h : uniform_random_variable (shifted_pair X Y)) {τ L : ℝ} (hτ : ∑ π, (m : ℝ) / q π ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hL : Real.log (Fintype.card ((∀ π, ZMod (q π)) × Γ)) ≤ L) :
    ∃ (k : ℕ) (R : product_finite_type → Fin k), Loc R ∧
      dist (kernel_quotient_path_construction W (shifted_pair X Y)) (kernel_quotient_path_construction W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ kernel_quotient_path_construction W R) ≤ 4 * entropy_growth_bound τ L := by
  classical
  let f : (∀ π, ZMod (q π)) × Γ → (∀ π : Pl, ZMod m) := fun a π => (((a.1 π).val : ℕ) : ZMod m)
  have zero_character_bounded_denominator : ∀ π, (0 : ℝ) < q π := fun π => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q π))
  have floor_log_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have integrality_iff_real_cast : ∀ π, (m : ℝ) / q π ≤ 1 / 2 := fun π =>
    ((Finset.single_le_sum (f := fun π => (m : ℝ) / q π) (fun i _ => by positivity) (Finset.mem_univ π)).trans
      hτ).trans hτ2
  have h_ratio_bound_2 : ∀ π, 2 * m ≤ q π := by
    intro π
    have h1 := integrality_iff_real_cast π
    rw [div_le_iff₀ (zero_character_bounded_denominator π)] at h1
    have h2 : (2 * m : ℝ) ≤ q π := by linarith only [h1]
    exact_mod_cast h2
  have log_height_division_bound : ∀ π, 1 ≤ q π / m := fun π =>
    (Nat.le_div_iff_mul_le floor_log_pos).mpr (by have := h_ratio_bound_2 π; omega)
  set k : ℕ := Fintype.card Γ * ∏ π, (q π / m) with hk
  have from_membership : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun π _ => by have := log_height_division_bound π; omega))
  haveI : Nonempty (Fin k) := ⟨⟨0, from_membership⟩⟩
  obtain ⟨ψ, hψ, h_const⟩ := spectral_character_approximation.global_zeta_properties.injective_lift_fiber.fiber_decomposition_injection f k
    (fun γ => by convert fiber_cardinality_lower_bound_fiber_cardinality_and_measure_bounds (Γ := Γ) (q := q) m γ using 1)
  obtain ⟨V, hV, h_has_good_limit_2⟩ := spectral_character_approximation.global_zeta_properties.injective_lift_fiber.lift_random_variable_to_B ψ hψ h
  have hpr := spectral_character_approximation.global_zeta_properties.injective_lift_fiber.prob_outside_range_formula ψ hψ h
  have hb : ∀ π, 1 - (m : ℝ) / q π ≤ (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π := by
    intro π
    have h1 : (q π : ℝ) < m * (((q π / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (q π) floor_log_pos
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (zero_character_bounded_denominator π)]
    linarith only [h1]
  have hb1 : ∀ π, (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π ≤ 1 := fun π =>
    (div_le_one (zero_character_bounded_denominator π)).mpr (by exact_mod_cast Nat.mul_div_le (q π) m)
  have h_ratio_in_oval : (Fintype.card ((∀ π : Pl, ZMod m) × Fin k) : ℝ) / Fintype.card ((∀ π, ZMod (q π)) × Γ) =
      ∏ π, ((m : ℝ) * ((q π / m : ℕ) : ℝ) / q π) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_fin, hk]
    simp only [ZMod.card]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) < ∏ π, (q π : ℝ) := Finset.prod_pos fun π _ => zero_character_bounded_denominator π
    field_simp
  have h_shifted_pair_prob : probability_x (fun ω => shifted_pair X Y ω ∉ Set.range ψ) ≤ τ := by
    rw [hpr, h_ratio_in_oval]
    exact (one_minus_product_le_sum Finset.univ _ _ (fun π _ => by positivity) (fun π _ => hb1 π)
      (fun π _ => hb π)).trans hτ
  obtain ⟨extension_defect, threshold_bound_indexing_construction, hI⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.pair_independence_from_joint hV
  refine ⟨k, Prod.snd ∘ V, threshold_bound_indexing_construction.1, ?_⟩
  have h_aeval_zero_2 : Loc X := Loc.pair_relation_base h.1 (indep_left X Y)
  have moller_column_decomposition : dist (kernel_quotient_path_construction W (shifted_pair X Y)) (kernel_quotient_path_construction W (ψ ∘ V)) ≤ 2 * entropy_growth_bound τ L := by
    refine local_zeta_distance_bound W h.1 (Loc.comp hV.1 ψ) ((outer_measure_monotone_uniform_zmod_outer_measure ?_).trans h_shifted_pair_prob) hτ2 hL
    intro ω kernel_nonzero_2 hmem
    exact kernel_nonzero_2 (h_has_good_limit_2 ω hmem).symm
  have hcM : Fintype.card (∀ π : Pl, ZMod m) ≤ Fintype.card ((∀ π, ZMod (q π)) × Γ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    calc ∏ h_perm : Pl, m ≤ ∏ π, q π := Finset.prod_le_prod fun π _ => by
            have := h_ratio_bound_2 π; omega
      _ ≤ (∏ π, q π) * Fintype.card Γ := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have h_extend_scalars_2 : Real.log (Fintype.card (∀ π : Pl, ZMod m)) ≤ L :=
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcM)).trans hL
  have modular_difference_expression_derivative : dist (kernel_quotient_path_construction W (Prod.fst ∘ V)) (kernel_quotient_path_construction W (fun o π => (((X o π).val : ℕ) : ZMod m))) ≤ 2 * entropy_growth_bound τ L := by
    refine local_zeta_distance_bound W extension_defect.1 (Loc.comp h_aeval_zero_2 fun x π => (((x π).val : ℕ) : ZMod m))
      ((outer_measure_monotone_uniform_zmod_outer_measure ?_).trans h_shifted_pair_prob) hτ2 h_extend_scalars_2
    intro ω kernel_nonzero_2 hmem
    apply kernel_nonzero_2
    have e1 := h_const (V ω)
    rw [h_has_good_limit_2 ω hmem] at e1
    exact e1.symm
  have h_intertwining_cond : kernel_quotient_path_construction W (ψ ∘ V) = kernel_quotient_path_construction W (Prod.fst ∘ V) ⊞₂ kernel_quotient_path_construction W (Prod.snd ∘ V) := by
    rw [W_eq_of_mutual_equiv (W := W) (Z := ψ ∘ V) (Z' := V) (loc_composed_measurable V ψ) (fun ω ω' e => hψ e)]
    exact (indep_pair_map_add_and_orthogonal (W := W) hI).1
  calc dist (kernel_quotient_path_construction W (shifted_pair X Y)) (kernel_quotient_path_construction W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ kernel_quotient_path_construction W (Prod.snd ∘ V))
      ≤ dist (kernel_quotient_path_construction W (shifted_pair X Y)) (kernel_quotient_path_construction W (ψ ∘ V)) +
          dist (kernel_quotient_path_construction W (ψ ∘ V)) (kernel_quotient_path_construction W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ kernel_quotient_path_construction W (Prod.snd ∘ V)) :=
        dist_triangle _ _ _
    _ ≤ 2 * entropy_growth_bound τ L + (2 * entropy_growth_bound τ L + 0) := by
        refine add_le_add moller_column_decomposition ?_
        rw [h_intertwining_cond]
        refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add modular_difference_expression_derivative ?_)
        rw [dist_self]
    _ = 4 * entropy_growth_bound τ L := by ring

end spectral_character_approximation.global_zeta_properties.fiber_cardinality_and_measure_bounds
