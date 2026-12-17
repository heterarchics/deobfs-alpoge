import Proofs.residue_submodule_rank

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.residue_field_linear_algebra
open valuation_derivation_degree.V Module IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

abbrev fiber_type_abbrev (c : tangent_data W f) : Type := (V : ↥(relevant_valuations_set W f)) → ↥(bounded_element_submodule (c.E V.1))

theorem exists_pair_from_base {V : lifted_valuation L W} (b : tower_solution L W) (e : b.1 = V) : ∃ P, b = ⟨V, P⟩ := by
  subst e
  exact ⟨b.2, rfl⟩

theorem entry_le_one (c : tangent_data W f) {b : tower_solution L W} (hb : b.1 ∈ relevant_valuations_set W f) {z : b.1.residue_field_of_lift}
    (hz : z ∈ bounded_element_submodule (c.E b.1)) : b.2.1 (z / b.1.subgroup_map (c.t (b.center_subring f))) ≤ 1 := by
  have t0 : b.1.subgroup_map (c.t (b.center_subring f)) ≠ 0 := b.1.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit b hb)
  have hz' : b.2.1 z ≤ WithZero.exp (c.E b.1 b.2) := mem_bounded_iff_valuation_bound.1 hz b.2
  rw [c.closed b hb, place_type_measure_minkowski_constructions.to_fin_conversion, neg_neg, WithZero.exp_log ((map_ne_zero _).2 t0)] at hz'
  rw [map_div₀]
  exact div_le_one_of_le₀ hz' zero_le

theorem map_zero_index_is_bot {V : lifted_valuation L W} (P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift) : P.ev 0 = 0 := P.valuation_residue_unique (by simp)

variable [IsAlgClosed (ResidueField W)] [∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift]

theorem evaluation_ratio_scalar {V : lifted_valuation L W} (P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift) {z : V.residue_field_of_lift} (hz : P.1 z ≤ 1)
    (a : ResidueField W) : P.ev (algebraMap _ _ a * z) = a * P.ev z := by
  rw [P.val_X_multiplicative (valuation_unit_bound_valuation_derivation_degree P a) hz, P.valuation_residue_unique (a := a) (by simp)]

theorem ev_add_div (c : tangent_data W f) {b : tower_solution L W} (hb : b.1 ∈ relevant_valuations_set W f) (z z' : ↥(bounded_element_submodule (c.E b.1))) :
    b.2.ev (((z + z' : ↥(bounded_element_submodule (c.E b.1))) : b.1.residue_field_of_lift) / b.1.subgroup_map (c.t (b.center_subring f))) =
      b.2.ev ((z : b.1.residue_field_of_lift) / b.1.subgroup_map (c.t (b.center_subring f))) + b.2.ev ((z' : b.1.residue_field_of_lift) / b.1.subgroup_map (c.t (b.center_subring f))) := by
  rw [Submodule.coe_add, add_div]
  exact b.2.ev_add_tree_pullback_submodule (entry_le_one c hb z.2) (entry_le_one c hb z'.2)

theorem ev_smul_div (c : tangent_data W f) {b : tower_solution L W} (hb : b.1 ∈ relevant_valuations_set W f) (a : ResidueField W)
    (z : ↥(bounded_element_submodule (c.E b.1))) : b.2.ev (((a • z : ↥(bounded_element_submodule (c.E b.1))) : b.1.residue_field_of_lift) / b.1.subgroup_map (c.t (b.center_subring f))) =
      a * b.2.ev ((z : b.1.residue_field_of_lift) / b.1.subgroup_map (c.t (b.center_subring f))) := by
  rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc]
  exact evaluation_ratio_scalar _ (entry_le_one c hb z.2) a

def residue_eval_linear_map (c : tangent_data W f) {b : tower_solution L W} (hb : b.1 ∈ relevant_valuations_set W f) :
    ↥(bounded_element_submodule (c.E b.1)) →ₗ[ResidueField W] ResidueField W where
  toFun z := b.2.ev ((z : b.1.residue_field_of_lift) / b.1.subgroup_map (c.t (b.center_subring f)))
  map_add' z z' := ev_add_div c hb z z'
  map_smul' a z := ev_smul_div c hb a z

def pi_residue_eval_linear_map (c : tangent_data W f) (N : Finset (tower_solution L W)) (hN : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f) :
    fiber_type_abbrev c →ₗ[ResidueField W] (↥N → ResidueField W) :=
  LinearMap.pi fun b : ↥N => (residue_eval_linear_map c (hN _ b.2)).comp (LinearMap.proj (⟨b.1.1, hN _ b.2⟩ : ↥(relevant_valuations_set W f)))

theorem pi_residue_eval_apply (c : tangent_data W f) (N : Finset (tower_solution L W)) (hN : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f) (y : fiber_type_abbrev c)
    (b : ↥N) : pi_residue_eval_linear_map c N hN y b = b.1.2.ev ((y ⟨b.1.1, hN _ b.2⟩ : b.1.1.residue_field_of_lift) / b.1.1.subgroup_map (c.t (b.1.center_subring f))) :=
  rfl

variable [CharZero (ResidueField W)]

theorem ae_indicator_one_eq_one (left_kernel_of_one_minus_eps : combinatorial_structure_probabilistic_independence_bounds_2) (c : tangent_data W f) (N : Finset (tower_solution L W)) (hN : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f)
    (V : lifted_valuation L W) (hV : V ∈ relevant_valuations_set W f)
    (hd : 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (frame_derivative_formula : ∀ b : ↥N, b.1.1 ≠ V → v b = 0) :
    v ∈ LinearMap.range (pi_residue_eval_linear_map c N hN) := by
  let cross_sum_definition : Finset (place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift) := N.preimage (fun P => (⟨V, P⟩ : tower_solution L W))
    (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have strong_approximation : ∀ P, P ∈ cross_sum_definition ↔ (⟨V, P⟩ : tower_solution L W) ∈ N := fun P => Finset.mem_preimage
  let a : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift → ResidueField W := fun P =>
    if hP : P ∈ cross_sum_definition then v ⟨⟨V, P⟩, (strong_approximation P).1 hP⟩ else 0
  let tt : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift → V.residue_field_of_lift := fun P => V.subgroup_map (c.t (tower_solution.center_subring ⟨V, P⟩ f))
  let α : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift → V.residue_field_of_lift := fun P => if P ∈ cross_sum_definition then algebraMap _ _ (a P) * tt P else 0
  let E' : valuation_finsupp_type (ResidueField W) V.residue_field_of_lift := c.E V - ∑ P ∈ cross_sum_definition, scaled_y0 P
  have existence_special_eigenvector : ∀ P ∈ cross_sum_definition, c.E V P - 1 ≥ E' P := by
    intro P hP
    have : (scaled_y0 P) P ≤ (∑ P' ∈ cross_sum_definition, scaled_y0 P') P := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun P' => (scaled_y0 P') P)
        (fun P' _ => Finsupp.single_nonneg.2 zero_le_one P) hP
    rw [Finsupp.single_eq_same] at this
    simp only [E', Finsupp.sub_apply]
    omega
  have h_subfield_gen : E' ≤ c.E V := sub_le_self _ (Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one)
  have hcard : cross_sum_definition.card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : tower_solution L W))
      (fun P hP => Finset.mem_filter.2 ⟨(strong_approximation P).1 hP, rfl⟩) (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have total_coeff_degree : 2 * (genus_2 (ResidueField W) V.residue_field_of_lift : ℤ) - 1 ≤ E'.degree := by
    simp only [E', map_sub, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : V.g = genus_2 (ResidueField W) V.residue_field_of_lift := rfl
    omega
  have height_of_finite_family_nonneg : ∀ P, tt P ≠ 0 := fun P => V.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit ⟨V, P⟩ hV)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ P, c.E V P = -P.to_fin_conversion (tt P) := fun P => c.closed ⟨V, P⟩ hV
  have hα : α ∈ bounded_functional_submodule (c.E V) := by
    intro P
    by_cases hP : P ∈ cross_sum_definition
    · simp only [α, hP, ite_true]
      rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat P, place_type_measure_minkowski_constructions.to_fin_conversion, neg_neg, WithZero.exp_log ((map_ne_zero _).2 (height_of_finite_family_nonneg P)), map_mul]
      exact mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)
    · simp only [α, hP, ite_false, map_zero]
      exact zero_le
  obtain ⟨x, hx, hxE⟩ := (left_kernel_of_one_minus_eps (ResidueField W) V.residue_field_of_lift).2 (c.E V) E' h_subfield_gen total_coeff_degree α hα
  refine ⟨Pi.single ⟨V, hV⟩ ⟨x, hx⟩, funext ?_⟩
  rintro ⟨index_three, hb⟩
  rw [pi_residue_eval_apply]
  by_cases e : index_three.1 = V
  · obtain ⟨P, rfl⟩ := exists_pair_from_base index_three e
    have hP : P ∈ cross_sum_definition := (strong_approximation P).2 hb
    change P.ev (((Pi.single (M := fun V : ↥(relevant_valuations_set W f) => ↥(bounded_element_submodule (c.E V.1))) ⟨V, hV⟩ ⟨x, hx⟩ ⟨V, hV⟩ :
      ↥(bounded_element_submodule (c.E V))) : V.residue_field_of_lift) / tt P) = v ⟨⟨V, P⟩, hb⟩
    rw [Pi.single_eq_same]
    change P.ev (x / tt P) = v ⟨⟨V, P⟩, hb⟩
    have hva : a P = v ⟨⟨V, P⟩, hb⟩ := dite_eq_left hP
    rw [← hva]
    apply place_type_measure_minkowski_constructions.valuation_residue_unique
    have h1 : P.1 (α P - x) ≤ WithZero.exp (E' P) := hxE P
    simp only [α, hP, ite_true] at h1
    set z := algebraMap (ResidueField W) V.residue_field_of_lift (a P) * tt P - x with hz
    have e2 : x / tt P - algebraMap (ResidueField W) V.residue_field_of_lift (a P) = -(z / tt P) := by
      rw [hz]
      field_simp [height_of_finite_family_nonneg P]
      ring
    rw [e2, Valuation.map_neg]
    by_cases z0 : z = 0
    · rw [z0, zero_div, map_zero]
      exact zero_lt_one
    · rw [P.v_factors_through_W z0, WithZero.exp_le_exp] at h1
      have h2 := existence_special_eigenvector P hP
      rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat P] at h2
      rw [← place_type_measure_minkowski_constructions.valuation_of_over_prime_positive _ (div_ne_zero z0 (height_of_finite_family_nonneg P)), div_eq_mul_inv, place_type_measure_minkowski_constructions.height_one_valuation_mul _ z0 (inv_ne_zero (height_of_finite_family_nonneg P)),
        ← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_int_pow_scales]
      linarith
  · rw [frame_derivative_formula ⟨index_three, hb⟩ e, Pi.single_eq_of_ne (fun h => e (congrArg Subtype.val h))]
    simp only [ZeroMemClass.coe_zero, zero_div]
    exact map_zero_index_is_bot _

theorem ev_range_eq_image (left_kernel_of_one_minus_eps : combinatorial_structure_probabilistic_independence_bounds_2) (c : tangent_data W f) (N : Finset (tower_solution L W)) (hN : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f)
    [Fintype ↥(relevant_valuations_set W f)] (G : Set (lifted_valuation L W))
    (hG : ∀ V ∈ relevant_valuations_set W f, V ∈ G → 2 * V.g - 1 + ((N.filter fun b => b.1 = V).card : ℤ) ≤ (c.E V).degree)
    (v : ↥N → ResidueField W) (frame_derivative_formula : ∀ b : ↥N, b.1.1 ∉ G → v b = 0) :
    v ∈ LinearMap.range (pi_residue_eval_linear_map c N hN) := by
  have e : v = ∑ V : ↥(relevant_valuations_set W f), fun b : ↥N => if b.1.1 = V.1 then v b else 0 := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨b.1.1, hN _ b.2⟩ : ↥(relevant_valuations_set W f))]
    · simp
    · intro V _ kernel_nonzero
      have : ¬ b.1.1 = V.1 := fun e => kernel_nonzero (Subtype.ext e.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun V _ => ?_
  by_cases h_intro_8 : V.1 ∈ G
  · exact ae_indicator_one_eq_one left_kernel_of_one_minus_eps c N hN V.1 V.2 (hG _ V.2 h_intro_8) _ (fun b hb => by simp [hb])
  · have : (fun b : ↥N => if b.1.1 = V.1 then v b else 0) = 0 := by
      funext b
      split_ifs with hb
      · exact frame_derivative_formula b (hb ▸ h_intro_8)
      · rfl
    rw [this]
    exact Submodule.zero_mem _

end bounded_height_framework.filter_structure_shift_lift_convexity.residue_field_linear_algebra
