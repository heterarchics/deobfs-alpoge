module

public import Proofs.extremal_evaluation_infinity
import Proofs.inner_product_convergence
import Proofs.geometric_rounding_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

def bounded_measurable_function {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace bounded_measurable_function
variable {p : ℕ}
private theorem sublinear_growth_bdd_below {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩
private theorem bound (γ : bounded_measurable_function (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ hC μ hμ => hC ⟨μ, hμ, rfl⟩
theorem constant_function_measurable_bdd (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, sublinear_growth_bdd_below c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : bounded_measurable_function (p := p) := ⟨fun _ => c, constant_function_measurable_bdd c⟩
theorem sum_of_gamma_measurable_bdd (γ γ' : bounded_measurable_function (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, sublinear_growth_bdd_below (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, sum_of_gamma_measurable_bdd γ γ'⟩
theorem smul_P_satisfies (c : ℝ≥0) (γ : bounded_measurable_function (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, sublinear_growth_bdd_below (c * C) fun μ hμ =>
    mul_le_mul_of_nonneg_left (hC μ hμ) (by positivity)⟩
def smul (c : ℝ≥0) (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, smul_P_satisfies c γ⟩
theorem galois_function_difference_measurable_and_bounded (γ γ' : bounded_measurable_function (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, sublinear_growth_bdd_below C fun μ hμ => tsub_le_self.trans (hC μ hμ)⟩
def sub_bounded_measurable_valuations (γ γ' : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, galois_function_difference_measurable_and_bounded γ γ'⟩
def ceil_power_scale (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem ceiling_power_scale_measurable_and_bounded [Fact p.Prime] (γ : bounded_measurable_function (p := p)) :
    Measurable (fun μ => (ceil_power_scale p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (ceil_power_scale p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  have hγ := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, sublinear_growth_bdd_below (p * C) fun μ hμ => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · unfold ceil_power_scale Real.logb
    exact Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold ceil_power_scale
  split_ifs with h0
  · positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (geometric_sequence_bounds.above_mem_C (μ := μ) hp ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hμ.1])).2
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hμ) (by positivity))
def ceil_power_op [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, ceiling_power_scale_measurable_and_bounded γ⟩
def op_a [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := γ.ceil_power_op.sub_bounded_measurable_valuations (γ.smul ((p + 1) / 2))
def op_b [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := (γ.smul ((p + 1) / 2)).sub_bounded_measurable_valuations γ.ceil_power_op
def integral_quadratic_expression (γ : bounded_measurable_function (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ) ^ 2 ∂m
end bounded_measurable_function
def nonneg_measure_condition (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | bounded_measurable_function.ceil_power_scale p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
structure hilbert_space_like_structure (X : full_equivalence_data a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  weighted_step_function : bounded_measurable_function (p := p) → full_equivalence_data a
  add : ∀ γ γ' h_bounded_meas : bounded_measurable_function, (∀ μ, h_bounded_meas.1 μ = γ.1 μ + γ'.1 μ) → (weighted_step_function γ).structured_height_bound (weighted_step_function γ') (weighted_step_function h_bounded_meas)
  smul : ∀ (c : ℝ≥0) (γ γ' : bounded_measurable_function), (∀ μ, γ'.1 μ = c * γ.1 μ) → (weighted_step_function γ').Eqv (c • weighted_step_function γ)
  invariant_x : ∀ γ γ', (weighted_step_function γ).f_zero_distance (weighted_step_function γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (weighted_step_function (.const 1)).Eqv X
  indicator_is_extremal : ∀ (I : Set ℝ) (γ : bounded_measurable_function), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (weighted_step_function γ).is_extremal_condition
namespace hilbert_space_like_structure
open full_equivalence_data inner_product_convergence
variable {X : full_equivalence_data a} (B : hilbert_space_like_structure X)
theorem sub_right_in (γ γ') : all_four_evals_vanish (B.weighted_step_function γ) (B.weighted_step_function γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem const_smul_eqv (l : ℝ≥0) : (B.weighted_step_function (.const l)).Eqv (l • X) :=
  equiv_trans_inner_product_convergence (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (equivariant_smul_preserves_equivariance B.one l)
theorem aemeasurable_in_Ico : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem integral_congr_on_Ico {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.aemeasurable_in_Ico.mono h)
theorem mem_lp (γ : bounded_measurable_function (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.aemeasurable_in_Ico.mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
theorem mul_integrable (γ γ' : bounded_measurable_function (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.mem_lp γ).integrable_mul (B.mem_lp γ')
theorem inner_product_expansion_pairwise_distance_and_global_maps (s t : ℝ) (γ γ' : bounded_measurable_function (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * f_zero_distance (B.weighted_step_function γ) (B.weighted_step_function γ) + t ^ 2 * f_zero_distance (B.weighted_step_function γ') (B.weighted_step_function γ') -
      2 * s * t * f_zero_distance (B.weighted_step_function γ) (B.weighted_step_function γ') := by
  have i := fun γ γ' => (B.mul_integrable γ γ').const_mul
  simp only [B.invariant_x, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
theorem integral_difference_squared (γ γ' : bounded_measurable_function (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    f_zero_distance (B.weighted_step_function γ) (B.weighted_step_function γ) + f_zero_distance (B.weighted_step_function γ') (B.weighted_step_function γ') - 2 * f_zero_distance (B.weighted_step_function γ) (B.weighted_step_function γ') := by
  simpa using B.inner_product_expansion_pairwise_distance_and_global_maps 1 1 γ γ'
theorem dist_squared_integral (γ γ') :
    dist ((B.weighted_step_function γ).f 0) ((B.weighted_step_function γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.weighted_step_function γ).h 0) ((B.weighted_step_function γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_preserved_under (B.sub_right_in γ γ'), and_self, dist_sq_law_of_cosines_inner_product_convergence_3, B.integral_difference_squared]
theorem eqv_of_ae_equal {γ γ' : bounded_measurable_function} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.weighted_step_function γ) (B.weighted_step_function γ') := by
  refine eqv_from_nonneg_inner_bound (B.sub_right_in γ γ') (le_of_eq ?_)
  rw [← B.integral_difference_squared]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem additive_on_support {γ γ' h_bounded_meas : bounded_measurable_function} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_bounded_meas.1 μ = γ.1 μ + γ'.1 μ) :
    structured_height_bound (B.weighted_step_function γ) (B.weighted_step_function γ') (B.weighted_step_function h_bounded_meas) :=
  respects_eqv (B.add γ γ' (.add γ γ') fun _ => rfl) (eqv_is_reflexive _) (eqv_is_reflexive _)
    (B.eqv_of_ae_equal (B.aemeasurable_in_Ico.mono fun μ hμ => (h μ hμ).symm))
theorem smul_preserved_under_map {c : ℝ≥0} {γ γ' : bounded_measurable_function} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.weighted_step_function γ') (c • B.weighted_step_function γ) :=
  equiv_trans_inner_product_convergence (B.eqv_of_ae_equal (γ' := γ.smul c) (B.aemeasurable_in_Ico.mono h)) (B.smul c γ _ fun _ => rfl)
theorem le_of_pointwise_le_on_support {γ γ' : bounded_measurable_function} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.weighted_step_function γ) (B.weighted_step_function γ') :=
  ⟨B.weighted_step_function (γ'.sub_bounded_measurable_valuations γ), B.additive_on_support fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def tag_of (γ γ' : bounded_measurable_function (p := p)) (i : ℕ) : M.F := (B.weighted_step_function γ).f i ⊞₂ (B.weighted_step_function γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem orthogonality_off_diagonal {A C : full_equivalence_data a} (h : all_four_evals_vanish A C) (i : ℕ) :
    inner_product_form (A.f i) (C.h i) = -f_zero_distance A C := by rw [h.f_h_inner_product (basis_vector_is_finite_support i) (basis_ne_zero_x i)]; simp
theorem swap_pairing_is_orthogonal (γ γ' i) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.tag_of γ γ' i) (B.tag_of γ' γ i) := by
  have c := B.sub_right_in γ γ'
  have o := fun γ => (B.weighted_step_function γ).F_H_compatibility (basis_vector_is_finite_support i) (d := e p i) (by simp)
  rw [tag_of, tag_of, op_commutativity ((B.weighted_step_function γ').f i)]
  have k := c.equiv_relation_F_H_pairing (d := e p i) (basis_vector_is_finite_support i) (by simp) (basis_ne_zero_x i) (.inr ⟨1, by simp⟩)
  have k' := c.equiv_relation_H_H_pairing (d := e p i) (basis_vector_is_finite_support i) (by simp) (basis_vector_is_finite_support i) (.inr ⟨1, by simp⟩)
  exact (relation_pair_compatibility (o γ').symm (o γ) ((o γ').symm.witness_equivalence_under_condition.1 k.symm)
    ((o γ').symm.witness_equivalence_under_condition.1 k'.symm)).1
theorem norm_squared_equals_integral_of_difference (γ γ' i) : norm_from_origin (B.tag_of γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  have hf : norm_from_origin ((B.weighted_step_function γ).f i) = _ := (B.weighted_step_function γ).F_d_equals_f0 (basis_ne_zero_x i)
  have hh : norm_from_origin ((B.weighted_step_function γ').h i) = _ := (B.weighted_step_function γ').H_phi_equals_f0 (basis_vector_is_finite_support i)
  rw [tag_of, norm_sq_expansion, hf, hh, orthogonality_off_diagonal (B.sub_right_in γ γ'), ← tendsto_inner_diag, ← tendsto_inner_diag, B.integral_difference_squared]
  ring
variable [IsAlgClosed K] (hM : M.top_val = 1)
private def edge_point {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (Φ : full_equivalence_data a → full_equivalence_data b)
    (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, structured_height_bound A C D → structured_height_bound (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (inner_product_computation : ∀ {A C}, all_four_evals_vanish A C → f_zero_distance (Φ A) (Φ C) = f_zero_distance A C)
    (lift_to_non_T_sigma : ∀ {A}, A.is_extremal_condition → (Φ A).is_extremal_condition) : hilbert_space_like_structure (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  weighted_step_function γ := Φ (B.weighted_step_function γ)
  add γ γ' h_bounded_meas h := sum (B.add γ γ' h_bounded_meas h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  invariant_x γ γ' := (inner_product_computation (B.sub_right_in γ γ')).trans (B.invariant_x γ γ')
  one := eqv B.one
  indicator_is_extremal I γ h := lift_to_non_T_sigma (B.indicator_is_extremal I γ h)
include hM in
theorem exists_lifted_phi (i : equivariant_morphism_structure a b) :
    ∃ B' : hilbert_space_like_structure (X.map_isometry_bounded_linear_combination_extremality_2 i), B'.m = B.m ∧ ∀ γ, B'.weighted_step_function γ = (B.weighted_step_function γ).map_isometry_bounded_linear_combination_extremality_2 i :=
  ⟨B.edge_point (·.map_isometry_bounded_linear_combination_extremality_2 i) (fun h => ⟨congrArg i.to_module_map h.1, congrArg i.to_module_map h.2⟩)
    (fun h => ⟨(equiv_iff_alt i).2 h.1, (congrArg i.to_module_map h.2.1).trans (map_preserves_addition_matroid_filtration_valuation _ _ _ _),
      (congrArg i.to_module_map h.2.2).trans (map_preserves_addition_matroid_filtration_valuation _ _ _ _)⟩)
    (map_isometry_smul i) (fun _ => preserves_inner_product i.hom (i.is_pow_of_succ Unit) _ _) (coordinate_projection_iff_property hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem basis_exists_for_pairwise_distance_and_global_maps_2 :
    ∃ B' : hilbert_space_like_structure X.global_map, B'.m = B.m ∧ ∀ γ, B'.weighted_step_function γ = (B.weighted_step_function γ).global_map :=
  ⟨B.edge_point (·.global_map) (fun h => ⟨by rw [f_eq_h_of_f, f_eq_h_of_f, h.2], by rw [h_eq_f_of_h, h_eq_f_of_h, h.1]⟩)
    (fun h => ⟨h.1.global_map, by rw [f_eq_h_of_f, f_eq_h_of_f, f_eq_h_of_f, h.2.2],
      by rw [h_eq_f_of_h, h_eq_f_of_h, h_eq_f_of_h, h.2.1]⟩)
    smul_commutes (fun {A C} h => by
      show inner_product_form (A.global_map.f 0) (C.global_map.f 0) = _
      rw [f_eq_h_of_f, f_eq_h_of_f]
      exact h.h_h_inner_product (basis_vector_is_finite_support 0))
    (is_extremal_condition.global_map hM), rfl, fun _ => rfl⟩
include hM in
theorem basis_reindex_existence (ι) :
    ∃ B' : hilbert_space_like_structure (X.lift_to_power ι), B'.m = B.m ∧ ∀ γ, B'.weighted_step_function γ = (B.weighted_step_function γ).lift_to_power ι :=
  ⟨B.edge_point (·.lift_to_power ι)
    (fun h => ⟨by rw [reindex_f_eq, reindex_f_eq]; exact h.F (basis_ne_zero_x (ι 0)),
      by rw [reindex_h_commutes, reindex_h_commutes]; exact h.H (basis_vector_is_finite_support (ι 0))⟩)
    (fun h => ⟨h.1.lift_to_power ι, by rw [reindex_f_eq, reindex_f_eq, reindex_f_eq]; exact h.F (basis_ne_zero_x (ι 0)),
      by rw [reindex_h_commutes, reindex_h_commutes, reindex_h_commutes]; exact h.H (basis_vector_is_finite_support (ι 0))⟩)
    (fun c A => smul_reindex_commutes c A ι)
    (fun {A C} h => by
      show inner_product_form ((A.lift_to_power ι).f 0) ((C.lift_to_power ι).f 0) = _
      rw [reindex_f_eq, reindex_f_eq]
      exact h.f_f_inner_product (basis_ne_zero_x (ι 0)))
    (is_extremal_condition.lift_to_power hM · ι), rfl, fun _ => rfl⟩
def map (i : equivariant_morphism_structure a b) : hilbert_space_like_structure (X.map_isometry_bounded_linear_combination_extremality_2 i) := (B.exists_lifted_phi hM i).choose
def global_map : hilbert_space_like_structure X.global_map := (B.basis_exists_for_pairwise_distance_and_global_maps_2 hM).choose
def lift_to_power (ι : ℕ ↪ ℕ) : hilbert_space_like_structure (X.lift_to_power ι) := (B.basis_reindex_existence hM ι).choose
@[simp] theorem map_base_eq (i : equivariant_morphism_structure a b) : (B.map hM i).m = B.m := (B.exists_lifted_phi hM i).choose_spec.1
@[simp] theorem map_fiber_eq (i : equivariant_morphism_structure a b) (γ) : (B.map hM i).weighted_step_function γ = (B.weighted_step_function γ).map_isometry_bounded_linear_combination_extremality_2 i :=
  (B.exists_lifted_phi hM i).choose_spec.2 γ
@[simp] theorem global_map_base_eq : (B.global_map hM).m = B.m := (B.basis_exists_for_pairwise_distance_and_global_maps_2 hM).choose_spec.1
@[simp] theorem commutes_with_basis_map_pairwise_distance_and_global_maps_2 (γ) : (B.global_map hM).weighted_step_function γ = (B.weighted_step_function γ).global_map :=
  (B.basis_exists_for_pairwise_distance_and_global_maps_2 hM).choose_spec.2 γ
@[simp] theorem embedding_map_base_eq (ι) : (B.lift_to_power hM ι).m = B.m := (B.basis_reindex_existence hM ι).choose_spec.1
@[simp] theorem commutes_with_basis_map_pairwise_distance_and_global_maps_3 (ι γ) : (B.lift_to_power hM ι).weighted_step_function γ = (B.weighted_step_function γ).lift_to_power ι :=
  (B.basis_reindex_existence hM ι).choose_spec.2 γ
end hilbert_space_like_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
