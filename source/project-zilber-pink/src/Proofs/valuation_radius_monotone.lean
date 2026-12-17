import Mathlib
import Proofs.nonarchimedean_matrix_bounds
import Proofs.valuation_proximity_bound
import Proofs.weight_decomposition_exponential
import Proofs.valuation_ball_properties
import Proofs.valuation_factorial_bounds
import Proofs.weight_space_matrix_filtration

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

section section_cyclotomic
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}

theorem valuation_radius_monotone {x : ι → K} {r s : ℝ} (h : OpSubgroupStructure v r x) (hs : r ≤ s) : OpSubgroupStructure v s x := fun i => (h i).trans hs
theorem matrix_val_monotone {A : Matrix ι κ K} {r s : ℝ} (h : lifting_condition_integrality_embedding_bounded v r A) (hs : r ≤ s) : lifting_condition_integrality_embedding_bounded v s A :=
  fun i j => (h i j).trans hs
theorem vec_val_neg {x : ι → K} {r : ℝ} (h : OpSubgroupStructure v r x) : OpSubgroupStructure v r (-x) := fun i => by
  rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i
theorem vec_val_sub {x y : ι → K} {r : ℝ} (hx : OpSubgroupStructure v r x) (hy : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (vec_val_neg hy)
theorem matrix_val_sub {A B : Matrix ι κ K} {r : ℝ} (ha : lifting_condition_integrality_embedding_bounded v r A) (hb : lifting_condition_integrality_embedding_bounded v r B) : lifting_condition_integrality_embedding_bounded v r (A - B) :=
  fun i => vec_val_sub (ha i) (hb i)
theorem vec_val_smul {c : K} {x : ι → K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : OpSubgroupStructure v r x) (h0 : 0 ≤ r) :
    OpSubgroupStructure v (ρ * r) (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul hc (h i) (v.ν.nonneg _) ((v.ν.nonneg _).trans hc)
theorem matrix_val_smul {c : K} {A : Matrix ι κ K} {ρ r : ℝ} (hc : v.ν c ≤ ρ) (h : lifting_condition_integrality_embedding_bounded v r A) (h0 : 0 ≤ r) :
    lifting_condition_integrality_embedding_bounded v (ρ * r) (c • A) := fun i => vec_val_smul hc (h i) h0
theorem vec_val_finset_sum {α : Type} (s : Finset α) {f : α → ι → K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, OpSubgroupStructure v r (f a)) : OpSubgroupStructure v r (∑ a ∈ s, f a) := fun i => by
  rw [Finset.sum_apply]; exact sum_bounded_by s h0 fun a ha => h a ha i
theorem matrix_val_finset_sum {α : Type} (s : Finset α) {f : α → Matrix ι κ K} {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ a ∈ s, lifting_condition_integrality_embedding_bounded v r (f a)) : lifting_condition_integrality_embedding_bounded v r (∑ a ∈ s, f a) := fun i j => by
  rw [Matrix.sum_apply]; exact sum_bounded_by s h0 fun a ha => h a ha i j
theorem vec_val_zero {r : ℝ} (h0 : 0 ≤ r) : OpSubgroupStructure v r (0 : ι → K) := fun i => by simpa using h0
end section_cyclotomic

section section_name_23
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
theorem matrix_val_one_bound {A : sq_matrix n K} {R : ℝ} (h : lifting_condition_integrality_embedding_bounded v R (A - 1)) (hR : 1 ≤ R) : lifting_condition_integrality_embedding_bounded v R A := by
  have := (matrix_val_monotone (identity_matrix_degree_zero (v := v) (n := n)) hR).add h
  rwa [add_sub_cancel] at this
theorem matrix_vec_mul_sum_distrib {α : Type} (s : Finset α) (M : α → sq_matrix n K) (y : vec_2 n K) :
    (∑ a ∈ s, M a) *ᵥ y = ∑ a ∈ s, M a *ᵥ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]
theorem eigenvalue_inverse {T : GL (Fin n) K} {μ : K} (hμ : μ ≠ 0) {y : vec_2 n K} (h : T.1 *ᵥ y = μ • y) :
    (T⁻¹).1 *ᵥ y = μ⁻¹ • y := by
  have e := congrArg ((T⁻¹).1 *ᵥ ·) h
  simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_smul] at e
  calc (T⁻¹).1 *ᵥ y = μ⁻¹ • (μ • (T⁻¹).1 *ᵥ y) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • y := by rw [← e]
end section_name_23

section section_start_21
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {x : vec_2 n K} {π : ℤ → sq_matrix n K}

theorem projection_sum_equals_one (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0) :
    ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j = 1 := eq_on_weight_components one_point_weighted_sum_probabilistic_independence_bounds fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [matrix_vec_mul_sum_distrib, one_mulVec]
  simp only [hπ _ i y hy]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem matrix_decomposition_via_projections (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {T : sq_matrix n K} {f : ℤ → K} (hT : ∀ i, ∀ y ∈ wt L x i, T *ᵥ y = f i • y) :
    T = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, f j • π j := eq_on_weight_components one_point_weighted_sum_probabilistic_independence_bounds fun i hi y hy => by
  have hi' : i ∈ Finset.Icc (-2 : ℤ) 2 := by
    obtain ⟨h1, h2⟩ := hi; push_cast at h1 h2; exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [hT i y hy, matrix_vec_mul_sum_distrib]
  simp only [Matrix.smul_mulVec, hπ _ i y hy, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, if_pos hi']

theorem projection_maps_to_weight_space (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    (j : ℤ) (z : vec_2 n K) : π j *ᵥ z ∈ wt L x j := by
  have hk : ⊤ ≤ (wt L x j).comap (π j).mulVecLin := by
    unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds
    rw [← one_point_weighted_sum_probabilistic_independence_bounds]
    refine iSup₂_le fun i _ y hy => ?_
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hπ j i y hy]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _
  exact hk Submodule.mem_top

theorem projection_annihilates_lower_weight (hπ : ∀ j i (y : vec_2 n K), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {i j : ℤ} (hij : i < j) {z : vec_2 n K} (hz : z ∈ lo L x i) : π j *ᵥ z = 0 := by
  have hk : lo L x i ≤ LinearMap.ker (π j).mulVecLin := by
    refine iSup₂_le fun i' hi' y hy => ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hπ j i' y hy, if_neg (by omega)]
  exact hk hz

theorem wt_le_lo_index_comparison {i j : ℤ} (h : j ≤ i) : wt L x j ≤ lo L x i := le_iSup₂_of_le j h le_rfl
end section_start_21

section h_section_69
variable {l : ℕ} [Fact l.Prime]

theorem valuation_of_padic_norm (q : ℚ_[l]) : (p_adic_val l).ν q = ‖q‖ := rfl

theorem l_at_least_one_weight_decomposition_proximity_3 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem valuation_of_l_pow (k : ℤ) : (p_adic_val l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := by
  rw [valuation_of_padic_norm, norm_zpow, Padic.norm_p, _root_.inv_zpow']

theorem valuation_l_pow_bound {k m : ℤ} (h : -k ≤ m) : (p_adic_val l).ν ((l : ℚ_[l]) ^ k) ≤ (l : ℝ) ^ m := by
  rw [valuation_of_l_pow]; exact _root_.zpow_le_zpow_right₀ l_at_least_one_weight_decomposition_proximity_3 h
end h_section_69

section section_name_3
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {x : vec_2 n ℚ_[l]} {π : ℤ → sq_matrix n ℚ_[l]}

theorem eigenvalue_decomposition_of_t (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {t : degree_bound_transfer n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    t.1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j ∧
    (t⁻¹).1 = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (l : ℚ_[l]) ^ (-((a : ℤ) * j)) • π j := by
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine ⟨matrix_decomposition_via_projections one_point_weighted_sum_probabilistic_independence_bounds hπ ht, matrix_decomposition_via_projections one_point_weighted_sum_probabilistic_independence_bounds hπ fun i y hy => ?_⟩
  rw [eigenvalue_inverse (_root_.zpow_ne_zero _ hl) (ht i y hy), ← _root_.zpow_neg]

theorem boundedness_of_t_and_inverse (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_lift_injective : ∀ j, lifting_condition_integrality_embedding_bounded (p_adic_val l) B (π j))
    {a : ℕ} {t : degree_bound_transfer n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) t.1 ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ (2 * (a : ℤ)) * B) (t⁻¹).1 := by
  obtain ⟨e1, e2⟩ := eigenvalue_decomposition_of_t one_point_weighted_sum_probabilistic_independence_bounds hπ ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [e1]
    refine matrix_val_finset_sum _ h0 fun j hj => matrix_val_smul (valuation_l_pow_bound ?_) (h_lift_injective j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith
  · rw [e2]
    refine matrix_val_finset_sum _ h0 fun j hj => matrix_val_smul (valuation_l_pow_bound ?_) (h_lift_injective j) hB
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    nlinarith

theorem conjugation_boundedness (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_lift_injective : ∀ j, lifting_condition_integrality_embedding_bounded (p_adic_val l) B (π j))
    {a : ℕ} {t k : degree_bound_transfer n l} (ht : ∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hk : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k.1) (hk' : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (k⁻¹).1) :
    shift_le_out (p_adic_val l) (((l : ℝ) ^ (2 * (a : ℤ)) * B) * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * B)) (t⁻¹ * k * t) := by
  obtain ⟨monomial_eval_polynomial_representation_degree, bt'⟩ := boundedness_of_t_and_inverse one_point_weighted_sum_probabilistic_independence_bounds hπ hB h_lift_injective ht
  have h0 : 0 ≤ (l : ℝ) ^ (2 * (a : ℤ)) * B := mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (bt'.mul hk h0 zero_le_one).mul monomial_eval_polynomial_representation_degree (by positivity) h0
  · have e : (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t := by group
    rw [e, Units.val_mul, Units.val_mul]
    exact (bt'.mul hk' h0 zero_le_one).mul monomial_eval_polynomial_representation_degree (by positivity) h0
end section_name_3

section section_name_75
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]

theorem group_action_preserves_wt {g : sq_matrix n K} (hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g) {x y : vec_2 n K} {i : ℤ} (hy : y ∈ wt L x i) :
    g *ᵥ y ∈ wt L (g *ᵥ x) i := by
  rw [eigenvector_characterization_weight_decomposition_proximity] at hy ⊢
  have e := congrArg (· *ᵥ y) (hg x)
  simp only [← mulVec_mulVec, hy, mulVec_smul] at e
  exact e.symm

theorem group_action_preserves_lo {g : sq_matrix n K} (hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g) {x y : vec_2 n K} {i : ℤ} (hy : y ∈ lo L x i) :
    g *ᵥ y ∈ lo L (g *ᵥ x) i := by
  have hk : lo L x i ≤ (lo L (g *ᵥ x) i).comap g.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact wt_le_lo_index_comparison (L := L) hj (group_action_preserves_wt hg hz)
  exact hk hy

theorem group_action_preserves_condition {g : GL (Fin n) K} (hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g.1) {x : vec_2 n K} {c : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L c x) :
    bounded_representation_data L c (g.1 *ᵥ x) := by
  unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds ⊢
  have hk : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L x i) ≤
      (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ x) i).comap g.1.mulVecLin :=
    iSup₂_le fun j hj z hz => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ x) i) j hj le_rfl
        (group_action_preserves_wt hg hz)
  rw [one_point_weighted_sum_probabilistic_independence_bounds] at hk
  refine eq_top_iff.2 fun z _ => ?_
  have := hk (Submodule.mem_top (x := (g⁻¹).1 *ᵥ z))
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at this

theorem injective_map_dim_inequality {g : GL (Fin n) K} {P Q : Submodule K (vec_2 n K)} (h : ∀ y ∈ P, g.1 *ᵥ y ∈ Q) :
    Module.finrank K P ≤ Module.finrank K Q := by
  have inj : Function.Injective g.1.mulVecLin := fun y z e => by
    have := congrArg ((g⁻¹).1 *ᵥ ·) e
    simpa [Matrix.mulVecLin_apply, mulVec_mulVec] using this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj P)]
  exact Submodule.finrank_mono fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hz
    exact h y hy
end section_name_75

section section_x_4
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {x : vec_2 n ℚ_[l]} {π : ℤ → sq_matrix n ℚ_[l]}

theorem matrix_distributes_over_finset_sum {α : Type} (s : Finset α) (M : sq_matrix n ℚ_[l]) (f : α → vec_2 n ℚ_[l]) :
    M *ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, M *ᵥ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem pi_j_times_t_eigenvalue (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {a : ℕ} {T : degree_bound_transfer n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y) (j : ℤ) :
    π j * T.1 = (l : ℚ_[l]) ^ ((a : ℤ) * j) • π j := eq_on_weight_components one_point_weighted_sum_probabilistic_independence_bounds fun i _ y hy => by
  rw [← mulVec_mulVec, hT i y hy, mulVec_smul, Matrix.smul_mulVec, hπ j i y hy]
  split_ifs with h
  · rw [h]
  · simp

theorem filtration_bound_under_conjugation (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hπ : ∀ j i (y : vec_2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_lift_injective : ∀ j, lifting_condition_integrality_embedding_bounded (p_adic_val l) B (π j))
    {a : ℕ} {T κ ceil_t_pow : degree_bound_transfer n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    (hκ : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 κ.1) {V : Submodule ℚ_[l] (vec_2 n ℚ_[l])}
    (degree_le_x : ∀ z ∈ V, ceil_t_pow.1 *ᵥ z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z)
    (hkk' : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (ceil_t_pow⁻¹).1) (h_k_upper_2 : ∀ z ∈ V, (ceil_t_pow⁻¹).1 *ᵥ z ∈ V)
    (hlo : ∀ i, ∀ z ∈ lo L (ceil_t_pow.1 *ᵥ x) i, (ceil_t_pow⁻¹).1 *ᵥ z ∈ lo L x i)
    (hr1 : (l : ℝ) ^ (-(a : ℤ)) * (B * B) ≤ 1) (i : ℤ) :
    witt_congruence_pair (p_adic_val l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B)) (V ⊓ lo L (ceil_t_pow.1 *ᵥ x) i) (lo L x i) := by
  intro z hz σ hσ h_separation_2
  obtain ⟨hzV, h_eval_vanishes⟩ := Submodule.mem_inf.1 hz
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = (ceil_t_pow⁻¹).1 *ᵥ z := ⟨_, rfl⟩
  have h_z_in_v_2 : z₀ ∈ V := hz₀ ▸ h_k_upper_2 z hzV
  have h_z0_in_lo : z₀ ∈ lo L x i := hz₀ ▸ hlo i z h_eval_vanishes
  have growth_params : OpSubgroupStructure (p_adic_val l) σ z₀ := by
    have := hkk'.fin_enum_to_poly_ring h_separation_2 zero_le_one hσ
    rw [one_mul] at this
    rw [hz₀]; exact this
  have z_decomposition : z = T.1 *ᵥ κ.1 *ᵥ (T⁻¹).1 *ᵥ z₀ := by
    rw [← degree_le_x z₀ h_z_in_v_2, hz₀, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hres : ∀ w : vec_2 n ℚ_[l], w = ∑ j ∈ Finset.Icc (-2 : ℤ) 2, π j *ᵥ w := fun w => by
    rw [← matrix_vec_mul_sum_distrib, projection_sum_equals_one one_point_weighted_sum_probabilistic_independence_bounds hπ, one_mulVec]
  have hw : (T⁻¹).1 *ᵥ z₀ = ∑ j' ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i),
      (l : ℚ_[l]) ^ (-((a : ℤ) * j')) • (π j' *ᵥ z₀) := by
    rw [(eigenvalue_decomposition_of_t one_point_weighted_sum_probabilistic_independence_bounds hπ hT).2, matrix_vec_mul_sum_distrib]
    simp only [Matrix.smul_mulVec]
    refine (Finset.sum_filter_of_ne fun j' _ kernel_nonzero => ?_).symm
    by_contra h
    exact kernel_nonzero (by rw [projection_annihilates_lower_weight hπ (not_le.1 h) h_z0_in_lo, smul_zero])
  have log_height_bound_2 : ∀ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun j => ¬ j ≤ i),
      OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ) (π j *ᵥ z) := fun j hj => by
    have hji : i < j := not_le.1 (Finset.mem_filter.1 hj).2
    rw [z_decomposition, mulVec_mulVec _ (π j) T.1, pi_j_times_t_eigenvalue one_point_weighted_sum_probabilistic_independence_bounds hπ hT j, Matrix.smul_mulVec, hw, matrix_distributes_over_finset_sum, matrix_distributes_over_finset_sum,
      Finset.smul_sum]
    refine vec_val_finset_sum _ (by positivity) fun j' hj' => ?_
    have h_j_ne_i : j' ≤ i := (Finset.mem_filter.1 hj').2
    rw [mulVec_smul, mulVec_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)]
    have boolean_component_weight : OpSubgroupStructure (p_adic_val l) (B * (1 * (B * σ))) (π j *ᵥ κ.1 *ᵥ π j' *ᵥ z₀) :=
      (h_lift_injective j).fin_enum_to_poly_ring (hκ.fin_enum_to_poly_ring ((h_lift_injective j').fin_enum_to_poly_ring growth_params hB hσ) zero_le_one (by positivity)) hB (by positivity)
    refine valuation_radius_monotone (vec_val_smul (valuation_l_pow_bound (m := -(a : ℤ)) ?_) boolean_component_weight (by positivity)) (le_of_eq (by ring))
    nlinarith
  have hd : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ (-(a : ℤ)) * (B * B) * σ)
      (z - ∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z) := by
    have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc (-2 : ℤ) 2) (· ≤ i) (fun j => π j *ᵥ z)
    rw [← hres z] at h2
    rw [sub_eq_iff_eq_add.2 (h2.symm.trans (add_comm _ _))]
    exact vec_val_finset_sum _ (by positivity) log_height_bound_2
  refine ⟨∑ j ∈ (Finset.Icc (-2 : ℤ) 2).filter (· ≤ i), π j *ᵥ z, ?_, ?_, hd⟩
  · exact Submodule.sum_mem _ fun j hj => wt_le_lo_index_comparison (Finset.mem_filter.1 hj).2 (projection_maps_to_weight_space one_point_weighted_sum_probabilistic_independence_bounds hπ j z)
  · have := vec_val_sub h_separation_2 (valuation_radius_monotone hd (mul_le_of_le_one_left hσ hr1))
    simpa using this
end section_x_4

section section_start_26
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]

theorem wt_negation_symmetry {x y : vec_2 n K} {i : ℤ} (hy : y ∈ wt L x i) : y ∈ wt L (-x) (-i) := by
  rw [eigenvector_characterization_weight_decomposition_proximity] at hy ⊢
  rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, neg_mulVec, hy, Int.cast_neg, neg_smul]

theorem neg_preserves_weight_c {x : vec_2 n K} {c : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L c x) : bounded_representation_data L c (-x) := by
  unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds ⊢
  rw [eq_top_iff, ← one_point_weighted_sum_probabilistic_independence_bounds]
  refine iSup₂_le fun i hi y hy => ?_
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Icc (-c : ℤ) c) => wt L (-x) i) (-i)
    ⟨by linarith [hi.2], by linarith [hi.1]⟩ le_rfl (wt_negation_symmetry hy)

theorem idempotent_range_iff_fixed_point {e : sq_matrix n K} (he : e * e = e) {z : vec_2 n K} : z ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ z = z :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, Matrix.mulVecLin_apply, mulVec_mulVec, he], fun h => ⟨z, h⟩⟩

theorem conjugation_preserves {v : Val K} {c : ℕ} {V : Submodule K (vec_2 n K)} {h : vec_2 n K} {r r' : ℝ}
    {u P : GL (Fin n) K}
    (hex : ∀ y g (k : GL (Fin n) K), root_system_parameters L y g → almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L k.1 → root_system_parameters L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hP : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L P.1) (prime_lift : ∀ y ∈ V ⊓ lo L (-h) (-1), P.1 *ᵥ y ∈ V ⊓ lo L (-h) (-1))
    (h_t_2 : ∀ y ∈ V ⊓ lo L (-h) (-1), OpSubgroupStructure v r y → OpSubgroupStructure v r' (P.1 *ᵥ y)) (hu : submodule_extension_structure L v c V h r u) :
    submodule_extension_structure L v c V h r' (P * u * P⁻¹) := by
  obtain ⟨s, hl, rfl, hs⟩ := hu
  refine ⟨s.map (fun g => P * g * P⁻¹), by simpa using hl, ?_, ?_⟩
  · clear hs hl
    induction s with
    | nil => simp
    | cons g s ih => simp only [List.map_cons, List.prod_cons, ← ih]; group
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨y, hy, hyr, hyg⟩ := hs g hg
    exact ⟨P.1 *ᵥ y, prime_lift y hy, h_t_2 y hy hyr, hex y g P hyg hP⟩
end section_start_26

section h_section_9
variable {n l : ℕ} [Fact l.Prime] {L : structure_alt_jac n} {x : vec_2 n ℚ_[l]} {π : ℤ → sq_matrix n ℚ_[l]}

theorem weight_decomposition_bound_transfer (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x)
    (hπ : ∀ j i (y : vec_2 n ℚ_[l]), y ∈ wt L x i → π j *ᵥ y = if i = j then y else 0)
    {B : ℝ} (hB : 0 ≤ B) (h_lift_injective : ∀ j, lifting_condition_integrality_embedding_bounded (p_adic_val l) B (π j))
    {a : ℕ} {T : degree_bound_transfer n l} (hT : ∀ i, ∀ y ∈ wt L x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y)
    {z : vec_2 n ℚ_[l]} (hz : z ∈ lo L x 0) {σ : ℝ} (hσ : 0 ≤ σ) (h_separation_2 : OpSubgroupStructure (p_adic_val l) σ z) :
    OpSubgroupStructure (p_adic_val l) (B * σ) ((T⁻¹).1 *ᵥ z) := by
  rw [(eigenvalue_decomposition_of_t one_point_weighted_sum_probabilistic_independence_bounds hπ hT).2, matrix_vec_mul_sum_distrib]
  refine vec_val_finset_sum _ (mul_nonneg hB hσ) fun j _ => ?_
  rw [Matrix.smul_mulVec]
  by_cases hj0 : j ≤ 0
  · have := vec_val_smul (valuation_l_pow_bound (k := -((a : ℤ) * j)) (m := 0) (by nlinarith))
      ((h_lift_injective j).fin_enum_to_poly_ring h_separation_2 hB hσ) (mul_nonneg hB hσ)
    rwa [_root_.zpow_zero, one_mul] at this
  · rw [projection_annihilates_lower_weight hπ (not_le.1 hj0) hz, smul_zero]; exact vec_val_zero (mul_nonneg hB hσ)
end h_section_9


section h_section_27
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K]

theorem monotone_upper_weight_decomposition_proximity {v : Val K} {c : ℕ} {b b' : ℝ} (h : base_change_data L v c b) (hb : b ≤ b') : base_change_data L v c b' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hb (v.ν.nonneg _))⟩

theorem norm_mul_product_bound {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A B : sq_matrix n K} (ha : lifting_condition_integrality_embedding_bounded v (b ^ p) A)
    (hb' : lifting_condition_integrality_embedding_bounded v (b ^ q) B) : lifting_condition_integrality_embedding_bounded v (b ^ (p + q)) (A * B) := by
  rw [pow_add]; exact ha.mul hb' (pow_nonneg hb _) (pow_nonneg hb _)

theorem norm_mul_vec_bound {v : Val K} {b : ℝ} (hb : 0 ≤ b) {p q : ℕ} {A : sq_matrix n K} {y : vec_2 n K} (ha : lifting_condition_integrality_embedding_bounded v (b ^ p) A)
    (hy : OpSubgroupStructure v (b ^ q) y) : OpSubgroupStructure v (b ^ (p + q)) (A *ᵥ y) := by
  rw [pow_add]; exact ha.fin_enum_to_poly_ring hy (pow_nonneg hb _) (pow_nonneg hb _)

theorem norm_bound_monotone_exponent {v : Val K} {b : ℝ} (hb : 1 ≤ b) {p q : ℕ} (h : p ≤ q) {A : sq_matrix n K} (ha : lifting_condition_integrality_embedding_bounded v (b ^ p) A) :
    lifting_condition_integrality_embedding_bounded v (b ^ q) A := matrix_val_monotone ha (pow_le_pow_right₀ hb h)

theorem pow_mul_pow_add_pow (b : ℝ) (e C : ℕ) : (b ^ e) ^ C * b ^ e = b ^ (e * C + e) := by rw [pow_add, pow_mul]

theorem commuting_idempotent_preserves_fixed {e A : sq_matrix n K} (h : e * A = A * e) {z : vec_2 n K} (hz : e *ᵥ z = z) :
    e *ᵥ (A *ᵥ z) = A *ᵥ z := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hz]

theorem invariant_submodule_under_matrix_weight_decomposition_proximity {A : sq_matrix n K} {V : Submodule K (vec_2 n K)} (h : V.map A.mulVecLin = V) {y : vec_2 n K} (hy : y ∈ V) :
    A *ᵥ y ∈ V := by
  rw [← h]; exact Submodule.mem_map.2 ⟨y, hy, rfl⟩

variable [CharZero K]

theorem weight_c_monotone {x : vec_2 n K} {c c' : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L c x) (h : c ≤ c') : bounded_representation_data L c' x := by
  unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds ⊢
  rw [eq_top_iff, ← one_point_weighted_sum_probabilistic_independence_bounds]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem commuting_matrix_preserves_weight_space_weight_decomposition_proximity_3 {x y : vec_2 n K} {i : ℤ} {M : sq_matrix n K} (hM : ad L K x * M = M * ad L K x) (hy : y ∈ wt L x i) :
    M *ᵥ y ∈ wt L x i := by
  rw [eigenvector_characterization_weight_decomposition_proximity] at hy ⊢
  rw [mulVec_mulVec, hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem idempotent_range_is_lie_subalgebra {e : sq_matrix n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) :
    Lie.Sub L (LinearMap.range e.mulVecLin) := fun x hx y hy => by
  rw [idempotent_range_iff_fixed_point he] at hx hy ⊢
  show e *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ y
  rw [mulVec_mulVec, ← hc x hx, ← mulVec_mulVec, hy]

theorem idempotent_range_center_trivial {e : sq_matrix n K} (he : e * e = e) (hc : ∀ a, e *ᵥ a = a → (ad L K a * e = 0 → a = 0)) :
    ∀ a ∈ LinearMap.range e.mulVecLin, (∀ y ∈ LinearMap.range e.mulVecLin, ad L K a *ᵥ y = 0) → a = 0 :=
  fun a ha h => hc a ((idempotent_range_iff_fixed_point he).1 ha) (mul_vec_ext fun z => by
    rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩)
end h_section_27

def bound_formula_weight_decomposition_proximity (complex_valued_function closure_weighted_set : ℕ) : ℕ := (complex_valued_function + 1) * closure_weighted_set + ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1))
def pairing_sum_product (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) : ℕ := (shifted_distance_log_sum_bound + (complex_valued_function + 1)) * closure_weighted_set + (shifted_distance_log_sum_bound + (complex_valued_function + 1))
def shifted_pairing_sum (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) : ℕ := bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set + (pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + 1)
def scaled_shifted_pairing (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) : ℕ := shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * closure_weighted_set + shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set
def double_scaled_pairing (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) : ℕ := scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * closure_weighted_set + scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set
def combined_pairing_terms (shifted_distance_log_sum_bound complex_valued_function closure_weighted_set : ℕ) : ℕ := double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set + bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set

theorem frobenius_lift_congruence_under_P (fb : frobenius_lift_theta_axioms_bundle) (trace_zero_norm_bound : filtered_lifting_statement) (surjectivity_onto_X : unipotent_surjection_statement) : congruence_under_P := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := spectral_projection_statement_weight_decomposition_proximity_3 c
  obtain ⟨complex_valued_function, hCF⟩ := fb c
  obtain ⟨closure_weighted_set, h_approx_9⟩ := trace_zero_norm_bound c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := surjectivity_onto_X c
  refine ⟨0, fun C _ => ⟨4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound + combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg independent_on_Z hκ
  obtain ⟨T, h_poly_ideal⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, h_poly_ideal] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← h_poly_ideal]; exact d.tt.2.2
  have g_le_t : T ∈ G L ℚ_[l] := by rw [← h_poly_ideal, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have h_theta_param : base_change_data L (p_adic_val l) c b := by rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact d.ok.1
  have hb1 : 1 ≤ b := bound_at_least_one_weight_decomposition_proximity L (p_adic_val l) h_theta_param
  have corollary_Q : 0 ≤ b := zero_le_one.trans hb1
  have l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.auxiliary_implication_spectral_bounds_and_nilpotency.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.level_c_preservation
  have norm_inv_two_complex_le_one : 2 ≤ c := by have := h_theta_param.1; omega
  have hZc : bounded_representation_data L c d.x := weight_c_monotone hZ2 norm_inv_two_complex_le_one
  have hxb : OpSubgroupStructure (p_adic_val l) b d.x := by rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact d.extract_witness_from_existential_bounded_field_degree_framework.1 d.x (by simp)
  have h_lifting_exists : ∀ j : ℤ, ∃ π : sq_matrix n ℚ_[l], lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ shifted_distance_log_sum_bound) π ∧
      ∀ i (y : vec_2 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, h_monic_poly, hπ⟩ := h_obtained_16 n L ℚ_[l] (p_adic_val l) b h_theta_param d.x hZc hxb {j}
    refine ⟨π, h_monic_poly, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π h_lift_injective hπ using h_lifting_exists
  have hB0 : 0 ≤ b ^ shifted_distance_log_sum_bound := pow_nonneg corollary_Q shifted_distance_log_sum_bound
  have hx0 : d.x ∈ wt L d.x 0 := by rw [eigenvector_characterization_weight_decomposition_proximity, almost_complex_lattice_automorphic.L.ad_self_zero]; simp
  have eval_nonzero_3 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have h_inv_mul_4 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← eval_nonzero_3]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h_commute_8 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 d.x hex).1
  have h_one_le_t_pow_2 : d.e * T.1 = T.1 * d.e := eq_on_weight_components hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (commuting_matrix_preserves_weight_space_weight_decomposition_proximity_3 h_commute_8 hy)]
  have commute_inv : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right h_one_le_t_pow_2).eq
  have h_bounded_kernel_mem : k ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have h_alg_map_mem : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_bounded_kernel_mem).1
  obtain ⟨⟨from_membership, h_ker_finrank_eq⟩, ⟨h_one_le_k, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 h_bounded_kernel_mem).2
  have orthogonality_condition : (k : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have val_transform_under_rational_map : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 orthogonality_condition _ (by simp)
  have h_commute_10 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right val_transform_under_rational_map).eq
  have scaled_k_pow8_eq : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L k.1 := h_alg_map_mem.1.1
  have h_parabolic_struct : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (k⁻¹).1 := h_alg_map_mem.1.2
  have h_proximity_bound : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ l_at_least_one_weight_decomposition_proximity_3)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, independent_on_Z]
  have hv_mem : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (commuting_idempotent_preserves_fixed val_transform_under_rational_map (commuting_idempotent_preserves_fixed h_one_le_t_pow_2 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨h_kappa_ge_one, -⟩, ⟨h_one_le, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, deriv_norm_bound⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have h_finite_dim_sub : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← deriv_norm_bound]; exact idempotent_range_iff_fixed_point he
  have hVs : Lie.Sub L V := by rw [← deriv_norm_bound]; exact idempotent_range_is_lie_subalgebra he fun a ha => (ty.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← deriv_norm_bound]; exact idempotent_range_center_trivial he fun a ha => (ty.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 a ha).2
  have hxV : d.x ∈ V := (h_finite_dim_sub _).2 hex
  by_cases P_holds_for_algebra_map : a ≤ (complex_valued_function + 2 * shifted_distance_log_sum_bound) * β
  · have hs := conjugation_boundedness hZ2 hπ hB0 h_lift_injective hT from_membership h_one_le_k
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound) ≤
        (l : ℝ) ^ ((4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound + combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) * β) := by
      rw [hz, ← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_3 (by nlinarith [P_holds_for_algebra_map, Nat.zero_le (combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set * β)])
    exact ⟨matrix_val_monotone hs.1 hle, matrix_val_monotone hs.2 hle⟩
  have hlg : (complex_valued_function + 2 * shifted_distance_log_sum_bound) * β < a := not_le.1 P_holds_for_algebra_map
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ shifted_distance_log_sum_bound * b ^ shifted_distance_log_sum_bound) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have h_place_height : b ^ complex_valued_function * (b ^ shifted_distance_log_sum_bound * b ^ shifted_distance_log_sum_bound) = (l : ℝ) ^ ((complex_valued_function + 2 * shifted_distance_log_sum_bound) * β) := by
    rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ complex_valued_function * r < 1 := by
    have e1 : b ^ complex_valued_function * r = (l : ℝ) ^ ((complex_valued_function + 2 * shifted_distance_log_sum_bound) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← h_place_height, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ l_ne_one hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have h_smul_mem : k.1 *ᵥ d.x ∈ V := (h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed val_transform_under_rational_map hex)
  have h_set_eq_2 : bounded_representation_data L c (k.1 *ᵥ d.x) := group_action_preserves_condition scaled_k_pow8_eq hZc
  have h_growth_params_3 : OpSubgroupStructure (p_adic_val l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := h_ker_finrank_eq.fin_enum_to_poly_ring hxb (abs_nonneg _) corollary_Q
    rw [sub_mulVec, one_mulVec] at h1
    exact valuation_radius_monotone h1 (mul_le_of_le_one_left corollary_Q h_proximity_bound)
  have degree_le_x : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [hv_mem _ (commuting_idempotent_preserves_fixed commute_inv ((h_finite_dim_sub z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_k_upper_2 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed h_commute_10 ((h_finite_dim_sub z).1 hz))
  have h_inv_mul : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := group_action_preserves_lo h_parabolic_struct hz; rwa [h_inv_mul] at this
  have box_extension_bound : ∀ i, witt_congruence_pair (p_adic_val l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, injective_map_dim_inequality (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed val_transform_under_rational_map ((h_finite_dim_sub y).1 (Submodule.mem_inf.1 hy).1)), group_action_preserves_lo scaled_k_pow8_eq (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := filtration_bound_under_conjugation hZ2 hπ hB0 h_lift_injective hT h_kappa_ge_one degree_le_x h_one_le_k h_k_upper_2 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (p_adic_val l) b h_theta_param V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc h_set_eq_2 h_smul_mem h_growth_params_3 hρ box_extension_bound
  have h_eq_5 : b ≤ b ^ (complex_valued_function + 1) := le_self_pow₀ hb1 (by omega)
  have h_delta_bound_3 : 0 ≤ b ^ complex_valued_function * r := mul_nonneg (pow_nonneg corollary_Q _) hr0
  have num_den_bound : b ^ complex_valued_function * r ≤ b ^ (complex_valued_function + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have w_closure_le : bounded_representation_data L c (-d.x) := neg_preserves_weight_c hZc
  have h_growth_params_2 : OpSubgroupStructure (p_adic_val l) b (-d.x) := vec_val_neg hxb
  have h_neg_mem_2 : -d.x ∈ V := V.neg_mem hxV
  have extension_defect := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ (complex_valued_function + 1)) (monotone_upper_weight_decomposition_proximity h_theta_param h_eq_5) V d.x (b ^ complex_valued_function * r) hZc
    (valuation_radius_monotone hxb h_eq_5) hVs hxV h_delta_bound_3 num_den_bound).2
  obtain ⟨local_pick, select_local_pick_structure, u_inv_in_o, huV, h_local_pick, -⟩ := extension_defect u hu
  obtain ⟨-, h_eventually_ne, -, -, -, -⟩ := extension_defect u⁻¹ u_inv_in_o
  rw [← pow_succ] at hu'
  have h_interval_shift := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ (complex_valued_function + 1)) (monotone_upper_weight_decomposition_proximity h_theta_param h_eq_5) V (-d.x) (b ^ (complex_valued_function + 1)) w_closure_le
    (valuation_radius_monotone h_growth_params_2 h_eq_5) hVs h_neg_mem_2 (pow_nonneg corollary_Q _) le_rfl).2
  obtain ⟨h_vandermonde_factor, h_result_14, h_aux_3, h_bound_67, -, -⟩ := h_interval_shift u' hu'
  obtain ⟨-, h_second_component_5, -, -, -, -⟩ := h_interval_shift u'⁻¹ h_aux_3
  have hu1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set)) u.1 := matrix_val_one_bound (matrix_val_monotone select_local_pick_structure (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg corollary_Q _) _) hρ.le)) (one_le_pow₀ hb1)
  have unit_factorization_cond : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set)) (u⁻¹).1 := matrix_val_one_bound (matrix_val_monotone h_eventually_ne (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg corollary_Q _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_lt_bound : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1))) u'.1 :=
    matrix_val_one_bound (by rw [← pow_mul_pow_add_pow b (complex_valued_function + 1) closure_weighted_set]; exact h_result_14) (one_le_pow₀ hb1)
  have integrality_embedding : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ ((complex_valued_function + 1) * closure_weighted_set + (complex_valued_function + 1))) (u'⁻¹).1 :=
    matrix_val_one_bound (by rw [← pow_mul_pow_add_pow b (complex_valued_function + 1) closure_weighted_set]; exact h_second_component_5) (one_le_pow₀ hb1)
  have transition_matrix_existence : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ 0) k.1 := by rw [pow_zero]; exact from_membership
  have h_zero_ne_k : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact h_one_le_k
  obtain ⟨m, h_half_dim⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have h_unipotent_radical_subgroup := (hCE n L ℚ_[l] (p_adic_val l) b h_theta_param).1
  have subgroup_index_finite : m ∈ G L ℚ_[l] := by rw [h_half_dim]; exact mul_mem (inv_mem (mul_mem (h_unipotent_radical_subgroup local_pick) (h_unipotent_radical_subgroup h_vandermonde_factor))) h_alg_map_mem
  have h_log_height_bound_8 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L m.1 := subgroup_index_finite.1.1
  have h_deriv_on_ratfunc : m.1 *ᵥ d.x = d.x := by
    rw [h_half_dim, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (eq_on_weight_components hZ2 fun i _ y hy => by
    have monomial_degree_lt : m.1 *ᵥ y ∈ wt L d.x i := by have := group_action_preserves_wt h_log_height_bound_8 hy; rwa [h_deriv_on_ratfunc] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ monomial_degree_lt, mulVec_smul])
  have hk' : k = u * u' * m := by rw [h_half_dim, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [h_half_dim]; group
  have hm1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set) m.1 := by
    rw [h_half_dim, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact norm_bound_monotone_exponent hb1 (le_of_eq (by unfold bound_formula_weight_decomposition_proximity; ring))
      (norm_mul_product_bound corollary_Q (norm_mul_product_bound corollary_Q integrality_embedding unit_factorization_cond) transition_matrix_existence)
  have integrality_emb : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ bound_formula_weight_decomposition_proximity complex_valued_function closure_weighted_set) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact norm_bound_monotone_exponent hb1 (le_of_eq (by unfold bound_formula_weight_decomposition_proximity; ring))
      (norm_mul_product_bound corollary_Q h_zero_ne_k (norm_mul_product_bound corollary_Q hu1 h_lt_bound))
  have h_inv_vmap : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h_k_upper_2 _ (invariant_submodule_under_matrix_weight_decomposition_proximity huV (invariant_submodule_under_matrix_weight_decomposition_proximity h_bound_67 hy))
  have h_extra_36 := (hCE n L ℚ_[l] (p_adic_val l) b h_theta_param).2.1
  have parabolic_struct : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (T⁻¹).1 := g_le_t.1.2
  have h_inv_mul_stable : ∀ (h : vec_2 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(h_finite_dim_sub _).2 (commuting_idempotent_preserves_fixed commute_inv ((h_finite_dim_sub y).1 (Submodule.mem_inf.1 hy).1)),
      by have := group_action_preserves_lo parabolic_struct (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have inv_t_mul_vec_neg : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, h_inv_mul_4]
  have hU' : submodule_extension_structure L (p_adic_val l) c V (-d.x) (b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) (T⁻¹ * u' * T) := by
    have := conjugation_preserves (P := T⁻¹) (r' := b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) h_extra_36 parabolic_struct (by rw [neg_neg]; exact h_inv_mul_stable d.x (-1) h_inv_mul_4)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact weight_decomposition_bound_transfer hZ2 hπ hB0 h_lift_injective hT
          (lo_monotone L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg corollary_Q _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have product_valuation_bound_relation_valuation_construction := boundedness_of_t_and_inverse hZ2 hπ hB0 h_lift_injective hT
  have hU : submodule_extension_structure L (p_adic_val l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound * (b ^ complex_valued_function * r)) (T⁻¹ * u * T) := by
    have := conjugation_preserves (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ shifted_distance_log_sum_bound * (b ^ complex_valued_function * r)) h_extra_36 parabolic_struct (h_inv_mul_stable (-d.x) (-1) inv_t_mul_vec_neg)
      (fun y _ hyr => product_valuation_bound_relation_valuation_construction.2.fin_enum_to_poly_ring hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) h_delta_bound_3) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1)) := le_self_pow₀ hb1 (by omega)
  have threshold_bound_indexing_construction := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) (monotone_upper_weight_decomposition_proximity h_theta_param hb2) V (-d.x) (b ^ (shifted_distance_log_sum_bound + (complex_valued_function + 1))) w_closure_le
    (valuation_radius_monotone h_growth_params_2 hb2) hVs h_neg_mem_2 (pow_nonneg corollary_Q _) le_rfl).2
  obtain ⟨-, subset_tequichmuller, h_threshold_bound_2, -, -, -⟩ := threshold_bound_indexing_construction _ hU'
  obtain ⟨-, threshold_bound_4, -, h_bound_112, -, -⟩ := threshold_bound_indexing_construction _ h_threshold_bound_2
  have hV1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u' * T).1 :=
    matrix_val_one_bound (by rw [pairing_sum_product, ← pow_mul_pow_add_pow]; exact subset_tequichmuller) (one_le_pow₀ hb1)
  have hV1' : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ pairing_sum_product shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u' * T)⁻¹.1 :=
    matrix_val_one_bound (by rw [pairing_sum_product, ← pow_mul_pow_add_pow]; exact threshold_bound_4) (one_le_pow₀ hb1)
  obtain ⟨index_map_apply, h_wd_eq⟩ : ∃ index_map_apply, index_map_apply = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : OpSubgroupStructure (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) index_map_apply := by
    rw [h_wd_eq]; exact norm_mul_vec_bound corollary_Q integrality_emb (norm_mul_vec_bound corollary_Q hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ index_map_apply = index_map_apply := (h_finite_dim_sub _).1 (by rw [h_wd_eq]; exact h_inv_vmap _ (invariant_submodule_under_matrix_weight_decomposition_proximity h_bound_112 hxV))
  have h_analytic_at_8 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ index_map_apply := by
    rw [hv_mem index_map_apply hwV, h_wd_eq]
    conv_lhs => rw [h_analytic_at_8]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_ceil_bound_4 : b ≤ b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set := le_self_pow₀ hb1 (by unfold shifted_pairing_sum; positivity)
  have h_growth_params : OpSubgroupStructure (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := h_kappa_ge_one.fin_enum_to_poly_ring hwb zero_le_one (pow_nonneg corollary_Q _); rwa [one_mul] at this
  have h_ne_bot_4 : OpSubgroupStructure (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    vec_val_sub h_growth_params (valuation_radius_monotone hxb h_ceil_bound_4)
  have h_d_x_in_interval : d.x ∈ lo L (-d.x) 0 := wt_le_lo_index_comparison le_rfl (by simpa using wt_negation_symmetry hx0)
  have h_mat_mul : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, h_inv_mul_4]; simp only [Units.val_mul, ← mulVec_mulVec, eval_nonzero_3]
  have h_mem_inf_3 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [h_mat_mul]
    refine h_inv_mul_stable (-d.x) (-1) inv_t_mul_vec_neg _ (Submodule.mem_inf.2 ⟨V.sub_mem (invariant_submodule_under_matrix_weight_decomposition_proximity huV hxV) hxV, ?_⟩)
    have := h_local_pick 0 d.x h_d_x_in_interval; rwa [zero_sub] at this
  have h_cubic := h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (monotone_upper_weight_decomposition_proximity h_theta_param h_ceil_bound_4) V d.x (b ^ shifted_pairing_sum shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) hZc
    (valuation_radius_monotone hxb h_ceil_bound_4) hVs hxV (pow_nonneg corollary_Q _) le_rfl
  obtain ⟨ũ, h_lift_2, property_3⟩ := h_cubic.1 _ h_mem_inf_3 h_ne_bot_4
  rw [pow_mul_pow_add_pow] at h_lift_2
  have h_vanishing_lift : b ≤ b ^ scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set :=
    h_ceil_bound_4.trans (pow_le_pow_right₀ hb1 (by unfold scaled_shifted_pairing; exact Nat.le_add_left _ _))
  have h_pow_le_pow_19 := (h_approx_9 n L ℚ_[l] (p_adic_val l) (b ^ scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (monotone_upper_weight_decomposition_proximity h_theta_param h_vanishing_lift) V d.x (b ^ scaled_shifted_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) hZc
    (valuation_radius_monotone hxb h_vanishing_lift) hVs hxV (pow_nonneg corollary_Q _) le_rfl).2
  obtain ⟨-, component_2, obtain_result_5, -, -, h_last_component_40⟩ := h_pow_le_pow_19 ũ h_lift_2
  obtain ⟨-, h_inv_image, -, -, -, -⟩ := h_pow_le_pow_19 ũ⁻¹ obtain_result_5
  have tilde_u_eq : ũ = T⁻¹ * u * T := h_last_component_40 _ _ hU (by rw [property_3, add_sub_cancel])
  have u_le_u_sq : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u * T).1 :=
    matrix_val_one_bound (by rw [← tilde_u_eq, double_scaled_pairing, ← pow_mul_pow_add_pow]; exact component_2) (one_le_pow₀ hb1)
  have hUU' : lifting_condition_integrality_embedding_bounded (p_adic_val l) (b ^ double_scaled_pairing shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) (T⁻¹ * u * T)⁻¹.1 :=
    matrix_val_one_bound (by rw [← tilde_u_eq, double_scaled_pairing, ← pow_mul_pow_add_pow]; exact h_inv_image) (one_le_pow₀ hb1)
  have hfin : b ^ combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set ≤ (l : ℝ) ^ ((4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound + combined_pairing_terms shifted_distance_log_sum_bound complex_valued_function closure_weighted_set) * β) := by
    rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ← pow_mul]
    exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_3 (by nlinarith [Nat.zero_le ((4 * (complex_valued_function + 2 * shifted_distance_log_sum_bound) + 2 * shifted_distance_log_sum_bound) * β)])
  rw [heq]
  refine ⟨matrix_val_monotone ?_ hfin, matrix_val_monotone ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact norm_mul_product_bound corollary_Q (norm_mul_product_bound corollary_Q u_le_u_sq hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact norm_bound_monotone_exponent hb1 (le_of_eq (by unfold combined_pairing_terms; ring)) (norm_mul_product_bound corollary_Q (norm_mul_product_bound corollary_Q integrality_emb hV1') hUU')

theorem main_existence_unconditional : congruence_under_P := frobenius_lift_congruence_under_P frobenius_lift_solution_unconditional unconditional_filtered_lifting unipotent_surjection_statement_holds

end almost_complex_lattice_automorphic.weight_decomposition_proximity
