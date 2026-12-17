import Proofs.galois_equivariance_proximity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

theorem commuting_element_product {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem inj_on_powers_of_nonroot {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem nat_le_pow_T {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) {a : Type}
def coefficient_true_branch (y : vec_2 D₁.n ℚ_[l]) : vec_2 D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def respects_quadratic_scaling (A : sq_matrix D₁.n ℚ_[l]) (A₀ : sq_matrix D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def compatible_data (y : vec_2 D₁.n ℚ_[l]) (y₀ : vec_2 D.n ℂ) (F₀ : vector_field_and_frame_conditions) : Prop :=
  ∀ σ : fixed_weight_structure, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.direct_sum_decomposition ρ ∧ is_vanishing_on_set F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : sq_matrix D₁.n ℚ_[l]} {A₀ B₀ e₀ : sq_matrix D.n ℂ} {x y h : vec_2 D₁.n ℚ_[l]} {y₀ : vec_2 D.n ℂ} {F₀ : vector_field_and_frame_conditions}
theorem respects_quadratic_scaling.mul (p : respects_quadratic_scaling b v A A₀) (r : respects_quadratic_scaling b v B B₀) : respects_quadratic_scaling b v (A * B) (A₀ * B₀) := by
  unfold respects_quadratic_scaling at *; rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem respects_quadratic_scaling.fin_enum_to_poly_ring (p : respects_quadratic_scaling b v A A₀) (y : vec_2 D₁.n ℚ_[l]) : coefficient_true_branch b v (A *ᵥ y) = A₀ *ᵥ coefficient_true_branch b v y := by
  unfold respects_quadratic_scaling coefficient_true_branch at *; rw [map_submodule_by_linear, mulVec_mulVec, p, mulVec_mulVec]
theorem respects_quadratic_scaling.teichm_ller_lift (p : respects_quadratic_scaling b v A A₀) (r : respects_quadratic_scaling b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.pair_element.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem zero_is_epsilon_equivalent_to_zero : respects_quadratic_scaling b v 0 0 := by unfold respects_quadratic_scaling; rw [zero_ring_subsingleton, Matrix.mul_zero, Matrix.zero_mul]
theorem equiv_of_galois_element {g : algebraic_group_decomposition D₁.n} (h : b.p_adic_field_data g A₀) : respects_quadratic_scaling b v (shifted_finsupp_construction l g).1 A₀ := by unfold respects_quadratic_scaling; rw [decomposition_kappa_map, h.2]
theorem map_zero_approximation_and_galois_equivariance : coefficient_true_branch b v 0 = 0 := by unfold coefficient_true_branch; rw [f_comp_zero, mulVec_zero]
theorem map_sub_approximation_and_galois_equivariance : coefficient_true_branch b v (x - y) = coefficient_true_branch b v x - coefficient_true_branch b v y := by unfold coefficient_true_branch; rw [f_comp_sub, mulVec_sub]
theorem compatible_data.tower_10_pow_100 (p : compatible_data b v y y₀ F₀) {r : ℝ} (height_zero_real : 0 ≤ r) (h : OpSubgroupStructure v.toVal r y₀) : OpSubgroupStructure (p_adic_val l) (l ^ q.factorization l * r) y :=
  kappa_norm_equiv.1 <| norm_bound_vector_galois b height_zero_real fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le height_zero_real, (rho_preserves_norm_vec d).2 h]
theorem compatible_data.level_c_preservation (hε : ε ∈ exists_commute D.L ℂ) (p : compatible_data b v y y₀ F₀) {c : ℕ} (h : bounded_representation_data D.L c y₀) : bounded_representation_data D₁.L c y :=
  (bounded_invariant_under_composition v.κ).1 <| descend_x b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [zero_is_bounded_approximation_and_galois_equivariance c, (bounded_invariant_under_composition ρ).2 h]
theorem ad_equiv_map (hε : ε ∈ exists_commute D.L ℂ) (y : vec_2 D₁.n ℚ_[l]) : respects_quadratic_scaling b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (coefficient_true_branch b v y)) := by
  unfold respects_quadratic_scaling; rw [good_filter]; exact hom b hε (.refl ℂ) _
theorem wt_preservation (hε : ε ∈ exists_commute D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : coefficient_true_branch b v y ∈ wt D.L (coefficient_true_branch b v h) i :=
  intertwiner_preserves_weight_space (hom b hε (.refl ℂ) _) ((weight_space_equiv_under_reindex v.κ).2 m)
theorem compatible_data.span_implies (p : compatible_data b v y y₀ F₀) (y0_in_domain_X : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : algebraic_group_decomposition D₁.n} (u : b.p_adic_field_data δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : degree_bound_transfer D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (shifted_finsupp_construction l δ).1 * k.1 = k.1 * (shifted_finsupp_construction l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * map_ofReal_formula δ.1 = map_ofReal_formula δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine almost_complex_lattice_automorphic.L.ad_L_injective_char_zero D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (group_G_membership.1 g).1, b.pair_element.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← iterated_power_tower_bounded_height_finiteness u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (group_G_membership.1 g).2 _ b.pair_element.2.2.2.2.1, mul_assoc, iterated_power_tower_bounded_height_finiteness c P, mul_assoc]
  have c' : k.1.map v.κ * map_ofReal_formula δ.1 = map_ofReal_formula δ.1 * k.1.map v.κ := by rw [← decomposition_kappa_map (v := v), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, c]
  refine comp_injective_on_functions v.κ ?_
  rw [map_submodule_by_linear, def_symmetric_difference_op b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y0_in_domain_X
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (G_map_ring_hom (σ.symm : ℂ →+* ℂ) (G_map_ring_hom v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← reduction_idempotent σ.symm, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, c'])
  rw [s, mulVec_smul, mulVec_smul, ← map_submodule_by_linear, ← double_map_cancel σ (k.1.map v.κ), ← map_submodule_by_linear, this]

variable (t : partition_data b v e₁)
include t
theorem partition_data.injectivity_of_map_on_fixed (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : coefficient_true_branch b v x = coefficient_true_branch b v y) : x = y := by rw [← p, ← r]; exact t.rational_idempotent_cancel_vector h
theorem partition_data.injectivity_of_equiv_on_fixed (p : e₁ * A = A) (r : e₁ * B = B) (h : respects_quadratic_scaling b v A A₀) (h' : respects_quadratic_scaling b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.is_rational_idempotent_cancel_matrix (h.trans (e ▸ h'.symm))
theorem partition_data.matrix_conjugate (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : compatible_data b v y (coefficient_true_branch b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem partition_data.homogenize_with_none (p : e₁ * A = A) {r : ℝ} (height_zero_real : 0 ≤ r) (h : lifting_condition_integrality_embedding_bounded v.toVal r (b.J' * A.map v.κ)) : lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ q.factorization l * r) A :=
  fun i j => (t.matrix_conjugate (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).tower_10_pow_100 height_zero_real (fun i => h i j) i
variable (hε : ε ∈ exists_commute D.L ℂ)
include hε
theorem partition_data.unit_of_not_dvd {i : ℤ} (p : e₁ *ᵥ y = y) (m : coefficient_true_branch b v y ∈ wt D.L (coefficient_true_branch b v h) i) : y ∈ wt D₁.L h i :=
  weight_space_iff_ad_eigenvalue.2 <| t.injectivity_of_map_on_fixed (by rw [mulVec_mulVec, t.small_nats_distinct_mod_p_private hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(ad_equiv_map hε h).fin_enum_to_poly_ring, weight_space_iff_ad_eigenvalue.1 m]; unfold coefficient_true_branch; rw [f_comp_smul, mulVec_smul, map_intCast]
theorem partition_data.span_implies {g : degree_bound_transfer D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : respects_quadratic_scaling b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ coefficient_true_branch b v y = coefficient_true_branch b v y) :
    g.1 *ᵥ y = y := t.injectivity_of_map_on_fixed (by rw [mulVec_mulVec, (group_G_membership.1 m).2 _ (t.small_nats_distinct_mod_p_private hε), ← mulVec_mulVec, p]) p ((r.fin_enum_to_poly_ring y).trans h)
theorem partition_data.comm_scalar_action_element {δ : algebraic_group_decomposition D₁.n} (u : b.p_adic_field_data δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (coefficient_true_branch b v h)) P = A₀) {k : degree_bound_transfer D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (shifted_finsupp_construction l δ).1 * k.1 = k.1 * (shifted_finsupp_construction l δ).1 := by
  refine commuting_element_product ((group_G_membership.1 g).2 _ (t.small_nats_distinct_mod_p_private hε)) ((group_G_membership.1 (G_map_ring_hom _ u.1)).2 _ (t.small_nats_distinct_mod_p_private hε)) o (.inl (t.is_rational_idempotent_cancel_matrix ?_))
  have p : b.J' * map_ofReal_formula δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (iterated_power_tower_bounded_height_finiteness (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← good_filter, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, (group_G_membership.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : sq_matrix D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, swap_sum_components b (.refl ℂ) ((group_G_membership.1 (G_map_ring_hom v.κ g)).2 _ b.pair_element.2.2.2.2.1)⟩
  rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, decomposition_kappa_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← iterated_power_tower_bounded_height_finiteness r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem partition_data.transfer_relation_c {c c' : ℕ} {E E' : vec_2 D₁.n ℚ_[l]} {P : Prop} (T : weight_decomposition_data D.L c e₀ (coefficient_true_branch b v h) (coefficient_true_branch b v x) (coefficient_true_branch b v E) (coefficient_true_branch b v E') P) (le : c ≤ c')
    (r : respects_quadratic_scaling b v e e₀) (exp_decay_factor : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : weight_decomposition_data D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have bounded_of_succ {y} (h : e *ᵥ y = y) : e₀ *ᵥ coefficient_true_branch b v y = coefficient_true_branch b v y := by rw [← r.fin_enum_to_poly_ring, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ coefficient_true_branch b v y = coefficient_true_branch b v y) : e *ᵥ y = y :=
    t.injectivity_of_map_on_fixed (by rw [mulVec_mulVec, he]) h ((r.fin_enum_to_poly_ring y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : coefficient_true_branch b v y = 0) : y = 0 := t.injectivity_of_map_on_fixed (s1 h) (mulVec_zero _) (p.trans map_zero_approximation_and_galois_equivariance.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.small_nats_distinct_mod_p_private hε, mul_assoc, he]
  have cancellation_mod_three (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (almost_complex_lattice_automorphic.L.M_nonsingular D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.auxiliary_implication_spectral_bounds_and_nilpotency.2.1, mul_assoc, ← transpose_commutes_with_weight_space hε, ← mul_assoc, ← transpose_mul, exp_decay_factor])
  refine ⟨⟨t.injectivity_of_equiv_on_fixed (cancellation_mod_three _) he (r.mul r) r T.auxiliary_implication_spectral_bounds_and_nilpotency.1, matrix_eq_of_map_eq v.κ ?_, fun a p => ⟨t.injectivity_of_equiv_on_fixed (s2 a) (cancellation_mod_three _) ((ad_equiv_map hε a).mul r) (r.mul (ad_equiv_map hε a))
      (T.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 _ (bounded_of_succ p)).1, fun z => nz p ((T.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 _ (bounded_of_succ p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.injectivity_of_equiv_on_fixed (s2 _) (mul_zero _) ((ad_equiv_map hε _).mul r) zero_is_epsilon_equivalent_to_zero (by rw [map_sub_approximation_and_galois_equivariance, r.fin_enum_to_poly_ring, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ map_zero_approximation_and_galois_equivariance), fun z => T.mem.2.2.2.2.2 (z ▸ map_zero_approximation_and_galois_equivariance)⟩,
    ⟨(t.matrix_conjugate hh le_rfl).level_c_preservation hε (bounded_weight_widen T.level_c_preservation.1 le), (t.matrix_conjugate hx le_rfl).level_c_preservation hε T.level_c_preservation.2.1, t.unit_of_not_dvd hε hx T.level_c_preservation.2.2.1, t.unit_of_not_dvd hε hE T.level_c_preservation.2.2.2.1,
      t.unit_of_not_dvd hε hF T.level_c_preservation.2.2.2.2⟩, fun y i k p m m' n => T.scale_factor _ i k (bounded_of_succ p) (wt_preservation hε m) (wt_preservation hε m') (mt (nz p) n),
    fun n => t.unit_of_not_dvd hε hE (T.one n), fun n => ?_⟩
  · rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, map_special_matrix_preserved, transpose_map]
    refine commute_lift b hε fun σ => ?_
    by_cases n : is_pull_family v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [galois_equiv_map_commute b d g, r, factorial_power_bound_inductive_growth_and_conjugacy_bounds, map_invariant_under_equiv b.rat.2.1 g], by rw [← map_special_matrix_preserved ρ, ← transpose_map, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, T.auxiliary_implication_spectral_bounds_and_nilpotency.2.1]⟩
    · exact ⟨0, by rw [t.is_rational_idempotent_iff_matrix_vanishing.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((ad_equiv_map hε a).mul r).teichm_ller_lift (z ▸ zero_is_epsilon_equivalent_to_zero)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, m, ackermann_bound_by_A⟩ := T.two n
    exact ⟨up hx a1, t.unit_of_not_dvd hε hE a2, t.unit_of_not_dvd hε hF a3, t.injectivity_of_map_on_fixed (by rw [mulVec_mulVec, t.small_nats_distinct_mod_p_private hε, ← mulVec_mulVec, hF]) hx
      (((ad_equiv_map hε E).fin_enum_to_poly_ring E').trans a_le_t_minus_invR_times_J_with_Q), m, fun y i p w n => ackermann_bound_by_A _ i (bounded_of_succ p) (wt_preservation hε w) (mt (nz p) n)⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
