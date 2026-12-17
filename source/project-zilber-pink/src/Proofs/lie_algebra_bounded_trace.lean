import Proofs.integer_matrix_torus
import Proofs.shimura_zero_set

set_option autoImplicit false
noncomputable section
namespace good_triples_height.ideal_saturation_main_theorems
open Matrix Complex MvPolynomial Filter Topology
open matrix_quadratic_form_bounds theta_series_lie_algebra matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

def lam {a b c : ℕ} (A : Fin a → matrix_over g ℤ) (B : Fin b → is_product_function g r ℤ) (C : Fin c → neighborhood_structure r ℤ) (y : is_product_function g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • make_tuple y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, make_tuple, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, make_tuple, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → matrix_over g ℤ} {β : Fin k₁ → is_product_function g r ℤ} {μ : Fin k₂ → neighborhood_structure r ℤ} {y : is_product_function g r ℝ} {c : neighborhood_structure r ℝ}

theorem integrality_of_lam_components {N q : ℕ} (one_le_y_x : is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • y)) (c1 : is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : is_integer_matrix_shimura_heights_and_zariski_topology ((N : ℝ) • (lam a β μ y x).1) ∧
      is_integer_matrix_shimura_heights_and_zariski_topology (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ is_integer_matrix_shimura_heights_and_zariski_topology (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := is_integer_matrix_shimura_heights_and_zariski_topology.height_sum_le_bounded_arithmetic_instances_3 (fun i => n (.inl i)) a
  have integer_matrix_one := is_integer_matrix_shimura_heights_and_zariski_topology.height_sum_le_bounded_arithmetic_instances_3 (fun i => n (.inr (.inl i))) β
  have total_scale := is_integer_matrix_shimura_heights_and_zariski_topology.height_sum_le_bounded_arithmetic_instances_3 (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • make_tuple y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at integer_matrix_one e2
  rw [eq_sub_of_add_eq e2] at total_scale
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (one_le_y_x.smul (2 * N)).add (integer_matrix_one.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (total_scale.smul (2 * q))).add (one_le_y_x.make_tuple integer_matrix_one) using 1
    simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem existence_bounded_trace_element (h1 : inverse_sq_list) {N Y : ℕ} {X : ℝ} (triangular_action_conditions : (N : ℝ) ≠ 0) {u : matrix_over g ℝ} (z : is_integer_matrix_shimura_heights_and_zariski_topology ((N : ℝ) • u)) (x1 : differential_matrix_data 1 u)
    (c0_prime_bound : ∀ i j, |u i j| ≤ X) (cancellation_mod_three : (Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : triplet_structure g}
    (h : commuting_pair_with_t u τ) : ∃ t : matrix_over g ℤ, anti_commutes_with_J t ∧ gaussian_sum_period_domain.root_data_structure ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change int_matrix_to_real_matrix_quadratic_form_bounds t = _ at ht
  refine ⟨t, coprime_iff_coprime_of_map.1 ?_, ⟨trivial, fun B _ e => commutation_extends_to_A h1 x1 h (smul_right_injective _ triangular_action_conditions ?_)⟩, ?_⟩
  · rw [ht, anti_commutes_with_J, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.closure_transfer_across_spans, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← toR_jacobian_eq, ← toR_preserves_matrix_mul, e, toR_preserves_matrix_mul]
  · have b : ∀ i j, |int_matrix_to_real_matrix_quadratic_form_bounds t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (c0_prime_bound i j) N.cast_nonneg
    have : |(int_matrix_to_real_matrix_quadratic_form_bounds t * int_matrix_to_real_matrix_quadratic_form_bounds t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => product_of_powers_of_two_bound b b i i).trans_eq (nsmul_eq_mul _ _))).trans cancellation_mod_three
    rw [trace_of_squared_matrix_eq] at this
    exact_mod_cast this

theorem polynomial_vanishing_extension (bound_iterated : germ_valuation_axioms) (P : MvPolynomial (coefficient_sum_type g r M) ℂ) (τ : triplet_structure g) (v : is_product_function g r ℝ) (S : triplet_structure r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, scaled_y0 τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ extended_siegel_domain g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (theta_series_lie_algebra.co M (scaled_y0 τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (theta_series_lie_algebra.co M (scaled_y0 τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have analytic : AnalyticOnNhd ℂ (fun z : ℂ => eval (theta_series_lie_algebra.co M (scaled_y0 τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => coefficient_analytic bound_iterated P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [scaled_y0, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem main_lie_algebra_result (f : gaussian_sum_period_domain.Frame) (bound_iterated : germ_valuation_axioms) (m_divisible_by_three : orbit_decomposition_axioms) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (is_product_function g r ℚ)} {L : theta_series_lie_algebra.Sub r}
    {N q Y R : ℕ} {X : ℝ} (triangular_action_conditions : (N : ℝ) ≠ 0) (one_le_y_x : is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • y)) (c1 : is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • c))
    (d1 : ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔩 T → ∃ τ v s, s.IsSymm ∧ (matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ ∧ v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L) ∧
      T = scaled_y0 τ (v + y) (s + real_cast_bound_at_level (c + (2 : ℝ)⁻¹ • make_tuple y v)))
    (d2 : ∀ τ v s, s.IsSymm → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ ∧ v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧ s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L →
      theta_series_lie_algebra.good_sequence_properties 𝔩 (scaled_y0 τ (v + y) (s + real_cast_bound_at_level (c + (2 : ℝ)⁻¹ • make_tuple y v))))
    (a2 : ∀ Y, Y ∈ real_span_lie 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (double_poly_map : ∀ Y, Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (real_span_lie : ∀ x : Fin k₂ → ℝ, real_cast_bound_at_level (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (h_sym_replace : ∀ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L, S.IsSymm)
    (rel : ∀ x τ, matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ → commuting_pair_with_t (lam a β μ y x).1 τ → ∃ T, T = scaled_y0 τ ((lam a β μ y x).2.1 + y)
      (real_cast_bound_at_level (c + (lam a β μ y x).2.2)) ∧ theta_series_lie_algebra.good_sequence_properties 𝔩 T ∧ projection_pair_data ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → differential_matrix_data 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (fin2_to_int_embedding : ∀ e ≤ R, ∀ P : MvPolynomial (coefficient_sum_type g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ vanishing_on_ideal M P) → ∀ x ε, differential_matrix_data ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ vanishing_on_ideal M P)
    (cancellation_mod_three : (Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → triplet_structure (g + r),
      (∀ j, theta_series_lie_algebra.good_sequence_properties 𝔩 (p j) ∧ good_torus_condition (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (coefficient_sum_type g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (theta_series_lie_algebra.co M (p j)) P = 0) → ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔩 T → eval (theta_series_lie_algebra.co M T) P = 0 := by
  have special_mu_set : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (theta_series_lie_algebra.good_sequence_properties 𝔩 T ∧ good_torus_condition (2 * N * q) Y T) ∧
      projection_pair_data (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, c0_prime_bound, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 c0_prime_bound ⊢
    rw [Prod.fst_add, zero_add] at x1 c0_prime_bound
    obtain ⟨z0, integer_matrix_one, total_scale⟩ := integrality_of_lam_components (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) one_le_y_x c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ triangular_action_conditions]; push_cast; rfl)
    obtain ⟨τ, w_of_EE_identity, w_of_WEx_identity⟩ := existence_of_satisfying_element f.complexification_tensor_lift_2 f.gram_det f.block_decomp_2 f.intertwining_data f.saturation_subalgebra_3 f.galois_gl_finite_fiber_4 ((f.lie_decomp g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨w_of_EE_identity.1, t1.2.1, sub_add_cancel (cast_to_complex τ) (cast_to_complex τ₁) ▸ add_mem w_of_EE_identity.2 t1.2.2⟩ w_of_WEx_identity
    have minimum_exponential_sum_implies_zero_derivative := r2.2.1
    rw [Prod.fst_add, zero_add] at minimum_exponential_sum_implies_zero_derivative
    exact ⟨T, ⟨r1, r2.1, existence_bounded_trace_element f.complexification_tensor_lift_2 triangular_action_conditions z0 x1 c0_prime_bound cancellation_mod_three minimum_exponential_sum_implies_zero_derivative, by rw [r2.2.2.1]; exact integer_matrix_one, _, r2.2.2.2, total_scale⟩, r2⟩
  choose p p1 p2 using special_mu_set
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨c0_prime_bound, rfl⟩ := (e2 _).1 h2
  obtain ⟨n0_times_c0_cubed_bound, rfl⟩ := (double_poly_map _).1 h3
  have card_complement_singleton_eq_d := tau_matrix_satisfies_shift f.complexification_tensor_lift_2 h1.1 (fun i j => jacobian_mul_eq τ ▸ (j_filtration_decreasing (trace_bound_entries ((f.complexification_tensor_lift_2 g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine polynomial_vanishing_extension bound_iterated P _ _ _ _ (fun x => (d2 τ _ _ (h_sym_replace _ ((double_poly_map _).2 ⟨_, rfl⟩)) ⟨h1, h2, (double_poly_map _).2 ⟨_, rfl⟩⟩).1) fun delta_le_v0_times_two_pow_T => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim c0_prime_bound delta_le_v0_times_two_pow_T) := ⟨_, rfl⟩
  have g_inverse_lipschitz : (lam a β μ y x).1 = cast_to_complex τ := hx ▸ e1
  obtain ⟨T, eventually_property_c_at_top, -, r2⟩ := rel x τ h1 (by rw [g_inverse_lipschitz]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, abs_le_one_cases⟩ : ∃ ε, differential_matrix_data ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, g_inverse_lipschitz]; exact card_complement_singleton_eq_d⟩
  have bounded_height_and_index_main_implication : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have etale_lifting_2 := fin2_to_int_embedding _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [bounded_height_and_index_main_implication] at etale_lifting_2
  obtain ⟨T', minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := etale_lifting_2 abs_le_one_cases
  have nonzero_weight_existence_main_implication_chains_2 := (projection_pair_data.eq f.complexification_tensor_lift_2 m_divisible_by_three abs_le_one_cases r2 minimum_exponential_sum_implies_zero_derivative).trans eventually_property_c_at_top
  subst nonzero_weight_existence_main_implication_chains_2 hx
  refine Eq.trans (congrArg (fun S => eval (theta_series_lie_algebra.co M (scaled_y0 τ _ S)) P) ?_) fin24_to_fin4_integer_table
  rw [← real_span_lie, real_cast_bound_at_level, real_cast_bound_at_level, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem lam_fst_eq_sum_smul {a b c : ℕ} (A : Fin a → matrix_over g ℤ) (B : Fin b → is_product_function g r ℤ) (C : Fin c → neighborhood_structure r ℤ) (y : is_product_function g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem decrease_epsilon {t : matrix_over g ℝ} {ε δ : ℝ} (h : differential_matrix_data ε t) (h0 : 0 < δ) (e : δ ≤ ε) : differential_matrix_data δ t := by
  simpa using differential_matrix_data.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [anti_commutes_with_J]) (by simp) (by simpa using e)

variable (f : gaussian_sum_period_domain.Frame) (bound_iterated : germ_valuation_axioms) (curve_existence : approximation_growth_bounds.analytic_curve_existence_approximation_growth_bounds) (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (cn : analytic_continuation_principle_good_triples_height)
include f bound_iterated curve_existence G l cn

theorem homogeneous_poly_membership_via_rational_approx {R : ℕ} (lv : OpSubgroupStructure 6 g M) (amf_construction : size_bound_condition_good_triples_height g r M R) (A : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) {𝒯}
    (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {P : MvPolynomial (coefficient_sum_type g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → differential_matrix_data 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : approximation_growth_bounds.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ vanishing_on_ideal M P) {y ε} (hy : differential_matrix_data ε (w + Λ y).1) :
    w + Λ y ∈ vanishing_on_ideal M P := by
  classical
  have k := uniform_ball (Z := {x | w + Λ x ∈ vanishing_on_ideal M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 c0_prime_bound H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact rational_grid_to_full_segment f bound_iterated curve_existence G l cn lv amf_construction A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using membership_line_continuation f l.orbit_decomposition_axioms_2 bound_iterated curve_existence (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (decrease_epsilon (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (decrease_epsilon hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem scaled_product_sum {R : ℕ} (lv : OpSubgroupStructure 6 g M) (amf_construction : size_bound_condition_good_triples_height g r M R) (A : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) {𝒯} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯)
    {𝔩 coset_elem : Lie (g + r)} {q : ℕ} {v₀ : is_product_function g r ℤ} {s₀ : neighborhood_structure r ℤ} (q0 : 0 < q) (q_bracket_bound : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (matrix_conjugate : compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) coset_elem 𝔩) (w : central_element g r ∈ coset_elem)
    (n0 : bounded_rational_submodule (zeta_eval_pair coset_elem).toSubmodule R) (n1 : bounded_rational_submodule (poly_q_is coset_elem) R) (shift_two : bounded_rational_submodule (p_ne_two_jet_integral_uniqueness coset_elem) R) {T₁} (h : theta_series_lie_algebra.good_sequence_properties 𝔩 T₁)
    (hx : ∀ i j, |cast_to_complex (delta_i T₁) i j| ≤ R) : ∃ n q', n ≤ approximation_growth_bounds.E 17 R ∧ 0 < q' ∧ q' ≤ approximation_growth_bounds.E 17 R ∧ ∃ p : Fin n → triplet_structure (g + r),
      (∀ j, theta_series_lie_algebra.good_sequence_properties 𝔩 (p j) ∧ good_torus_condition q' (approximation_growth_bounds.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (coefficient_sum_type g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (theta_series_lie_algebra.co M (p j)) P = 0) → ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔩 T → eval (theta_series_lie_algebra.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties A
  have hr := (Nat.le_add_left r g).trans amf_construction.2
  have m_divisible_by_three := l.orbit_decomposition_axioms_2
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨witt_trunc_lift, d1, d2⟩ := true_case_iff_decomposition f l sc matrix_conjugate w h
  have pm_identity : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have twist_unit : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • map_to_real_x ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |map_to_real_x ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v boolean_component_weight => ⟨⟨v, by ext; simp [map_to_real_x, q0.ne']⟩, fun i j => by
    simpa [map_to_real_x] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ pm_identity)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast boolean_component_weight i j)⟩
  obtain ⟨one_le_y_x, y2⟩ := twist_unit v₀ hv₀
  obtain ⟨c1, c2⟩ := twist_unit s₀ hs₀
  replace sc : (map_to_real_x _).IsSymm := sc.map _
  generalize map_to_real_x ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, map_to_real_x ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, kappa_injective, a, a1, a2⟩ := def_dense_subspace_set n0
  obtain ⟨k₁, matrix_right_inverse, β, e1, e2⟩ := def_dense_subspace_set n1
  obtain ⟨k₂, matrix_left_inverse, μ, m1, double_poly_map⟩ := def_dense_subspace_set shift_two
  replace a2 : ∀ Y, Y ∈ real_span_lie (zeta_eval_pair coset_elem) ↔ _ := a2 ℝ
  have real_span_lie : ∀ x : Fin k₂ → ℝ, real_cast_bound_at_level (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [real_cast_bound_at_level, Matrix.sum_apply]
  have h_sym_replace : ∀ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness coset_elem), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (witt_trunc_lift S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, matrix_quadratic_form_bounds.good_sequence_properties (zeta_eval_pair coset_elem) τ → commuting_pair_with_t (lam a β μ y x).1 τ → ∃ T, T = scaled_y0 τ ((lam a β μ y x).2.1 + y)
      (real_cast_bound_at_level (c + (lam a β μ y x).2.2)) ∧ theta_series_lie_algebra.good_sequence_properties 𝔩 T ∧ projection_pair_data ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (double_poly_map ℂ _).2 ⟨_, (real_span_lie fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (h_sym_replace _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [real_cast_bound_at_level, real_cast_bound_at_level, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := (m_divisible_by_three g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (real_cast_bound_at_level (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (h_sym_replace _ m)) (IsSymm.smul
        ((l.seminorm_axioms_2 g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [k_leq_R_bound, Prod.fst_add, zero_add], card_le_two_pow_T.trans (add_comm _ _), block_matrix_assembly⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, matrix_quadratic_form_bounds.good_sequence_properties (zeta_eval_pair coset_elem) τ ∧ ∀ i j, |cast_to_complex τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : is_product_function g r ℝ) s, delta_i (scaled_y0 τ v s) = τ := fun v s => by ext; simp [delta_i, scaled_y0]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at kappa_injective matrix_right_inverse matrix_left_inverse
  have pair_relation_def := le_refl R
  replace kappa_injective := kappa_injective.trans (approximation_growth_bounds.le_one_of_le_enum hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  replace matrix_right_inverse := matrix_right_inverse.trans (approximation_growth_bounds.le_one_of_le_enum hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  replace matrix_left_inverse := matrix_left_inverse.trans (approximation_growth_bounds.le_one_of_le_enum hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  have io := approximation_growth_bounds.card_sigma_le_bound hR hκ
  have bad_reduction_condition := approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (fin_g_coproduct g) * R + 1 ∧
      K = (1 + Fintype.card (fin_g_coproduct g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have j_invariant_shifted_product : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → differential_matrix_data 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ approximation_growth_bounds.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ approximation_growth_bounds.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ approximation_growth_bounds.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := dot_product_integer_bound (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have double_submodule_via_product := dot_product_integer_bound (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have triple_product_of_t_minus_one_is_zero := dot_product_integer_bound (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • cast_to_complex τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((lam_fst_eq_sum_smul a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have peirce_condition : 0 < K := by rw [K2]; positivity
    have large_bound_formula := tau_matrix_satisfies_shift f.complexification_tensor_lift_2 t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero K2
    refine ⟨e ▸ differential_matrix_data.add (by simpa [K2, K0.ne'] using large_bound_formula.conv large_bound_formula peirce_condition.le le_rfl (by simpa using peirce_condition)) one_pos
      (h_element_is_nilpotent t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 1) hR (by rw [K2, K1]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (double_submodule_via_product i j))).trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 1) hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (triple_product_of_t_minus_one_is_zero i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (product_of_powers_of_two_bound (product_of_powers_of_two_bound (A := transpose _) (fun i k => double_submodule_via_product k i) j_invariant_shifted_product) y2 i j)
          (product_of_powers_of_two_bound (product_of_powers_of_two_bound (A := yᵀ) (fun i k => y2 k i) j_invariant_shifted_product) double_submodule_via_product i j))) (abs_nonneg _))))))).trans
        (approximation_growth_bounds.ninety_nine_le_E_succ (k := 1) hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  clear_value x₀
  clear K2 K1 K0 hξ hx twist_unit
  obtain ⟨Q, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ : ∃ Q, approximation_growth_bounds.E 14 (approximation_growth_bounds.E 2 R) ≤ Q ∧ Q ≤ approximation_growth_bounds.E 16 R := ⟨_, le_rfl, (approximation_growth_bounds.E_add_cancel 14 2 R).le⟩
  have Q_nonneg_diagonal : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono bad_prime_condition)).ne'
  have galois_root_adjoin := approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 R
  have fin2_to_int_embedding := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => homogeneous_poly_membership_via_rational_approx f bound_iterated curve_existence G l cn lv
    ⟨amf_construction.1.trans galois_root_adjoin, amf_construction.2.trans galois_root_adjoin⟩ (A.mono galois_root_adjoin) graded_alg_hom_iterated hP (he.trans galois_root_adjoin) w₀ _ box bad_prime_condition h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ approximation_growth_bounds.E 17 R := approximation_growth_bounds.approximate_function (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := approximation_growth_bounds.up (k := 16) kappa_injective; have := approximation_growth_bounds.up (k := 16) matrix_right_inverse; have := approximation_growth_bounds.up (k := 16) matrix_left_inverse; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  have s2 : 2 * (Q * Q) * q ≤ approximation_growth_bounds.E 17 R := approximation_growth_bounds.approximate_function (k := 16) hR (by have := approximation_growth_bounds.le_R_implies_le_E 16 q_bracket_bound; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  have cancellation_mod_three : (Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * ((Q * Q : ℕ) * approximation_growth_bounds.E 2 R * ((Q * Q : ℕ) * approximation_growth_bounds.E 2 R))) : ℝ) ≤
    approximation_growth_bounds.E 17 R := approximation_growth_bounds.ninety_nine_le_E_succ (k := 16) hR (by have := approximation_growth_bounds.up (k := 16) io; have := approximation_growth_bounds.up (k := 16) (le_refl (approximation_growth_bounds.E 2 R)); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos Q_nonneg_diagonal) q0, s2, main_lie_algebra_result f bound_iterated m_divisible_by_three (Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne') one_le_y_x c1 d1 d2 a2 (e2 ℝ)
    (double_poly_map ℂ) real_span_lie h_sym_replace rel t1 hw box fin2_to_int_embedding cancellation_mod_three⟩

end good_triples_height.ideal_saturation_main_theorems
