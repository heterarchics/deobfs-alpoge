import Proofs.scaled_eigenvalue_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def polynomial_endomorphism (D : Module.End ℝ (indexed_function g ℝ)) : Module.End ℝ (indexed_function g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem polynomial_endo_idempotent (D : Module.End ℝ (indexed_function g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    polynomial_endomorphism D * polynomial_endomorphism D = polynomial_endomorphism D ∧ D * polynomial_endomorphism D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : polynomial_endomorphism D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [polynomial_endomorphism, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [polynomial_endomorphism]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem polynomial_endo_eval (D : Module.End ℝ (indexed_function g ℝ)) (y : indexed_function g ℝ) :
    polynomial_endomorphism D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [polynomial_endomorphism, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem continuous_diagonal_eval {y : matrix_over g ℝ → indexed_function g ℝ} (h : Continuous y) : Continuous fun a => diophantine_approx_class a a (y a) := by
  have h1 : Continuous fun a : matrix_over g ℝ => commutator_kronecker a := (ad_linear_map_simultaneous_diagonalization_lie ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem continuous_polynomial_endo (y : indexed_function g ℝ) : Continuous fun a : matrix_over g ℝ => polynomial_endomorphism (diophantine_approx_class a a) y := by
  simp only [polynomial_endo_eval]
  have h2 := continuous_diagonal_eval (continuous_diagonal_eval (continuous_const (y := y)))
  exact ((continuous_diagonal_eval (continuous_diagonal_eval h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem projection_vanishing {n : ℕ} (x : Fin n → indexed_function g ℝ) (π : Module.End ℝ (indexed_function g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), shift_le_out μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, shift_le_out ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def p_adics_uncountable : indexed_function g ℝ →ₗ[ℝ] (fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_bound_from_integer_independence {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → indexed_function g ℤ) (hx : ∀ i, shift_le_out B (x i)) (hli : LinearIndependent ℝ fun i => int_to_real_matrix (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : shift_le_out μ (∑ i, t i • int_to_real_matrix (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' p_adics_uncountable (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, int_to_real_matrix, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem conjugated_polynomial_endo_bound (γ : multiplicative_submultiplicative g) (a : matrix_over g ℝ) (v : indexed_function g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (fin_g_coproduct g × fin_g_coproduct g))
    (hB : 2 ≤ B) (ha : shift_le_out B a) (bound_iterated : shift_le_out E (kronecker_conjugation_matrix γ)) (k_leq_R_bound : shift_le_out E (kronecker_conjugation_matrix γ⁻¹))
    (h1 : shift_le_out η ((diophantine_approx_class (conjugate_by_gamma_group_action_analytic_solution ℝ γ⁻¹ a) (conjugate_by_gamma_group_action_analytic_solution ℝ γ⁻¹ a) ^ 2) (int_to_real_matrix v))) :
    shift_le_out ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (polynomial_endomorphism (diophantine_approx_class a a) (int_to_real_matrix (kronecker_conjugation_matrix γ * v * kronecker_conjugation_matrix γ⁻¹))) := by
  have h2 : int_to_real_matrix (kronecker_conjugation_matrix γ) * (diophantine_approx_class (conjugate_by_gamma_group_action_analytic_solution ℝ γ⁻¹ a) (conjugate_by_gamma_group_action_analytic_solution ℝ γ⁻¹ a) ^ 2) (int_to_real_matrix v) * int_to_real_matrix (kronecker_conjugation_matrix γ⁻¹) =
      (diophantine_approx_class a a ^ 2) (int_to_real_matrix (kronecker_conjugation_matrix γ * v * kronecker_conjugation_matrix γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← norm_equivariance_of_mul, ← norm_equivariance_of_mul, group_action_inv_left_group_action_estimates, ← cast_mul_2,
      ← cast_mul_2]
  have c1 : shift_le_out E (int_to_real_matrix (kronecker_conjugation_matrix γ)) := entrywise_bound_int_cast_iff.2 bound_iterated
  have c2 : shift_le_out E (int_to_real_matrix (kronecker_conjugation_matrix γ⁻¹)) := entrywise_bound_int_cast_iff.2 k_leq_R_bound
  have h3 := mul_closed_in (mul_closed_in c1 h1) c2
  have one_le_I_one := norm_bound_commutator_sq ha
  rw [← hm] at h3 one_le_I_one
  rw [h2] at h3
  have one_le_two_pow_nat := (((one_le_I_one.mul one_le_I_one).add (norm_bound_one.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [polynomial_endomorphism, ← smul_mul_assoc, Module.End.mul_apply]
  exact one_le_two_pow_nat _ _ h3

theorem preconnected_vanishing_propagation {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → indexed_function g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, shift_le_out ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

open Pointwise in
theorem fourth_main_theorem_result : main_hypothesis_set_4 := by
  intro l1 choice_q_H_pi_bound gram _ scaled_sum_in_span group_property_b_holds g
  obtain ⟨c₁, hs⟩ := scaled_sum_in_span g
  obtain ⟨c₂, hg⟩ := gram ((fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (fin_g_coproduct g × fin_g_coproduct g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := exists_nat_ceil_dominates_power (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ?_⟩
  intro G _ ρ 𝒯 A B η v F hA hB h_intro_126 boolean_component_weight τ hτ left_kernel_of_one_minus_eps h0 hη hw
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, n, w, hn, h_wd_eq, hli, exists_integer_valued_element_sharing_kernel⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB boolean_component_weight fun a ha => by
    have h := h_intro_126 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → indexed_function g ℤ := fun γ => kronecker_conjugation_matrix (ρ false γ) * v * kronecker_conjugation_matrix (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, matrix_rep_one_group_action_estimates, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, kronecker_conjugation_matrix (ρ false γ) * z * kronecker_conjugation_matrix (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, matrix_rep_mul_group_action_estimates, mul_assoc]⟩
  have hW : span_of_integer_set (Set.range y) = Submodule.span ℝ (Set.range fun i => int_to_real_matrix (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := exists_integer_valued_element_sharing_kernel γ (hA' γ)
      rwa [span_of_integer_set, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (diophantine_approx_class (cast_to_complex (τ false)) (cast_to_complex (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (span_of_integer_set (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((group_property_b_holds g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (span_of_integer_set (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [bracket_sub_bilinear, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have etale_lifting_3 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_bound_product := coefficient_bound_from_integer_independence ((hg _ etale_lifting_3).1 n) (fun i => y (w i)) (fun i => bound_mono_real (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ (h_wd_eq i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_bound_product
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => polynomial_endo_idempotent _ (bracket_aa_polynomial_annihilator _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, shift_le_out ε (polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix (y (w i))))) →
      ∀ i, polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix (y (w i))) = 0 := by
    intro τ' hτ'
    refine projection_vanishing _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_bound_product ?_
    · rw [← hW, polynomial_endo_eval]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have g_nonzero_tau := hz τ hτ fun i p q => by
    obtain ⟨L, complexification_tensor_lift_2, hL2, pade_approx_main⟩ := h_wd_eq i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact complexification_tensor_lift_2.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← pade_approx_main, List.prod_inv_reverse]⟩
    rw [map_inv, (equivariance_of_embedding choice_q_H_pi_bound _ (F.mem τ hτ false)).2] at h1
    have h_cc_nonzero : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ (h_wd_eq i)
    refine le_trans (conjugated_polynomial_endo_bound _ _ v hm hB left_kernel_of_one_minus_eps (bound_mono_real bound_iterated hBe) (bound_mono_real k_leq_R_bound hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) h_cc_nonzero).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → triplet_structure g => cast_to_complex (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have cubic_diophantine_bound_for_helper_fn := preconnected_vanishing_propagation F.conn (fun τ' i => polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix (y (w i))))
    (fun i => (continuous_polynomial_endo (int_to_real_matrix (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ g_nonzero_tau
  intro τ' hτ'
  have h2 : polynomial_endomorphism (diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false))) (int_to_real_matrix v) = 0 := by
    have h3 : int_to_real_matrix v ∈ span_of_integer_set (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (cubic_diophantine_bound_for_helper_fn τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]

end matrix_quadratic_form_bounds.number_theoretic_transfer.dvr_uniformizer_order
