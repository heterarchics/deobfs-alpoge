module
public import Proofs.valuation_height_bound_2
public import Proofs.bounded_poly_finiteness_3
public import Proofs.height_bound_absolute_values
public import Proofs.g_bounded_iterate_growth
public import Proofs.telescoping_valuation_sums
public import Proofs.weighted_inequality_algebra
public import Proofs.iterate_height_bound
public import Proofs.valuation_ring_homomorphism_6

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace iterate_growth_bounds
open NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

variable {G : ℕ → ℕ}

theorem gt_self_of_growth (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem le_iterate_self (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (gt_self_of_growth hG _).le

theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := gt_self_of_growth hG (G^[i] b); omega

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (le_iterate_self hG t _)

theorem iterate_bound_sum_product (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem iterate_bound_under_domination {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := left_kernel_of_one_minus_eps.2 b
  simp only [Function.iterate_one, iterated_99_composition] at h
  refine le_trans (iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 ?_ le_rfl) h
  have := iterate_growth_bound_growing_function_iteration_bounds left_kernel_of_one_minus_eps.1 99 b
  omega

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : bounded_dependence_with_constant m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem one_is_approximable_at_every_degree {σ : Type} (m : ℕ) : bounded_height_number_field_structure m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem relation_monotone_in_degree_degree_monotonicity_and_splitting {Φ : ω.good_basis_structure_derivation_height_main o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.setup_satisfies_conditions g c U T) : Φ.setup_satisfies_conditions g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, poly_degree_monotone_algebraic_independence_bounding h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => special_inverse_set.evaluation_divisibility_monotone h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨special_inverse_set.evaluation_divisibility_monotone h (hΦ.2.2.2.2.2.2 l).1, fun i => special_inverse_set.evaluation_divisibility_monotone h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem evaluated_ratio_degree_bound {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : bounded_height_number_field_structure m p) : bounded_rational_expression m w (aeval w p) :=
  ⟨p, 1, hp, one_is_approximable_at_every_degree _, by simp, by simp⟩

end iterate_growth_bounds

open NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding iterate_growth_bounds

theorem instance_derivation_height_main : iterate_growth_bounds := by
  intro G G' left_kernel_of_one_minus_eps hT theta_in_nonunits log_ratio_nonneg hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ q_exists ι' _ σ e h_sigma_8 hcard bounded_dependence_10 hNO F _ _ z
    hz V
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  set y := vars_avoiding_subgroup c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have witness_2 : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have r_le_bound : r + 1 ≤ g := by omega
  have eval_denom_bound : Fintype.card γ ≤ g := by omega
  have h_det_norm_lower_bound : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => iterate_bound_under_domination left_kernel_of_one_minus_eps hi g
  have is_match_at : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_ih_result_5 : ∀ m a, m ≤ G' g → bounded_dependence_with_constant m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (special_inverse_set.evaluation_divisibility_monotone hm ha)
  obtain ⟨S₀, s0_exists, h_regulator_bound⟩ := bounded_degree_polynomial_finiteness.finite_set_bounding_special_points hG y hind (G g)
    (witness_2.trans (by simpa using le_iterate_self hG 1 g))
  let S : Finset K := S₀.filter fun u => bounded_dependence_with_constant (G g) y u
  have s_in_sublattice : ∀ u, bounded_dependence_with_constant (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨h_regulator_bound u hu, hu⟩
  have h_encard_le_card : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (s0_exists.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : alg_indep_data_algebraic_independence_bounding := special_inverse_set.phi_to_algebraic_indep_data hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let def_function_map : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have h_choose_12 : ∀ l, bounded_dependence_with_constant g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have eventually_near_zero : ∀ b, ξ b ≠ 0 → ∀ l, bounded_dependence_with_constant (G g) y (ξ l / ξ b) := fun b hb l =>
    special_inverse_set.ratio_algebraically_independent hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, bounded_dependence_with_constant (G^[2] g) y (s b i) := fun b hb i => by
    simpa using special_inverse_set.degree_bound_aeval_2 hT hG hΦ hb (bounded_dependence_10 i)
  have h_extra_34 : size_bound_class.inverse_and_integer_relation_preservation G := hT.1.1
  have h_inv_in_b : ∀ b, ξ b ≠ 0 → ∀ i, bounded_dependence_with_constant (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (h_extra_34 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [is_match_at] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, bounded_dependence_with_constant (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (h_extra_34 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (special_inverse_set.evaluation_divisibility_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl) (hss b hb i)) (h_inv_in_b b hb i₀)).2.1
    rw [is_match_at] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, bounded_dependence_with_constant g y (c' j) := fun j => special_inverse_set.constants_algebraically_independent hΦ j
  have h_theta_transform : size_bound_class.derivation_preserves_bound G := hT.1.2.2.2.2.2.2.2.1
  have h_g_dominates : g ≤ G g := (gt_self_of_growth hG g).le
  have h_dual_deriv_2 : ∀ u ∈ S, ∀ i, bounded_dependence_with_constant (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have h_subset_7 : bounded_dependence_with_constant (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G g) fun j => D (E.y j) := by
      refine ⟨witness_2.trans h_g_dominates, witness_2.trans h_g_dominates, ?_⟩
      rintro (j | t)
      · show bounded_dependence_with_constant (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact divisibility_at_zero_divisibility_degree_wronskian_bound y ((Nat.zero_le g).trans_lt (gt_self_of_growth hG g))
      · exact special_inverse_set.evaluation_divisibility_monotone h_g_dominates ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : bounded_dependence_with_constant (G (G g)) y (Φ.D i u) := h_theta_transform E (G g) D u bounded_submodule_family h_subset_7
    have hinv : bounded_dependence_with_constant (G (G g)) y u⁻¹ := (h_extra_34 E (G g) u u h_subset_7 h_subset_7).2.2.2.1
    have h := (h_extra_34 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => iterate_monotone_teichmuller_lift_construction_3 hG hi le_rfl
  have h_gauge_approx : E.good_tuple_structure_truncated_gauge_approximation m₂ c' :=
    ⟨witness_2.trans (hm₂ 0 (by norm_num)), eval_denom_bound.trans (hm₂ 0 (by norm_num)),
      fun j => special_inverse_set.evaluation_divisibility_monotone (hm₂ 0 (by norm_num)) (hc' j)⟩
  have h_good_tuple_all : ∀ b, ξ b ≠ 0 → ∀ i₀, E.good_tuple_structure_truncated_gauge_approximation m₂ (def_function_map b i₀) := by
    intro b hb i₀
    refine ⟨witness_2.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl)
      have h_g4_le_a : g ≤ G^[4] g := le_iterate_self hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (iterate_bound_sum_product hG h_encard_le_card (hnle.trans h_g4_le_a)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (iterate_bound_sum_product hG (r_le_bound.trans h_g4_le_a) (hcard.trans h_g4_le_a)).1
      have reduction_coordinate_height_dichotomy : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (iterate_bound_sum_product hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact special_inverse_set.evaluation_divisibility_monotone (hm₂ 1 (by norm_num)) (eventually_near_zero b hb l)
      · exact special_inverse_set.evaluation_divisibility_monotone (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact special_inverse_set.evaluation_divisibility_monotone (hm₂ 3 (by norm_num)) (h_dual_deriv_2 p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, def_function_map b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O c_choice h_key_input
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => c_choice _ (hgen a)
    have h_remainder_6 : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 h_remainder_6).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h_lt_length_cons : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (h_key_input (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ q_exists ι' σ bounded_dependence_10 hNO O b hk hb
      (fun l => h_key_input (Sum.inl l)) h_lt_length_cons
    exact hnot (h_key_input (Sum.inr (Sum.inr (⟨u, s_in_sublattice u hu⟩, i))))
  have h_height_bound_13 : height_bound_from_witness G := hT.2.2.2.2.2.1
  obtain ⟨ν, h_one_le_nu, hν, abs_value_bound⟩ := height_bound_absolute_values.height_bound_with_absolute_values hG h_height_bound_13 (G m₂) c' z
    (fun j => (h_ih_result_5 g _ (by simpa using h_det_norm_lower_bound 0 (by norm_num)) (hc' j)).1)
    (fun bp uniform_height_bound_for_large_k kernel_nonzero => (h_ih_result_5 _ _ (show G (G (G^[6] g)) ≤ G' g by rw [is_match_at, is_match_at]; exact h_det_norm_lower_bound 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => special_inverse_set.evaluation_divisibility_monotone
        ((hm₂ 0 (by norm_num)).trans (gt_self_of_growth hG _).le) (hc' l))
        (evaluated_ratio_degree_bound c' uniform_height_bound_for_large_k))).2 kernel_nonzero)
  let B : Type := Option {β : K × Fin Φ.n // bounded_dependence_with_constant g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let f_alg_map : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have approx_z_exists : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (f_alg_map β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (f_alg_map β) := by
    intro v
    let approximation_transfer_3 : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have aeval_in_k0 : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ approximation_transfer_3 := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_zero_maps_zero, map_zero]
    by_cases hP : ∃ p ∈ approximation_transfer_3, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, hq_max⟩ := Finset.exists_max_image approximation_transfer_3 (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have q_in_set := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, special_inverse_set.evaluation_divisibility_monotone (le_iterate_self hG 7 (G g)) (Finset.mem_filter.1 q_in_set).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (hq_max p hp)), fun u hu i => ?_⟩
      by_cases d_is_integral : Φ.D i u = 0
      · rw [house_zero_eq_zero_house_function_and_theta_polynomials u i d_is_integral]; exact (zero_le_one.trans hp1).trans (hq_max p hp)
      · exact hq_max (u, i) (aeval_in_k0 u hu i d_is_integral)
    · push_neg at hP
      refine ⟨none, by simp [f_alg_map], fun u hu i => ?_⟩
      have h1 : v (f_alg_map none) = 1 := by simp [f_alg_map]
      rw [h1]
      by_cases d_is_integral : Φ.D i u = 0
      · rw [house_zero_eq_zero_house_function_and_theta_polynomials u i d_is_integral]; exact zero_le_one
      · exact (hP (u, i) (aeval_in_k0 u hu i d_is_integral)).le
  choose pick h_pick_spec h_pick using approx_z_exists
  have v_le_bound_expr : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (f_alg_map (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (f_alg_map (pick v)))) := by
    intro v
    set μ := v (f_alg_map (pick v)) with mu_def
    have hμ1 : 1 ≤ μ := h_pick_spec v
    have g_ge_one : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (gt_self_of_growth hG m₂)
    have h_log_disc_identity : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have h_log_abs_norm_le : 0 ≤ Real.log (ν v) := Real.log_nonneg (h_one_le_nu v)
    have h_log_nonneg_15 : 0 ≤ Real.log (G m₂) := Real.log_nonneg g_ge_one
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have house_one_le_one_house_function_and_theta_polynomials : z.val (ξ o) = 1 := by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1]; exact chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_preserves_one_algebraic_independence_derivations_2 z
    have corollary_Q : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [house_one_le_one_house_function_and_theta_polynomials, h, map_zero, map_one] at this
      linarith
    have tail_in_ball : ξ b ≠ 0 := fun h => corollary_Q (by rw [h]; exact chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_zero_maps_zero z)
    have hg' : g ≤ G' g := by simpa using h_det_norm_lower_bound 0 (by norm_num)
    have h_mem_z_2 : ξ b ∈ z.A := (h_ih_result_5 g _ hg' (h_choose_12 b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (h_ih_result_5 _ _ (h_det_norm_lower_bound 2 (by norm_num)) (hss b tail_in_ball i)).1
    have scaled_torsion_identity : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have complex_sign_to_zmod2 : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [telescoping_and_valuation_sums.homogeneous_aeval_factorization_telescoping_and_valuation_sums σ (h_sigma_8 i) tail_in_ball]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hsA i) (pow_mem h_mem_z_2 e), chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_preserves_power z h_mem_z_2, map_mul, map_pow]
    have m_pos_x : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos corollary_Q) e
    have log_height_bound : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [scaled_torsion_identity, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg m_pos_x.le]; exact iSup_congr complex_sign_to_zmod2]
      rw [div_mul_cancel_right₀ m_pos_x.ne']
    rw [log_height_bound]
    by_cases kernel_nonzero : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at kernel_nonzero
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [kernel_nonzero, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := kernel_nonzero
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, h_max_image_3⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := h_max_image_3 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_zero_maps_zero z)
    have h_set_eq : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => h_max_image_3 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (h_ih_result_5 _ _ (h_det_norm_lower_bound 3 (by norm_num)) (h_inv_in_b b tail_in_ball i₀)).1
    have norm_sq_eq_x : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (chart_data_matrix_quadratic_forms.weak_weight_structure.val_inverse_on_A z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (def_function_map b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have inverse_in_a_prime : ξ l / ξ b ∈ z.A := (h_ih_result_5 _ _ (h_det_norm_lower_bound 1 (by norm_num)) (by simpa using eventually_near_zero b tail_in_ball l)).1
        have h := chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_preserves_multiplication_algebraic_independence_derivations_2 z inverse_in_a_prime h_mem_z_2
        rw [div_mul_cancel₀ _ tail_in_ball] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos corollary_Q, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, chart_data_matrix_quadratic_forms.weak_weight_structure.valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hsA i) hfA, norm_sq_eq_x, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact h_max_image_3 i (Finset.mem_univ _)
      · exact h_pick v p.1.1 p.1.2 p.2
    have h_sum_le_height : has_basis_decomposition (G m₂) E.y z := fun a ha => hz a (special_inverse_set.evaluation_divisibility_monotone (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact h_det_norm_lower_bound 7 (by norm_num)) ha)
    have main_estimate_applied := theta_in_nonunits E m₂ γ _ c' (def_function_map b i₀) (s b i₀)⁻¹ h_gauge_approx (h_good_tuple_all b tail_in_ball i₀)
      (special_inverse_set.evaluation_divisibility_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl) (h_inv_in_b b tail_in_ball i₀))
      (hint b tail_in_ball i₀ hsK) F z h_sum_le_height v μ (ν v) hμ1 (h_one_le_nu v) hylt (fun a ha h_succ_le_pow_two => hν v a ha h_succ_le_pow_two)
    have h_finrank_nonneg : 0 < v (z.val (s b i₀)⁻¹) := by rw [norm_sq_eq_x]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [h_set_eq, norm_sq_eq_x, map_inv₀]
    rw [hinv]
    have mu_pos : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log h_finrank_nonneg main_estimate_applied.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [h_one_le_nu v]))) mu_pos.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [h_one_le_nu v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log h_finrank_nonneg (main_estimate_applied.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [h_one_le_nu v])) mu_pos.ne', Real.log_pow]
  have hΦ₁ : Φ.setup_satisfies_conditions g₁ c U T := relation_monotone_in_degree_degree_monotonicity_and_splitting (le_iterate_self hG 8 g) hΦ
  have basis_decomp : has_basis_decomposition (G g₁) y z := fun a ha => hz a (special_inverse_set.evaluation_divisibility_monotone (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact h_det_norm_lower_bound 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := log_ratio_nonneg g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z basis_decomp a b'
  have h_sum_log_bound_2 : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (f_alg_map (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (f_alg_map (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      height_sum_diophantine_approximation_framework_2_2 (B := B) f_alg_map (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold height_sum_diophantine_approximation_framework_2_2
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', f_alg_map, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have h_log_eq_2 : Real.log (w.1 (f_alg_map (pick w.1))) = Real.log (w (f_alg_map (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have h_val_scaled_bounded : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have h_sum_bound_18 : normalized_sum_split_places e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (f_alg_map (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (f_alg_map (pick w.1)))) := by
    unfold normalized_sum_split_places
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (v_le_bound_expr v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (v_le_bound_expr w.1).2 (h_val_scaled_bounded w))
  have h_nonzero_conductor : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (f_alg_map (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (f_alg_map (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (f_alg_map (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (f_alg_map (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := abs_value_bound V
  have h_continuous_on : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [is_match_at]; exact h_det_norm_lower_bound 7 (by norm_num)
  have h_iterate : G m₂ = G^[7] g := is_match_at 6
  have h_iter_bound_2 : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have z_sub_x_ne_zero : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (iterate_bound_sum_product hG h_iterate.le (eval_denom_bound.trans (le_iterate_self hG 7 g))).1
    have := Monotone.iterate hG.1 3 z_sub_x_ne_zero
    rwa [← Function.iterate_add_apply] at this
  have shift_two : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (iterate_bound_sum_product hG h_iterate.le ((gt_self_of_growth hG g).trans_le (iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have degree_triple : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have h_g1_le_iterate : G g₁ = G^[9] g := is_match_at 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (iterate_bound_sum_product hG (h_iterate.le.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl)) h_g1_le_iterate.le).2
    have := (iterate_bound_sum_product hG (hp.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl)) h_iter_bound_2).1
    exact this.trans (h_det_norm_lower_bound 12 (by norm_num))
  have square_cubic_bound : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => iterate_monotone_teichmuller_lift_construction_3 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (le_iterate_self hG i b)
    have measurable_g : G m₂ ≤ G^[7] b := h_iterate.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (iterate_bound_sum_product hG (hdb 7) measurable_g).2
    have C0prime_lower_bound : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (iterate_bound_sum_product hG (h_iter_bound_2.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (iterate_bound_sum_product hG (gb 8) (hdb 8)).1
    have h_g_le_iterate_2 : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have n0_cubed_le_n : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (iterate_bound_sum_product hG (up measurable_g (by norm_num)) h_g_le_iterate_2).2
    have t_symm_ij := (iterate_bound_sum_product hG (up x1 (by norm_num)) C0prime_lower_bound).1
    have h_iterate_bound_product := (iterate_bound_sum_product hG t_symm_ij (up n0_cubed_le_n (by norm_num))).1
    exact h_iterate_bound_product.trans (iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) b)
  unfold gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := gluing_data_structure_derivation_height_main.log_discriminant_bound_good_points_derivations F
  have h_extra_39 : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have h_height_nonneg_2 : 0 ≤ ω.restricted_log_height_good_points_derivations fun l => z.val (ξ l) := gluing_data_structure_derivation_height_main.height_nonneg_derivation_height_main ω _
  have h_hc_nonneg : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have strong_approximation : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_first_component_5 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have h_log_le_g : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (gt_self_of_growth hG m₂))).trans (by linarith)
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have valuation_compat_3 : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have h_four_m_le_mu := h_sum_log_bound_2.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left h_log_le_g moller_character_formula).trans (le_mul_of_one_le_right (mul_nonneg moller_character_formula h_first_component_5) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (f_alg_map (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (f_alg_map (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.restricted_log_height_good_points_derivations fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_first_component_5
  have real_inequality_convexity : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast square_cubic_bound) (by linarith)
  have zmod4_eval_ring_hom : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ h_extra_39
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast shift_two
  have etale_lifting_2 : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.restricted_log_height_good_points_derivations fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.restricted_log_height_good_points_derivations fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast degree_triple) (by linarith)
  have invariant_poly_extension : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) strong_approximation
  have valuation_growth_bound : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg valuation_compat_3 moller_character_formula) hL
  have jacobian_wronskian_descent_2 : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.restricted_log_height_good_points_derivations fun l => z.val (ξ l)) := mul_nonneg valuation_compat_3 h_height_nonneg_2
  push_cast at real_inequality_convexity etale_lifting_2
  rw [h_continuous_on] at hν'
  rw [hA, hB, h_nonzero_conductor] at h_sum_bound_18
  linarith [h_sum_bound_18, hν', r1, r2, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent_2]

end valuation_height_bounds_4.derivation_height_main
