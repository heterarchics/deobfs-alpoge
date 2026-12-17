import Proofs.witt_vector_truncation_valuation
import Proofs.witt_vector_norm_levels
import Proofs.iterated_map_product_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2 valuation_axioms_witt_vector_valuation_filtration_2)
open bounded_height_framework.witt_vector_valuation_filtration.witt_vector_norm_level_sets

namespace witt_vector_ideal_bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem valuation_module_product (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (𝔅 : Submodule K S) {a b : ℝ}
    {y y' : S}
    (hy : y ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w a) (hy' : y' ∈ witt_vector_weight_submodule p K (m + 1) w b) :
    y * y' ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w (a + b) := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [mul_assoc] at h
  refine (Submodule.mul_le.2 fun c hc d hd => Submodule.mul_mem_mul hc ?_) h
  exact (Submodule.mul_le.2 fun c hc d hd => level_set_mul hL w hc hd) hd

theorem eval_monomial_in_filter (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {α β : Type} {c : ℕ}
    (a : Matrix α β (WittVector p S)) (ha : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (a i k))
    (b : grid_index_type fun _ : α × β => m + 1) :
    ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ witt_vector_weight_submodule p K (m + 1) w
      ((c : ℝ) * (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : α × β => m + 1) => p ^ v.1.2) b : ℕ) /
          p ^ m) := by
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := hL p K (m + 1) η S w
  have H_product_rule := finsupp_weight_graded_submodule.prod_pow_in_ideal_bound (witt_vector_weight_submodule p K (m + 1) w) h1 hmul
    (fun v : tree_node_tree_pullback_submodule (fun _ : α × β => m + 1) => (a v.1.1.1 v.1.1.2).coeff v.1.2)
    (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev K (fun _ : α × β => m + 1) (fun q => a q.1 q.2) (monomial b 1) =
      b.prod fun v e => (a v.1.1.1 v.1.1.2).coeff v.1.2 ^ e := by
    simp [ev, aeval_monomial]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  refine hmono (le_of_eq ?_) H_product_rule
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

omit [Fact p.Prime] in
theorem weight_column_sum_equality {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (b : grid_index_type fun _ : κ × μ => m + 1) (I : grid_index_type fun _ : μ => m + 1)
    (hcol : ∀ k, ∑ i, level_weight p b (i, k) = level_weight p I k) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × μ => m + 1) => p ^ v.1.2) b =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : μ => m + 1) => p ^ v.1.2) I := by
  rw [← finsupp_weight_graded_submodule.sum_equals_finsupp_weight_finsupp_weight_graded_submodule, ← finsupp_weight_graded_submodule.sum_equals_finsupp_weight_finsupp_weight_graded_submodule, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => hcol k

theorem evaluation_membership_scaled {Γ θ : ℕ} (hL : valuation_axioms_witt_vector_valuation_filtration_2) (hΓ : 2 * m + 2 ≤ Γ)
    (w : η → WittVector p S)
    {κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {c : ℕ}
    (a : Matrix κ μ (WittVector p S)) (ha : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (a i k))
    (b : grid_index_type fun _ : κ × μ => m + 1)
    (I : grid_index_type fun _ : μ => m + 1) (hcol : ∀ k, ∑ i, level_weight p b (i, k) = level_weight p I k)
    (hI : index p m Γ I < θ * p ^ m) :
    ev K (fun _ : κ × μ => m + 1) (fun q => a q.1 q.2) (monomial b 1) ∈ witt_vector_weight_submodule p K (m + 1) w
        ((c * θ : ℕ) : ℝ) := by
  refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ (eval_monomial_in_filter hL w a ha b)
  have hW := finsupp_weight_graded_submodule.weight_bounded_by_index (p := p) (m := m) (Γ := Γ) (by omega) I
  rw [weight_column_sum_equality b I hcol]
  have hle : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : μ => m + 1) => p ^ v.1.2) I : ℝ) ≤
      θ * p ^ m := by
    exact_mod_cast (by omega : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : μ => m + 1) => p ^ v.1.2) I ≤
                         θ * p ^ m)
  have hpos : (0 : ℝ) < p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
                                    positivity
  rw [div_le_iff₀ hpos]
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  push_cast
  linarith

theorem coeff_in_scaled_module (hL : valuation_axioms_witt_vector_valuation_filtration_2) (lin : linear_map_laurent_valuation) {Γ θ c : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    {ι μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (Q : witt_mv_polynomial K (m + 1) ι) (x : tree_lift_data p ι S)
    (ν : Matrix ι μ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
    (hν : ∀ l i, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (ν l i)) (ideal_restriction_norm_bound : main_arithmetic_geometry_results p m Γ θ x Q 𝔅)
    (I : grid_index_type fun _ : μ => m + 1)
    (hI : index p m Γ I < θ * p ^ m) :
    (edge_point p m x ν Q).coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w ((c * θ : ℕ) : ℝ) := by
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K ι μ (by omega)
  rw [(hM' S ν I).2 x Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨-, hcol, hidx⟩ := hM I' I b hb
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ideal_restriction_norm_bound I' (by omega))
    (evaluation_membership_scaled hL hΓ w ν hν b I hcol hI))

theorem factorization_via_invertibles {A : Type} [CommRing A] [Algebra K A] {E₁ E₂ e_sub : Submodule K A}
    {U V U' V' X Y β C N : A}
    (hU : U * U' = 1) (hV : V * V' = 1) (hXY : X * Y = β * U * V)
    (hC : U * C ∈ Submodule.span K {X} * E₁ ⊔ e_sub) (hN : V * N ∈ Submodule.span K {Y} * E₂) :
    ∃ e₁ ∈ E₁, ∃ e₂ ∈ E₂, ∃ b ∈ e_sub, C * N = β * (e₁ * e₂) + b * (U' * N) := by
  obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 hC
  obtain ⟨e₁, he₁, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨e₂, he₂, he⟩ := Submodule.mem_span_singleton_mul.1 hN
  refine ⟨e₁, he₁, e₂, he₂, b, hb, ?_⟩
  linear_combination (-U' * N) * hyb - C * N * hU - U' * X * e₁ * N * hV - U' * X * e₁ * V' * he +
    U' * V' * e₁ * e₂ * hXY + β * e₁ * e₂ * V * V' * hU + β * e₁ * e₂ * hV

theorem le_cubic_bound {ι : Type} [Fintype ι] (κ : monomial_kind ι) {D W : ℕ} (h : κ.bounded_error_term W) :
    κ.monomial_kind_degree D W ≤ D + 1 + W + 3 * (Fintype.card ι * W) := by
  have hs : ∑ l, (κ.e l).natAbs ≤ Fintype.card ι * W := by
    calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : ι, W := Finset.sum_le_sum fun l _ => h.1 l
      _ = Fintype.card ι * W := by simp
  have hk : ∀ i : Fin 3, ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] i ≤
      D + 1 + W + 3 * ∑ l, (κ.e l).natAbs := by
    intro i
    fin_cases i <;> simp <;> omega
  unfold monomial_kind.monomial_kind_degree
  exact (hk κ.kind).trans (by omega)

theorem three_a_sq_le_four_a_cubed {a : ℕ} (h1 : 1 ≤ a) : 3 * (a * a) ≤ 4 * a ^ 3 := by
  have : a * a * 1 ≤ a * a * a := Nat.mul_le_mul_left _ h1
  calc 3 * (a * a) = 3 * (a * a * 1) := by ring
    _ ≤ 3 * (a * a * a) := Nat.mul_le_mul_left _ this
    _ ≤ 4 * a ^ 3 := by ring_nf; omega

theorem four_a_cubed_le_a_fifth_le_a_ten {a : ℕ} (h2 : 2 ≤ a) : 4 * a ^ 3 ≤ a ^ 5 ∧ a ^ 5 ≤ a ^ 10 := by
  refine ⟨?_, Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  have : 4 ≤ a ^ 2 := by nlinarith
  calc 4 * a ^ 3 ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ this
    _ = a ^ 5 := by ring

end witt_vector_ideal_bounds

open witt_vector_ideal_bounds in
theorem main_result_witt_module : witt_vector_ideal_bounds := by
  intro hL lin teichm_ller_lift triangular_map h_intro_15 intro_hypothesis_2 hCD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f
      I hC hΓ hk h_last_component_2 hB
    hI h_mem_t_2 h_g_in_i
  obtain ⟨-, -, -, h_n_component, hσ, -⟩ := hC.lattice_invariant_bounds
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨hxE, -, hE⟩ := hC.elements
  obtain ⟨-, h_good_regime⟩ := hC.structure_property_gamma
  obtain ⟨-, -, h_filter_cond⟩ := h_good_regime f
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, hfr, hβ⟩ := h_filter_cond j
  obtain ⟨⟨-, u', huu', hu'⟩, ⟨boolean_component_weight, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hsize := hC.size
  have h_d_in_adjoin := hC.degree_lt
  have hT : 1 ≤ T := by omega
  have h_mul_le_pow : θ' ≤ k := by omega
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  have hinv : Ring.inverse (z.u (P.shape f).real) = u' := by
    calc Ring.inverse (z.u (P.shape f).real) =
          Ring.inverse (z.u (P.shape f).real) * (z.u (P.shape f).real * u') := by
          rw [huu', mul_one]
      _ = u' := by rw [← mul_assoc, mul_comm (Ring.inverse _), hu, one_mul]
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_deformation : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact predicate_monotone_real_bound hL w (by exact_mod_cast Nat.add_le_add_left
                                                       (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (witt_vector_approximation_mul hL w (hb (i, k)) (witt_vector_approximation_pow hL w hv' (P.σ j k)))
  have zv_pow_eq_one : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.scaled_matrix_column_entry z j = P.pair_adjoin_ratios z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [elimination_data_witt_vector_valuation_filtration_3.scaled_matrix_column_entry, elimination_data_witt_vector_valuation_filtration_3.pair_adjoin_ratios, Matrix.mul_apply, ha]
    calc z.x l * P.param_matrix z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.param_matrix z j l k) := by
          linear_combination (-(z.x l * P.param_matrix z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.param_matrix z j l k * zv_pow_eq_one (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hy : ∀ q, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (z.y j f q) := fun q => hE (some j) f (Sum.inl (Sum.inr q))
  have hch : ∀ l i, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (g + (g + g) : ℕ) (P.pair_adjoin_ratios z j f l i) := fun l i => by
    unfold elimination_data_witt_vector_valuation_filtration_3.pair_adjoin_ratios
    rw [hinv]
    refine witt_vector_approximation_mul hL w (hxE l).1 (predicate_closed_under_addition_witt_vector_predicate_closure hL w ?_ ?_)
    · exact predicate_monotone_real_bound hL w (by exact_mod_cast Nat.le_add_right g g) (hy _)
    · have h := witt_vector_approximation_mul hL w (witt_vector_approximation_mul hL w (norm_int_coe (K := K) hL w 0 ((P.shape f).e l))
          (hy (none, i))) hu'
      simpa using h
  obtain ⟨M, hM, hM'⟩ := lin p m Γ K (Fin (s + r)) (Fin (s + r)) (by omega)
  rw [hcol, (hM' S a I).1 _ z.x (P.pair_adjoin_ratios z j f) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b bm_def => ?_
  obtain ⟨height_bound_bilinear, height_bound_bil, hidx⟩ := hM I' I b bm_def
  rw [show monomial b ((M I' I).coeff b) = (M I' I).coeff b • monomial b (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hN := evaluation_membership_scaled hL hΓ w a h_deformation b I height_bound_bil hI
  have term_ducgwv : (g + g * g) * (θ' + 1) ≤ (g + k + 2) ^ 3 := by
    calc (g + g * g) * (θ' + 1) ≤ ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
      _ = (g + k + 2) ^ 3 := by ring
  have hK := four_a_cubed_le_a_fifth_le_a_ten (a := g + k + 2) (by omega)
  have hright : ∀ d : ℕ, d ≤ (g + k + 2) ^ 5 →
      (edge_point p m z.x (P.pair_adjoin_ratios z j f) Q).coeff I' ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w (d : ℝ) →
      (edge_point p m z.x (P.pair_adjoin_ratios z j f) Q).coeff I' * ev K _ (fun q => a q.1 q.2) (monomial b 1) ∈
        Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
          witt_vector_weight_submodule p K (m + 1) (P.indicator_map z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
        𝔅 * witt_vector_weight_submodule p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ) := by
    intro d hd h_finrank_bound_2
    refine Submodule.mem_sup_right ?_
    have h := valuation_module_product hL w 𝔅 h_finrank_bound_2 hN
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (set_monotone_in_radius_gauss_norm_submodule hL w ?_ hd')) h
    exact_mod_cast (by omega : d + (g + g * g) * (θ' + 1) ≤ 2 * (g + k + 2) ^ 10)
  have hsr : s + r ≤ g + k + 2 := by omega
  have h_le_add : g ≤ g + k + 2 := by omega
  by_cases hlo : index p m Γ I' < θ' * p ^ m
  · refine hright _ ?_ (coeff_in_scaled_module hL lin hΓ Q z.x (P.pair_adjoin_ratios z j f) w 𝔅 hch h_last_component_2 I' hlo)
    calc (g + (g + g)) * θ' ≤ (3 * (g + k + 2)) * (g + k + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * ((g + k + 2) * (g + k + 2)) := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := three_a_sq_le_four_a_cubed (by omega)
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hUc : ∃ i, T * p ^ m ≤ level_weight p I' i
  · obtain ⟨i, hi⟩ := hUc
    have hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        h_intro_15 p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, level_weight p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hC.finite_field_main_approximation.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have h_intro_var_19 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hC.clamped_quantized_step
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := teichm_ller_lift p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + (g + g)) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.pair_adjoin_ratios z j f) w 𝔅 I' i (by omega)
          (by have := hC.g_lt_p; omega) h_intro_var_19 hQ hC.directional_derivative_form_partial_derivative_coefficient_bound hch h_last_component_2 hI'
      (by rwa [Nat.sub_add_cancel hT])
    refine hright _ ?_ h
    calc (g + (g + g)) * ((s + r) * (D + 1)) ≤ (3 * (g + k + 2)) * ((g + k + 2) * (g + k + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsr (by omega))
      _ = 3 * (g + k + 2) ^ 3 := by ring
      _ ≤ 4 * (g + k + 2) ^ 3 := by omega
      _ ≤ (g + k + 2) ^ 5 := hK.1
  by_cases hdc_2 : ∑ i : Fin (s + r) with j.val ≤ i.val,
      level_weight p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m
  · exact hright _ le_rfl (hCD p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f hC hΓ hk h_last_component_2
        hB I' hI' hdc_2)
  simp only [not_exists, not_le] at hUc
  have cons_le_sum_pairs : (z.v (P.shape f).real).coeff 0 ≠ 0 :=
      (divisibility_implies_unit_coeff ⟨boolean_component_weight, v', hvv', hv'⟩).ne_zero
  have exists_lift_with_decomposition : 2 * Finsupp.weight (fun q : tree_node_tree_pullback_submodule (fun _ : Fin (s + r) × Fin (s + r) => m + 1) =>
      q.1.2 * p ^ q.1.2) b <
      p ^ m := by
    have : (θ' + 1) * p ^ m = θ' * p ^ m + p ^ m := by ring
    omega
  have distance_triangle_ineq := triangular_map p m (s + r) j T (P.y j) (P.G j) (Finset.univ.sup (P.σ j)) K S
      (fun q => a q.1 q.2) (z.b j f)
    (z.v (P.shape f).real) (P.σ j) b cons_le_sum_pairs
        (fun q => by rw [ha]; linear_combination z.b j f q * zv_pow_eq_one (P.σ j q.2))
    (fun q hq => house_zero_eq_zero_house_function_and_theta_polynomials q hq) (fun k => Finset.le_sup (Finset.mem_univ k)) exists_lift_with_decomposition
        (fun i => by rw [height_bound_bilinear i]; exact (hUc i).le)
    (fun k => by rw [height_bound_bil k]; exact h_mem_t_2 k) (by simp only [height_bound_bilinear]; exact not_lt.1 hdc_2)
        (by simp only [height_bound_bil]; exact h_g_in_i)
  have hcc := intro_hypothesis_2 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I' hC hΓ hk h_last_component_2 hI'
  have hXY : (∏ l, (z.x l).coeff 0) ^ (D * p ^ m) *
      (∏ i : Fin (s + r) with (j : ℕ) ≤ i.val,
          (z.b j f (i, i)).coeff 0) ^ ((T - 2 * P.y j - 1) * p ^ m) =
      (z.β (some j) f).coeff 0 ^ p ^ m *
          (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).monomial_kind_degree D W * p ^ m) *
        (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) := by
    have h0 := congrArg (fun x => WittVector.constantCoeff x ^ p ^ m) hβ
    simp only [map_mul, map_pow, map_prod, WittVector.constantCoeff_apply] at h0
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← h0, mul_pow, mul_pow]
  have extension_defect : (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).monomial_kind_degree D W * p ^ m) *
      u'.coeff 0 ^ ((P.shape f).monomial_kind_degree D W * p ^ m) = 1 := by
    rw [← mul_pow, unit_inverse_coeff_zero huu', one_pow]
  have hV1 : (z.v (P.shape f).real).coeff 0 ^ (P.G j * p ^ m) * v'.coeff
      0 ^ (P.G j * p ^ m) = 1 := by
    rw [← mul_pow, unit_inverse_coeff_zero hvv', one_pow]
  obtain ⟨e₁, he₁, e₂, he₂, b₁, hb₁, heq⟩ := factorization_via_invertibles extension_defect hV1 hXY hcc distance_triangle_ineq
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
    have h_p_divides : ∀ o : Option (Fin (s + r) × Fin (s + r)),
        coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) (P.indicator_map z (some j) f) ((1 : ℕ) : ℝ)
            (o.elim (z.v (P.shape f).real) (z.b j f)) := by
      intro o
      rcases o with _ | q
      · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map] using norm_generator (K := K) (n := m + 1) hL (P.indicator_map z (some j) f)
            (Sum.inr none)
      · simpa [elimination_data_witt_vector_valuation_filtration_3.indicator_map] using norm_generator (K := K) (n := m + 1) hL (P.indicator_map z (some j) f)
            (Sum.inr (some q))
    have norm_mul_le_2 := norm_bound_under_scaling_witt_vector_norm_level_sets hL (P.indicator_map z (some j) f) _ h_p_divides _ he₂
    refine set_monotone_in_radius_gauss_norm_submodule hL _ ?_ (level_set_mul hL _ he₁ norm_mul_le_2)
    have h_thousand_le := (hσ j).1
    have h_mul_le_10 : (s + r) * T ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul hsr (by omega)
    have hsq := Nat.le_mul_self (g + k + 2)
    have h3 := three_a_sq_le_four_a_cubed (a := g + k + 2) (by omega)
    have h_intro_23 : (k + 2) ^ 10 ≤ (g + k + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    exact_mod_cast (by omega : (k + 2) ^ 10 + 1 * (P.G j + (s + r) * T) ≤ 2 * (g + k + 2) ^ 10)
  · have hu0 : u'.coeff 0 ∈ witt_vector_weight_submodule p K (m + 1) w (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
        hu' 0 (by omega)
    have hU'' := level_set_pow hL w hu0 ((P.shape f).monomial_kind_degree D W * p ^ m)
    have h := valuation_module_product hL w 𝔅 hb₁ (level_set_mul hL w hU'' hN)
    refine (Submodule.mul_le.2 fun c hc d' hd' =>
        Submodule.mul_mem_mul hc (set_monotone_in_radius_gauss_norm_submodule hL w ?_ hd')) h
    have degree_bound_eq := le_cubic_bound (P.shape f) (D := D) (h_n_component f)
    simp only [Fintype.card_sum, Fintype.card_fin] at degree_bound_eq
    have hpg : (P.shape f).monomial_kind_degree D W * g ≤ 4 * (g + k + 2) ^ 3 := by
      have : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
      have hsq := Nat.le_mul_self (g + k + 2)
      have hgg : g * g ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul h_le_add h_le_add
      have h1 : (P.shape f).monomial_kind_degree D W ≤ 4 * ((g + k + 2) * (g + k + 2)) := by omega
      calc (P.shape f).monomial_kind_degree D W * g ≤ 4 * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
            Nat.mul_le_mul h1 h_le_add
        _ = 4 * (g + k + 2) ^ 3 := by ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : (((P.shape f).monomial_kind_degree D W * p ^ m : ℕ) : ℝ) * (g * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) =
        (((P.shape f).monomial_kind_degree D W * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have h_iterate_product_bound_2 : (g + k + 2) ^ 3 ≤ (g + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_poly_bound : 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 10 := by
      have h2 : 2 ≤ (g + k + 2) ^ 5 := le_trans (by norm_num)
          (Nat.pow_le_pow_left (by omega : 2 ≤ g + k + 2) 5)
      calc 2 * (g + k + 2) ^ 5 ≤ (g + k + 2) ^ 5 * (g + k + 2) ^ 5 := Nat.mul_le_mul_right _ h2
        _ = (g + k + 2) ^ 10 := by ring
    exact_mod_cast (by omega :
      (g + k + 2) ^ 10 + ((P.shape f).monomial_kind_degree D W * g + (g + g * g) * (θ' + 1)) ≤ 2 * (g + k + 2) ^ 10)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem predicate_monotone_real_bound (h : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {c c' : ℝ} (hc : c ≤ c')
    {a : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem norm_int_coe (h : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (k : ℤ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (c : ℝ) (k : WittVector p S) :=
  predicate_monotone_real_bound h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem witt_vector_approximation_finset_sum (h : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, coeff_bound_witt_vector_valuation_filtration_2 p K n w (c : ℝ) (f i)) : coeff_bound_witt_vector_valuation_filtration_2 p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using norm_int_coe (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))).1

private theorem predicate_product (h : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {ι : Type} (u : Finset ι)
    (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, coeff_bound_witt_vector_valuation_filtration_2 p K n w (c : ℝ) (f i)) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using norm_int_coe (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c =
        c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp))
        (ih fun k hk => hf k (by simp [hk]))

private theorem witt_congruence_matrix_det (h : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, coeff_bound_witt_vector_valuation_filtration_2 p K n w (c : ℝ) (A a b)) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine witt_vector_approximation_finset_sum h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (norm_int_coe h 0 (Equiv.Perm.sign σ : ℤ))
    (predicate_product h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem adjugate_divisibility_bound_witt_vector_norm_level_sets (h : bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, coeff_bound_witt_vector_valuation_filtration_2 p K n w (c : ℝ) (A a b))
    (i l : ι) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine witt_congruence_matrix_det h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using norm_int_coe (K := K) (w := w) h c 1
    · simpa using norm_int_coe (K := K) (w := w) h c 0
  · exact hA a b
end

theorem main_theorem_part5 : main_theorem_part5_statement := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, det_bound_divisibility⟩ := hc.units
  obtain ⟨slope_eq_lambda, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.param_matrix z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, h_comp_witness⟩ := (det_bound_divisibility j).1
  choose x' hx' h_second_component using fun l => (hx l).2
  have hC : P.scaled_matrix_column_entry z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [elimination_data_witt_vector_valuation_filtration_3.scaled_matrix_column_entry, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have factorization_eq_2 : ∀ a b, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, elimination_data_witt_vector_valuation_filtration_3.param_matrix]
    split_ifs
    · exact (slope_eq_lambda _).2 _
    · simpa using norm_int_coe (K := K) (w := w) (n := m + 1) h g 1
    · simpa using norm_int_coe (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'),
        Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
          mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv,
          Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := adjugate_divisibility_bound_witt_vector_norm_level_sets (n := m + 1) h F g factorization_eq_2 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ h_comp_witness hadj) (h_second_component l)
    refine predicate_monotone_real_bound h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end bounded_height_framework.witt_vector_valuation_filtration

end
