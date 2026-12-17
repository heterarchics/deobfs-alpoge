import Proofs.inductive_framework_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open Fintype (card)

private lemma good_seq_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma property_monotone_in_degree_mv_poly_degree_monotonicity {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : bounded_univariate_poly_of_mv g q) (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift (h.2 k) hg⟩

private lemma upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} {g g' : ℕ} (h : is_good_parameter g 𝒜)
    (hg : g ≤ g') : is_good_parameter g' 𝒜 :=
  ⟨integrality_degree_monotone_polynomial_homogenization_lift h.1 hg, property_monotone_in_degree_mv_poly_degree_monotonicity h.2.1 hg, fun f i => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.1 f i) hg,
    fun f => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.2 f) hg⟩

private lemma bound_monotone_in_B_bound_monotone_in_parameter (f_is_additive : degree_function_properties) {γ σ ν ζ φ : Type}
    {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ} {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ}
    (hB : B ≤ B') (h : equal_sums_powers_main.main_estimate_condition 𝒜 I e B δ C r ρ) : equal_sums_powers_main.main_estimate_condition 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((f_is_additive F).2 B).2.2 B' hB).trans hs)

private lemma good_seq_iterated_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := good_seq_lower_bound hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have parameter_y_at_least_one : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have h_zero_set_cover : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have def_delta_weighted_term : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have h_self_of_nhds_2 : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have h_pred : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have reduction_coordinate_height_dichotomy : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono reduction_coordinate_height_dichotomy).trans (up _)

theorem parametrized_bound_main_result : graph_property_chain_with_triviality := by
  intro f_is_additive lift a G G' reduce_polynomial_identity_to_S hsum hbase hdesc H_product_rule γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r _
    hn hna cylinder_indicator himp h_k_le_g hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  obtain ⟨E, k', desc_factor, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := desc_factor.trans (reduce_polynomial_identity_to_S.1.1 (by omega))
  obtain ⟨τ, alg_indep_result, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (upward_closed_field_jacobian_criterion_main_3 hsize (by omega)) (integrality_degree_monotone_polynomial_homogenization_lift alg_indep_result (by
      have := reduce_polynomial_identity_to_S.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.unramified_condition I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, poly_eval_via_split_hom]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → decomposition_existence_property ℬ p n k' e c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM cylinder_indicator hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤ g₂ := by
    simp only [Base, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, h_product_result⟩ := H_product_rule γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (upward_closed_field_jacobian_criterion_main_3 hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  have hG : G g₂ ≤ G' g := (good_seq_iterated_bound reduce_polynomial_identity_to_S.1 g).trans (reduce_polynomial_identity_to_S.2 g)
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE cylinder_indicator hτ hℬ
    (bound_monotone_in_B_bound_monotone_in_parameter f_is_additive hG h_product_result)⟩
  have h_q_pow_le_rho : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) h_q_pow_le_rho.le

end bounded_height_framework.field_jacobian_criterion_main
