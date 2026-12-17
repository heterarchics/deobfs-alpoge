module

public import Proofs.order_dual_integral
public import Proofs.entropy_valuation_growth
import Proofs.tensor_coupling_relation

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.OrderDual

open cone_color_count (Cone poly_functional pairwise_sup_bound subadditive_monotone_functional multiplicative_submultiplicative cone_submultiplicative_closed)

theorem order_dual_fixed_point {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.build_step_result _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.limit_of_bounded_antitone {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.growth_bound_finset_sum p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have h_degree := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have top_val_eq : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have first_map_eq := mul_le_mul_of_nonneg_left top_val_eq (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : growth_class_entropy_decomposition_determinant_2}

noncomputable def ν (O : growth_class_entropy_decomposition_determinant_2) (B : (∀ v, Y v) → ℚ) (U : poly_functional ℚ V) : ℝ :=
  (sInf {J : ℕ | subexponential_approximation O U.f (add_params (constant_on_finset_indicator (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem nu_le_dim {U : poly_functional ℚ V} {J : ℕ} (h : subexponential_approximation O U.f (add_params (constant_on_finset_indicator (A := Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem nu_is_finite (hB : Integral B) (h0 : B ≠ 0) (U : poly_functional ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ subexponential_approximation O U.f (add_params (constant_on_finset_indicator (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | subexponential_approximation O U.f (add_params (constant_on_finset_indicator (A := Fin J) univ) B)})
    ⟨_, subexponential_approximation.integral_subrelation_of_dominates ((basis_element_integral _).add_params hB) (main_implication_framework.open_cover_compatible_family.card U.f h0)⟩⟩

theorem nu_is_monotone_order_dual_approximation (hB : Integral B) (h0 : B ≠ 0) : subadditive_monotone_functional (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := nu_is_finite (O := O) hB h0 U
    exact e ▸ nu_le_dim (hU.approx_le_add_right ((basis_element_integral _).add_params hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := nu_is_finite (O := O) hB h0 (pairwise_sup_bound F)
    obtain ⟨J', e', hG⟩ := nu_is_finite (O := O) hB h0 (pairwise_sup_bound G)
    rw [e, e', ← Nat.cast_add]
    exact nu_le_dim (order_add_fibered_T hB h0 hF hG)
  zero A _ := le_antisymm
    ((nu_le_dim (J := 0) (subexponential_approximation.integral_subrelation_of_dominates ((basis_element_integral _).add_params hB) (zero_dominates _).residue_map_abbrev)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem composition_transitivity {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : subexponential_approximation O S T) (h' : subexponential_approximation O (add_params T U) B) : subexponential_approximation O (add_params S U) B := by
  obtain ⟨q, hq, hU⟩ := integral_scalar_existence U
  have back := approximation_data_structure_inner_product_convergence.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.add_params _ hU).trans hB (h'.approx_le_add_right hB ((approximation_data_structure_inner_product_convergence.id_2 T).add_params (approximation_data_structure_inner_product_convergence.smul _ U)))).approx_le_add_right hB ((approximation_data_structure_inner_product_convergence.id_2 S).add_params back)

def relation_pair_set (O : growth_class_entropy_decomposition_determinant_2) (V : Type) [Fintype V] [DecidableEq V] : Set (ℝ × poly_functional ℚ V × ℝ × poly_functional ℚ V) :=
  {r | ∃ S T : poly_functional ℚ V, subexponential_approximation O S.f T.f ∧ r = (1, S, 1, T)}

theorem nu_inequality_on_pairs (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ relation_pair_set O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := nu_is_finite (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact nu_le_dim (composition_transitivity ((basis_element_integral _).add_params hB) h hU)

theorem integral_monotone_step_inequality {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : poly_functional ℚ V) :
    ν O (power_2 (m + 1) T) (pairwise_sup_bound (power_2 (m + 1) S) * (pairwise_sup_bound T * W)) ≤ ν O (power_2 m T) (pairwise_sup_bound (power_2 m S) * (pairwise_sup_bound S * W)) := by
  obtain ⟨J, e, h⟩ := nu_is_finite (O := O) (hT.power_2 m) (tensor_power_nonzero_in_good_family h0 m) (pairwise_sup_bound (power_2 m S) * (pairwise_sup_bound S * W))
  have hint := (basis_element_integral (A := Fin J) univ).add_params (hT.power_2 (m + 1))
  rw [e]
  refine nu_le_dim (((h.add_params T hT).subrelation_via_subordinate_and_dominates hint ?_).approx_le_add_right hint ?_)
  · exact (tensor_associative_equiv ..).1.residue_map_abbrev.trans ((approximation_data_structure_inner_product_convergence.id_2 _).add_params
      (((approximation_data_structure_inner_product_convergence.id_2 _).add_params (base_case_shift_eq T).2.residue_map_abbrev).trans (power_additive_equiv T m 1).2.residue_map_abbrev))
  · refine approximation_data_structure_inner_product_convergence.sub' (S := add_params (power_2 (m + 1) S) (add_params T W.f)) (T := add_params (add_params (power_2 m S) (add_params S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [add_params, power_2, Fin.prod_univ_succ, Fin.tail]
    ring

theorem extension_exists {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬subexponential_approximation O S T) :
    ∃ φ : poly_functional ℚ V → ℝ, multiplicative_submultiplicative φ ∧ φ (pairwise_sup_bound T) < φ (pairwise_sup_bound S) ∧ ∀ S' T' : poly_functional ℚ V, subexponential_approximation O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, h_integrable_9⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬subexponential_approximation O (power_2 m S) (add_params (constant_on_finset_indicator (A := Fin J) univ) (power_2 m T)) := by
    by_contra! hcon
    exact h (subexponential_approximation.subrelation_via_exponential_bound hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => nu_is_monotone_order_dual_approximation (O := O) (hT.power_2 m) (tensor_power_nonzero_in_good_family h0 m)
  have hC := (cone_submultiplicative_closed (K := ℚ) (V := V)).step_indicator_diff_orthogonal_pair_lattice_steps (relation_pair_set O V)
  obtain ⟨f, hf, f1, hR⟩ := order_dual_fixed_point hC (pairwise_sup_bound S) (pairwise_sup_bound T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (power_2 m T) (pairwise_sup_bound (power_2 m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, nu_inequality_on_pairs (hT.power_2 m) (tensor_power_nonzero_in_good_family h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, left_kernel_of_one_minus_eps⟩ := nu_is_finite (O := O) (hT.power_2 (m + 1)) (tensor_power_nonzero_in_good_family h0 _) (pairwise_sup_bound (power_2 (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, cone_submultiplicative_closed.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => h_integrable_9 _ J m.succ_pos hc left_kernel_of_one_minus_eps)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (integral_monotone_step_inequality S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := subadditive_monotone_functional.span_scaled_image hf.1 f1 (insert (Real.exp η, pairwise_sup_bound T, 1, pairwise_sup_bound S) (relation_pair_set O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.lam_ge_1 T t ht
  have h2 : Real.exp η * φ (pairwise_sup_bound T) ≤ 1 * φ (pairwise_sup_bound S) := H _ (.inl rfl)
  nlinarith

theorem exists_optimal_potential {φ : poly_functional ℚ V → ℝ} (hφ : multiplicative_submultiplicative φ) (infimum_related_value : ∀ S T : poly_functional ℚ V, subexponential_approximation O S.f T.f → φ S ≤ φ T) :
    ∃ F : valuation_class_entropy_decomposition_determinant_2 V, F.cell_lifting_data O ∧ ∀ x : valuation_data_entropy_decomposition_determinant_3 V, F.val x = Real.log (φ (pairwise_sup_bound (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := valuation_class_entropy_decomposition_determinant_2.log_from_psd hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main S y fun v => isEmptyElim v, F.main_conclusion_from_eleven_hypotheses_integral_section_main T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.lam_ge_1 _ t ht)) (infimum_related_value _ _ (h.push y))

theorem domination_from_valuations {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.cell_lifting_data O → F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T id)) : subexponential_approximation O S T := by
  by_contra hcon
  have k_nonneg := push_nonzero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, infimum_related_value⟩ := extension_exists (O := O) (S := push id S) (hT.push id) k_nonneg fun H =>
    hcon ((H.subrelation_via_subordinate_and_dominates hT (main_implication_framework.push_id_equiv_self T)).approx_le_add_right hT (main_implication_framework.push_equiv_self S))
  obtain ⟨F, hF, complex_sign_to_zmod2⟩ := exists_optimal_potential hφ infimum_related_value
  obtain ⟨t, ht⟩ := Function.ne_iff.1 k_nonneg
  have hle := h F hF
  rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.lam_ge_1 _ t ht)) hlt))

end entropy_decomposition_determinant.OrderDual
