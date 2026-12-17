module
public import Proofs.field_extension_transfer
import Proofs.valuation_ring_hom_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem lt_iterate_self (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem grow_fun_quadratic_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (lt_iterate_self hG _).le

private theorem triple_iterate_lift_bound (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem double_iterate_lift_bound (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem iterate_sum_bound_field_extension_transfer (hG : good_function_structure_probabilistic_independence_bounds G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := grow_fun_quadratic_lower_bound hG (G b)
  have h2 := hG.1 h
  have h3 := lt_iterate_self hG b
  nlinarith

end Bounds

section approximation_condition_weighted_triple_approximation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent a P) : main_estimates_and_descent b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem poly_of_mv_poly_degree_monotone_field_extension_transfer {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : poly_of_mv_poly_bounded_bounded_model_framework a q) : poly_of_mv_poly_bounded_bounded_model_framework b q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, h0⟩

private theorem matrix_degree_monotone {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : auxiliary_structure_system_frame γ s Φ B} (hM : model_bounded_at_level a 𝓜) : model_bounded_at_level b 𝓜 :=
  ⟨hM.1.trans h, poly_degree_monotone_algebraic_independence_bounding h hM.2.1, poly_of_mv_poly_degree_monotone_field_extension_transfer h hM.2.2.1,
    fun f => poly_of_mv_poly_degree_monotone_field_extension_transfer h (hM.2.2.2.1 f), fun β => poly_degree_monotone_algebraic_independence_bounding h (hM.2.2.2.2 β)⟩

private theorem monotonicity_in_exponent {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : height_bound_exists_diophantine_approximation_framework_2 a r t) : height_bound_exists_diophantine_approximation_framework_2 b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem degree_bound_of_one_bounded_complexity_framework {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem aeval_sum_elim_decompose {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = ring_hom_from_pq c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end approximation_condition_weighted_triple_approximation

private theorem height_nonneg_height_bound_algebraic_independence {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem discr_log_bound_field_extension_transfer (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem real_inequality_rho_J_field_extension_transfer {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (left_kernel_of_one_minus_eps : b * x ≤ J) : x ≤ ρ * J := by
  have h_delta_bound_2 : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) h_delta_bound_2) hx,
    mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps h_delta_bound_2]

theorem field_discriminant_holds : field_prop_lift_preserves_field_extension_transfer_7 := by
  intro G G' hGG' f_is_additive model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ h_extra_30
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_threshold_pos, boolean_component_weight, germ_weighted_count, hcomplete, hdl, hW, slope_eq_lambda, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ h_extra_30
  choose node perm hπ using hfr
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := lt_iterate_self hG g
  have hg1 := lt_iterate_self hG (G g)
  have hg2 := lt_iterate_self hG (G (G g))
  have det_ratio_eq : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) = (v (𝓜.lattice_elem_from_scalars (node β)))⁻¹ ∨
      wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) = -(v (𝓜.lattice_elem_from_scalars (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases wronskian_perm_up_to_sign X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have bounded_dependence_2 : bounded_dependence_with_constant (G (G g)) y (ring_hom_from_pq c X.T 𝓜.dl)⁻¹ := by
    refine (f_is_additive.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, degree_bound_of_one_bounded_complexity_framework _, homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2.1, by rwa [aeval_sum_elim_decompose], ?_⟩
    · rcases l with j | i
      · exact monotone_in_degree_parameter_height_bound_implication_chain hg0.le (hS.size.1 j)
      · exact monotone_in_degree_parameter_height_bound_implication_chain hg0.le (hS.size.2.2 i)
    · rw [aeval_sum_elim_decompose, map_one, mul_inv_cancel₀ hdl]
  have h_bounded_dependence_4 : ∀ β, bounded_dependence_with_constant (G (G (G g))) y (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) := by
    intro β
    have hi := (f_is_additive.1 E (G g) _ _ (boolean_component_weight (𝓜.lattice_elem_from_scalars (node β))) (boolean_component_weight (𝓜.lattice_elem_from_scalars (node β)))).2.2.2.1
    rcases det_ratio_eq β with h | h <;> rw [h]
    · exact monotone_in_degree_parameter_height_bound_implication_chain hg2.le hi
    · exact (f_is_additive.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (ring_hom_from_pq c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have q_bracket_bound := grow_fun_quadratic_lower_bound hG g
    have pm_identity := grow_fun_quadratic_lower_bound hG (G g)
    have ev_negation_identity := double_iterate_lift_bound hGG' g
    nlinarith
  have bound_monotone_exponent : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → bounded_dependence_with_constant a y x → bounded_dependence_with_constant (G' g) y x :=
    fun h hx => monotone_in_degree_parameter_height_bound_implication_chain (h.trans (triple_iterate_lift_bound hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, bounded_dependence_with_constant (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact bound_monotone_exponent (by omega) (hS.size.1 j)
    · exact bound_monotone_exponent (by omega) (hS.size.2.2 i)
    · cases t
      · exact bound_monotone_exponent (by omega) bounded_dependence_2
      · exact bound_monotone_exponent (by omega) h_threshold_pos
    · exact bound_monotone_exponent (by omega) (boolean_component_weight f)
    · exact bound_monotone_exponent (by omega) (hξ β i)
    · exact bound_monotone_exponent le_rfl (h_bounded_dependence_4 β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_extra_3 h_remaining_hypothesis a b hsum =>
    ?_⟩
  have h_delta_nonneg : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have h_thousand_le : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (ideal_of_evaluation_map c) (G g + g₁) δ C hs germ_weighted_count hcomplete
    (matrix_degree_monotone (by omega) homogeneous_poly_eval_bound_galois_valuation_analytic_structure) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have h_prod_le_j : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx left_kernel_of_one_minus_eps =>
    real_inequality_rho_J_field_extension_transfer hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (iterate_sum_bound_field_extension_transfer hG (by omega : g ≤ g₂)).trans (triple_iterate_lift_bound hGG' g₂)) left_kernel_of_one_minus_eps
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have h_theta_in_z : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (ring_hom_from_pq c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have h_exists_poly : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨unit_in_group, h_elim⟩ := mv_eval_in_subring_polynomial_eliminability z c X.T hc hT 𝓜.dl
  have h_is_unit_eval_2 : ring_hom_from_pq (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_elim]
    intro h0
    have h1 := valuation_multiplicative_height_bound_algebraic_independence z unit_in_group hinv
    rw [mul_inv_cancel₀ hdl, valuation_one_height_bound_algebraic_independence, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map c) (z.val ∘ c) := by
    intro f hf
    rw [← (valuation_aeval_mem_and_commutes z c hc f).2, (RingHom.mem_ker).1 hf, valuation_zero_height_bound_algebraic_independence]
  have hW' : poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (poly_eval_in_subring z c X.T hc hT ϑ h_theta_in_z 𝓜.W).2, hW, valuation_zero_height_bound_algebraic_independence]
  have h_eval_split_2 : ∀ f, ring_hom_from_pq (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_elim, ← (poly_eval_in_subring z c X.T hc hT ϑ h_theta_in_z (𝓜.el f)).2, ← slope_eq_lambda f, Function.comp_apply,
      valuation_multiplicative_height_bound_algebraic_independence z unit_in_group (h_exists_poly f)]
  have hj : ∀ β, (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) ∨
      (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = -z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases wronskian_perm_up_to_sign X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← valuation_multiplicative_height_bound_algebraic_independence z (h_exists_poly _) (hL β), h1, valuation_one_height_bound_algebraic_independence]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_neg_on_sub z (hL β), ← valuation_multiplicative_height_bound_algebraic_independence z (h_exists_poly _) (neg_mem (hL β)), h1, valuation_one_height_bound_algebraic_independence]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have h_place_bound_2 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := fun p β => hw p.1 β
  have h_forall_place : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := fun p β => hw p.1 β
  have h_nilpotent_2 : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : height_sum_diophantine_approximation_framework_2_2 (fun β => (z.val (v (𝓜.lattice_elem_from_scalars β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold height_sum_diophantine_approximation_framework_2_2
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [h_place_bound_2]
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [h_forall_place]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_nilpotent_2 p (b p)).1 h1) h2
      · exact absurd ((h_nilpotent_2 p (b p)).2 h2) h1
      · rfl
  refine monotonicity_in_exponent (he.trans ((iterate_sum_bound_field_extension_transfer hG hg₁).trans (triple_iterate_lift_bound hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (h_prod_le_j (discr_log_bound_field_extension_transfer F) hdisc) h_t_mem_invariant (fun j => h_prod_le_j (height_nonneg_height_bound_algebraic_independence _) (h_extra_3 j))
    (h_remaining_hypothesis _ (hm (.inr (.inr (.inl true)))))
    (fun f => h_remaining_hypothesis _ (hm (.inr (.inr (.inr (.inl f)))))) h_is_unit_eval_2 hW' h_eval_split_2 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end bounded_height_framework.V.algebraic_independence_bounding.Field
