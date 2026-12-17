module
public import Proofs.field_extension_transfer
public import Proofs.valuation_ring_hom_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, hx⟩

private theorem bounded_monotone_params {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') : height_bound_exists_diophantine_approximation_framework_2 e' r t :=
  let ⟨H, hH, total_coeff_degree, h_approx_bound_10, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  ⟨H, hH, total_coeff_degree.trans he, h_approx_bound_10, homogeneous_form_eval_diophantine_approximation_main_2⟩

private theorem matrix_degree_monotone {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : auxiliary_structure_system_frame γ s Φ B}
    {g g' : ℕ} (h : system_size_bound g 𝓜) (hg : g ≤ g') : system_size_bound g' 𝓜 :=
  ⟨h.1.trans hg, integrality_degree_monotone_polynomial_homogenization_lift h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => integrality_degree_monotone_polynomial_homogenization_lift (h.2.2.2.2 β) hg⟩

private theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (grow_fun_quadratic_lower_bound hG m)

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact growth_function_lower_bound_b hG _)

private theorem iterate_lift_bounded_by_lift {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 hL.1 hk b).trans (hL.2 b)

private theorem aeval_sum_elim_eq_split_eval {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = ring_hom_from_pq c x f := rfl

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private theorem real_inequality_rho_J_parametrized_height_bounds_3 {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem field_property_lift_preservation : field_prop_lift_preserves_field_extension_transfer_7 := by
  intro G G' hL f_is_additive model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB h_choose_6 hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, ps_val_galois, delta_kernel_prop, hvs, germ_weighted_count, hcomplete, hdl, hW, slope_eq_lambda, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB h_choose_6 hξ
  choose node perm hπ using hfr
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk X.K τ y hS.indep
  have h_inverse_relation : size_bound_class.inverse_and_integer_relation_preservation G := f_is_additive.1
  have bounded_degree_polynomial_representation_height_integrality_etal : size_bound_class.number_field_p_adic_transfer G := f_is_additive.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (ring_hom_from_pq c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let finset_image_xi : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let wronskian_set : Finset X.K := Finset.univ.image fun β => wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ finset_image_xi ∪ wronskian_set
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => iterate_monotone_teichmuller_lift_construction_3 hG hk g
  have valuation_bound_submodule_2 := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at valuation_bound_submodule_2 hN1
  have hinv : bounded_dependence_with_constant (G (G g)) y (ring_hom_from_pq c X.T 𝓜.dl)⁻¹ := by
    refine (bounded_degree_polynomial_representation_height_integrality_etal E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, pred_holds_for_one _, ps_val_galois.2.1, by rw [aeval_sum_elim_eq_split_eval]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact approximation_monotone_in_degree_approximation_ring_operations (hS.size.1 j) (growth_function_lower_bound_b hG g)
      · exact approximation_monotone_in_degree_approximation_ring_operations (hS.size.2.2 i) (growth_function_lower_bound_b hG g)
    · rw [aeval_sum_elim_eq_split_eval, aeval_sum_elim_eq_split_eval, map_one, mul_inv_cancel₀ hdl]
  have det_ratio_eq : ∀ β, bounded_dependence_with_constant (G^[3] g) y (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.lattice_elem_from_scalars (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases wronskian_perm_up_to_sign X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact approximation_monotone_in_degree_approximation_ring_operations (h_inverse_relation E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) = -(v (𝓜.lattice_elem_from_scalars (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (h_inverse_relation E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (h_inverse_relation E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, bounded_dependence_with_constant (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, finset_image_xi, wronskian_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact approximation_monotone_in_degree_approximation_ring_operations (hS.size.1 j) valuation_bound_submodule_2
    · exact approximation_monotone_in_degree_approximation_ring_operations (hS.size.2.2 i) valuation_bound_submodule_2
    · exact approximation_monotone_in_degree_approximation_ring_operations delta_kernel_prop hN1
    · exact approximation_monotone_in_degree_approximation_ring_operations hinv (by simpa using hN2)
    · exact approximation_monotone_in_degree_approximation_ring_operations (hvs f) hN1
    · exact approximation_monotone_in_degree_approximation_ring_operations (h_choose_6 p.1 p.2) valuation_bound_submodule_2
    · exact det_ratio_eq β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : finset_image_xi.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : wronskian_set.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ finset_image_xi) wronskian_set
    have sum_problem_instance_parameters := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) finset_image_xi
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := ps_val_galois.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (growth_function_lower_bound_b hG g)) (hsg.trans (growth_function_lower_bound_b hG g))
    have h_g_dominates := growth_function_lower_bound_b hG g
    have hsq := grow_fun_quadratic_lower_bound hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ finset_image_xi ∪ wronskian_set).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (iterate_lift_bounded_by_lift hL (by norm_num) g),
    fun x hx => approximation_monotone_in_degree_approximation_ring_operations (hsize x hx) (iterate_lift_bounded_by_lift hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc h_extra_7 h_nonneg_prod_3 a b hsum
  have h_iterate_bound_14 : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast growth_function_lower_bound_b hG g₁
  have h_delta_nonneg : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have h_delta_prime_bound : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right h_iterate_bound_14 h_delta_nonneg.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (ideal_of_evaluation_map c) (G g₁) δ C hs germ_weighted_count hcomplete
    (matrix_degree_monotone ps_val_galois (hG.1 hg₁)) h_delta_prime_bound (hC.trans h_iterate_bound_14)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (finrank ℚ F) (G g₁ + g₂) r (by omega) hr'
  have h_det_norm_lower_bound : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := grow_fun_quadratic_lower_bound hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := growth_function_lower_bound_b hG g₂
      nlinarith
    have h3 := iterate_lift_bounded_by_lift hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have h_delta_bound_3 : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have rho_lower_bound : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_det_norm_lower_bound) h_delta_bound_3.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have h_threshold_pos : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have h_inv_f_in_a : (ring_hom_from_pq c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have boolean_component_weight : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have h_witness_25 : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, wronskian_set])
  obtain ⟨unit_in_group, h_elim⟩ := mv_eval_in_subring_polynomial_eliminability z c X.T hc hT 𝓜.dl
  have h_is_unit_eval : ring_hom_from_pq (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_elim]
    intro h0
    have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z unit_in_group h_inv_f_in_a
    rw [mul_inv_cancel₀ hdl, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map c) (z.val ∘ c) := by
    intro f hf
    rw [← (val_aeval_on_A z c hc f).2, (RingHom.mem_ker).1 hf, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have hW' : poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (poly_eval_in_subring z c X.T hc hT ϑ h_threshold_pos 𝓜.W).2, hW, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have h_eval_split_2 : ∀ f, ring_hom_from_pq (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_elim, ← (poly_eval_in_subring z c X.T hc hT ϑ h_threshold_pos (𝓜.el f)).2, ← slope_eq_lambda f, Function.comp_apply,
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations z unit_in_group (boolean_component_weight f)]
  have hj : ∀ β, (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) ∨
      (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = -z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases wronskian_perm_up_to_sign X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (boolean_component_weight _) (h_witness_25 β), h1, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_neg_on_sub z (h_witness_25 β), ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (boolean_component_weight _) (neg_mem (h_witness_25 β)), h1, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have h_place_bound_2 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := fun p β => hw p.1 β
  have h_forall_place : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := fun p β => hw p.1 β
  have h_nilpotent_3 : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : height_sum_diophantine_approximation_framework_2_2 (fun β => (z.val (v (𝓜.lattice_elem_from_scalars β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
      · exact absurd ((h_nilpotent_3 p (b p)).1 h1) h2
      · exact absurd ((h_nilpotent_3 p (b p)).2 h2) h1
      · rfl
  have ball_weighted_finsupp : 1 + Real.log |(discr F : ℝ)| ≤ ρ * J :=
    real_inequality_rho_J_parametrized_height_bounds_3 h_delta_bound_3.le (by linarith [log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg F]) rho_lower_bound hdisc
  have hrel := hF' F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) ball_weighted_finsupp h_t_mem_invariant
    (fun j => real_inequality_rho_J_parametrized_height_bounds_3 h_delta_bound_3.le (height_nonneg_height_reduction_main_theorem _) rho_lower_bound (h_extra_7 j)) (h_nonneg_prod_3 _ (by simp [𝒢, A₃]))
    (fun f => h_nonneg_prod_3 _ (by simp [𝒢, A₄])) h_is_unit_eval hW' h_eval_split_2 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine bounded_monotone_params hrel (he.trans ?_)
  have h2 := iterate_lift_bounded_by_lift hL (k := 2) (by norm_num) g₁
  simpa using h2

end bounded_height_framework.V.algebraic_independence_bounding.Field
