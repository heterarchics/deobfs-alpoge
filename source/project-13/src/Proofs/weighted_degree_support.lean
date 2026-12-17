import Proofs.supported_ideal_elements
import Proofs.frobenius_lift_filtration
import Proofs.finsupp_weight_bounds
import Proofs.weighted_homogeneous_derivative
import Proofs.derivation_support_vanishing

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem weight_nat_cast_commutes {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem weight_map_domain_formula {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem weight_p_pow_formula {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : grid_index_type (const_fin_fun r (m + 1))) :
    ((weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * degree_2 p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, weighted_sum_additive_in_finsupp, mul_add]
  | single v k =>
    have boolean_component_weight : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, weighted_degree_support.witt_vector_single_valuation, monomial_weight, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at boolean_component_weight ⊢
    rw [← Nat.add_sub_cancel' boolean_component_weight, pow_add]
    field_simp

theorem pow_implication_instance : pow_implication_weighted_degree_support_2 := by
  intro det_bound_divisibility hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ h_delta_le_gamma he third_component_3
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have pm_intertwining : 0 < p ^ m := pow_pos hp0 m
  have h_pow_pos_2 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast pm_intertwining
  set w : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (computable_with_exp_bound K (const_fin_fun r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : grid_index_type (const_fin_fun r (m + 1)) | degree_2 p 1 I ≤ c})
  have all_in_ideal_from_bound : ∀ Q' ∈ U, Q' ∈ ideal_from_degree_bound p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (ideal_from_degree_bound p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact weighted_degree_support.D_in hI Q) hQ'
  have h_all_in_weight_le : ∀ Q' ∈ U, Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : degree_2 p 1 a ≤ γ - degree_2 p 1 I := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hQ ha
      show degree_2 p 1 a ≤ γ
      linarith [weighted_degree_support.weight_one_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : submodule_weight_setup w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
    · have h1 : degree_2 p 1 a ≤ γ := h_all_in_weight_le Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [weight_p_pow_formula, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 h_pow_pos_2.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) pm_intertwining
    · have boolean_component_weight : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel boolean_component_weight]
    · obtain ⟨R, hR, r_nonneg, hRS⟩ := third_component_3
      refine ⟨R, ?_, r_nonneg, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h_delta_le_gamma) pm_intertwining
  have left_kernel_of_one_minus_eps : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ ideal_from_degree_bound p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine weighted_degree_support.monotone_in_c_weighted_homogeneous_derivative_embedding ?_ Q (derivative_preserves_membership_bound (all_in_ideal_from_bound Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (weight_map_domain_formula w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, weight_p_pow_formula, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 h_pow_pos_2]
  obtain ⟨R, r_nonneg, hRS, leading_coeff_in_ideal, h_choose_r⟩ :=
    det_bound_divisibility (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (ideal_from_degree_bound p (c + δ) Q) hfd hlt left_kernel_of_one_minus_eps
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have h_ne_zero_x : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with ht_def
  have hT : 0 < T := by
    rw [ht_def]
    exact_mod_cast Nat.mul_pos hδ pm_intertwining
  have h_a_2 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, ht_def, hwr, ← weight_nat_cast_commutes, Nat.cast_le]
  have hfin : A.Finite := h_a_2 ▸ bounded_weight_finsupp_finite_partition_series_bounds h_ne_zero_x T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => h_a_2 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have h_factorization_4 := finsupp_weight_lower_bound_graded_ideal_witt_constructions h_ne_zero_x hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => h_ne_zero_x v
  have height_product_bound_height_invariance_and_dependence : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have independent_on_Z : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [ht_def]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at h_factorization_4
    exact h_factorization_4.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have log_bound : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [height_product_bound_height_invariance_and_dependence]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) independent_on_Z k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, r_nonneg, by rwa [hrange] at hRS,
      leading_coeff_in_ideal, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast h_choose_r a ha
  rw [weight_p_pow_formula, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show degree_2 p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ h_pow_pos_2
  calc (p : ℝ) ^ m * degree_2 p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left log_bound (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (computable_with_exp_bound K (const_fin_fun r n))}

private theorem property_closed_under_addition_weighted_degree_support {θ : ℝ} {A B : computable_with_exp_bound K (const_fin_fun r n)} (hA : derivative_in_ideal_below_threshold p q θ A)
    (hB : derivative_in_ideal_below_threshold p q θ B) :
    derivative_in_ideal_below_threshold p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem valuation_mul_additivity_weighted_degree_support {s t : ℝ} {A B : computable_with_exp_bound K (const_fin_fun r n)} (hA : derivative_in_ideal_below_threshold p q s A)
    (hB : derivative_in_ideal_below_threshold p q t B) :
    derivative_in_ideal_below_threshold p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [hasse_derivative_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have total_coeff_degree : degree_2 p 1 x.1 + degree_2 p 1 x.2 = degree_2 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, weighted_sum_additive_in_finsupp]
  by_cases h₁ : degree_2 p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem derivative_transfer_ideal_membership_weighted_degree_support_3 : derivative_transfer_ideal_membership_weighted_degree_support_2 := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ ideal_from_degree_bound p c Q, derivative_in_ideal_below_threshold p q δ A := fun A hA I hI =>
    hq (weighted_degree_support.monotone_in_c_weighted_homogeneous_derivative_embedding (by linarith) Q (weighted_degree_support.derivative_shifts_weighted_homogeneous hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : derivative_in_ideal_below_threshold p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          valuation_mul_additivity_weighted_degree_support (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => property_closed_under_addition_weighted_degree_support hx hy
    convert h using 2
    push_cast
    ring

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

variable {σ A : Type} [CommRing A]

private theorem weighted_homogeneous_component_mul_weighted_degree_support (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun image_of_X_in_quotient hxy => ?_
  have hsum : weight w image_of_X_in_quotient.1 + weight w image_of_X_in_quotient.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff image_of_X_in_quotient.1 = 0
  · simp [hx]
  by_cases hy : G.coeff image_of_X_in_quotient.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w image_of_X_in_quotient.1 = m by linarith, show weight w image_of_X_in_quotient.2 = n by linarith]

private theorem weight_support_product_bound [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, exists_orthogonal_nilpotent_element⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, h_min_image⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, weighted_homogeneous_component_mul_weighted_degree_support w F G _ _ exists_orthogonal_nilpotent_element h_min_image c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (exists_orthogonal_nilpotent_element a ha) (h_min_image b hb)

private theorem weight_neg_antisymmetry (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem weight_product_support_bounds_weighted_degree_support_3 : weight_product_support_property := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨weight_support_product_bound w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := weight_support_product_bound (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [weight_neg_antisymmetry] at hle
  linarith

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mv_poly_map_composed_with_quotient (q : Ideal (computable_with_exp_bound K (const_fin_fun r n))) :
    computable_with_exp_bound K (const_fin_fun r n) →+* MvPolynomial (tree_node_tree_pullback_submodule (const_fin_fun r n)) (computable_with_exp_bound K (const_fin_fun r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (frobenius_composition p (const_fin_fun r n) K).toRingHom

private theorem expansion_support_ideal_membership (q : Ideal (computable_with_exp_bound K (const_fin_fun r n))) (F : computable_with_exp_bound K (const_fin_fun r n))
    (I : grid_index_type (const_fin_fun r n)) :
    I ∈ (mv_poly_map_composed_with_quotient p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def newton_polygon_condition_weighted_degree_support (q : Ideal (computable_with_exp_bound K (const_fin_fun r n))) (F : computable_with_exp_bound K (const_fin_fun r n)) : Prop :=
  ∃ I ∈ (mv_poly_map_composed_with_quotient p K q F).support, ∃ a ∈ F.support, degree_2 p 1 I ≤ degree_2 p 1 a / p

theorem main_result_35 : weight_product_support_bounds_implies_irreducible_factor_derivation := by
  intro ext p _ K _ r n q R θ hq hR total_coeff_degree hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : tree_node_tree_pullback_submodule (const_fin_fun r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * monomial_weight p v
  have hw : ∀ a : grid_index_type (const_fin_fun r n), degree_2 p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : computable_with_exp_bound K (const_fin_fun r n), x ≠ 0 → x ∣ R → newton_polygon_condition_weighted_degree_support p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have quotient_group_bound : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (expansion_support_ideal_membership q _ 0).2 ?_, 0, ?_, by simp [degree_2]⟩
      · have hcop : frobenius_composition p (const_fin_fun r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (frobenius_composition p (const_fin_fun r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih bilinear_form_add_left_pointwise_product_bilinear_shift log_height_division_bound
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans log_height_division_bound)
      obtain ⟨a₁, ha₁, ht_result⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans log_height_division_bound)
      unfold derivative_in_ideal_below_threshold at ht_result
      push Not at ht_result
      obtain ⟨I₁, hle₁, hI₁⟩ := ht_result
      rw [← expansion_support_ideal_membership] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_ext_result⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : degree_2 p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 total_coeff_degree) ha
  have hθ : degree_2 p 1 I ≤ θ := by
    calc degree_2 p 1 I ≤ degree_2 p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (expansion_support_ideal_membership q R I).1 hI (hind I hθ)

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem perfect_ring_pth_root_polynomial {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem irreducible_polynomial_nonvanishing_derivative : irreducible_has_nonzero_derivative := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < const_fin_fun r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : tree_node_tree_pullback_submodule (const_fin_fun r n)) 1) F = 0 := h _ rfl
    rw [← weighted_degree_support.derivation_power_frobenius_identity l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    weighted_degree_support.pderiv_zero_implies_divisibility (pderiv_vanishes_if_D_vanishes (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := perfect_ring_pth_root_polynomial F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end bounded_height_framework.weighted_degree_support

end

end
