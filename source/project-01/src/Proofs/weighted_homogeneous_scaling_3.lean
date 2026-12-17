module

public import Proofs.height_discriminant_bounds_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Module

private theorem weighted_homogeneous_aeval_scaling_weighted_homogeneous_main_theorem {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem weighted_scaling_preserves_ideal_vanishing {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [weighted_homogeneous_aeval_scaling_weighted_homogeneous_main_theorem (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem adjoin_degree_bound_gaussian_theta_transformations {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

private theorem computable_succ_pow_self : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem exists_computable_growth_cone_frame_gaussian_theta_transformations_2 : exists_computable_growth_cone_frame_gaussian_theta_transformations_3 := by
  refine ⟨fun N => (N + 1) ^ N, computable_succ_pow_self, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, theta_equiv, phi_equiv_frame, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have h_q_bound_4 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have h_fourth_component_4 : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨h_pair_9, h_pair_component_2⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : theta_series_zero_linear_term M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_nonneg_expression : h_pair_9 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_pair_component_2, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [h_pair_component_2]
    ext
    simp
  obtain ⟨root_in_subfield, hzs⟩ : ∃ root_in_subfield : 𝒞.θ ⊕ 𝒞.η → ℂ, root_in_subfield = fun u =>
      h_pair_9⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.cone_complex_evaluation theta_equiv (fun j => value j τ) τ u := ⟨_, rfl⟩
  have h_root_comp_eq : root_in_subfield ∘ Sum.inl = i ∘ (y ∘ theta_equiv) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.cone_complex_evaluation, h_pair_component_2, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ h_nonneg_expression _
  have aeval_root_zero : ∀ G ∈ 𝒞.I, aeval root_in_subfield G = 0 := fun G hG => by
    rw [hzs]
    exact weighted_scaling_preserves_ideal_vanishing _ 𝒞.I 𝒞.adjusted_value _ hrel _ hG
  have h_lower_bound_13 : aeval root_in_subfield (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.weighted_homogeneous α
    rw [hzs, weighted_homogeneous_aeval_scaling_weighted_homogeneous_main_theorem hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_nonneg_expression)) hα
  have h_tau_3 : ∀ f, aeval root_in_subfield (𝒞.W f) = h_pair_9⁻¹ ^ 𝒞.k₁ * (c * extended_frame_determinant M τ (phi_equiv_frame f)) := fun f => by
    rw [hzs, weighted_homogeneous_aeval_scaling_weighted_homogeneous_main_theorem (𝒞.is_weighted_homogeneous_2 f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have h_deg : (aeval (R := ℤ) root_in_subfield).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ theta_equiv)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval root_in_subfield (rename Sum.inl P) = i (aeval (y ∘ theta_equiv) P)
    rw [aeval_rename, ring_hom_commutes_with_aeval_gaussian_theta_transformations, h_root_comp_eq]
  have bounded_integral_power_and_root : ∀ j, Polynomial.aeval (root_in_subfield (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ theta_equiv)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) root_in_subfield).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := aeval_root_zero _ (h_q_bound_4 j)
    rw [Polynomial.hom_eval₂, h_deg] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => root_in_subfield (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact bounded_integral_power_and_root j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨root_in_subfield (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have existence_special_eigenvector : i' ∘ 𝒞.cone_combined_map (y ∘ theta_equiv) y' = root_in_subfield := by
    funext u
    rcases u with a | j
    · exact (congrFun h_root_comp_eq a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', theta_equiv, phi_equiv_frame, y', c * h_pair_9⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero h_nonneg_expression)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := adjoin_degree_bound_gaussian_theta_transformations (K := L) (fun j => root_in_subfield (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, bounded_integral_power_and_root j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (h_fourth_component_4 j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, existence_special_eigenvector]
    exact aeval_root_zero G hG
  · intro h
    apply h_lower_bound_13
    rw [← existence_special_eigenvector, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations, h, map_zero]
  · intro f
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, existence_special_eigenvector, h_tau_3 f]
    ring

end bounded_height_framework_2.gaussian_theta_transformations
