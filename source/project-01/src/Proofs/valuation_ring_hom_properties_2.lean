import Proofs.valuation_wronskian_implications

open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.extended_scheme_height_properties NumberField Module

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_ring_hom_properties_2_2

section Point

variable {K F : Type} [Field K] [Field F]

theorem val_agrees_with_phi_height_bound_roth_theorem_2 (z : pointed_stalk_hom K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

theorem valuation_additive_height_bound_algebraic_independence (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem valuation_val_mul (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem val_phi_one (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem algebraMap_mem_A (z : pointed_stalk_hom K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have ratio_le_sum_cross := hk a
    simp only [pointed_stalk_hom.val, h, ↓reduceDIte] at ratio_le_sum_cross
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp ratio_le_sum_cross.symm)

theorem valuation_val_aeval {σ : Type} (z : pointed_stalk_hom K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨algebraMap_mem_A z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [valuation_additive_height_bound_algebraic_independence z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [valuation_val_mul z hP.1 (hx i), hP.2]⟩

end Point

theorem aeval_smul_homogeneous_valuation_ring_hom_properties_8 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : cone_data_transcendence_cone_existence k K} (Δ : delta_structure Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem delta_invariant_under_smul (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.height_bound_condition_delta_valuation_conditions (r • y) w ↔ Δ.height_bound_condition_delta_valuation_conditions y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [aeval_smul_homogeneous_valuation_ring_hom_properties_8 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [delta_structure.height_bound_condition_delta_valuation_conditions, key]

theorem delta2_invariant_under_smul (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.bad_valuation_sum (r • y) = Δ.bad_valuation_sum y := by
  unfold delta_structure.bad_valuation_sum
  congr 1
  funext w
  rw [delta_invariant_under_smul Δ y hr w]

theorem delta2_nonneg (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.bad_valuation_sum y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end bounded_height_framework_2.schneider_transcendence_height.valuation_ring_hom_properties_2_2

namespace bounded_height_framework_2.schneider_transcendence_height

open valuation_ring_hom_properties_2_2

theorem asymptotic_height_bound_implies_height_inequality : implies_schneider_transcendence_height_2 := by
  intro hap h_alg_bound k K _ _ _ _ Y Δ p m e τ f q c last_component_3 hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (delta2_nonneg Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f last_component_3 ε hε
  obtain ⟨G, g, h_extra_prop_2, gz_nonzero, hG⟩ := h_alg_bound k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, h_extra_prop_2, gz_nonzero, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy h_y_property_2 => ?_⟩
  obtain ⟨z, hypothesis_z, null_space_span_bound_bounded_integral_element, hzx⟩ := hG F y hy h_y_property_2
  have hermitian_matrix_eq : c ∈ z.A := hypothesis_z c (by simp)
  have inv_in_a : c⁻¹ ∈ z.A := hypothesis_z _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => hypothesis_z _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have h_eval_pair : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [h_eval_pair, h0, zero_smul]
  have coeff_complex_height_bound : z.val c ≠ 0 := by
    intro h
    have ratio_le_sum_cross := valuation_val_mul z hermitian_matrix_eq inv_in_a
    rw [mul_inv_cancel₀ hc, val_phi_one, h, zero_mul] at ratio_le_sum_cross
    exact one_ne_zero ratio_le_sum_cross
  have hq_mem : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [h_eval_pair, aeval_smul_homogeneous_valuation_ring_hom_properties_8 (hq i).1, ← (valuation_val_aeval z null_space_span_bound_bounded_integral_element Y.x hxA (q i)).2, (hq i).2,
      valuation_val_mul z hermitian_matrix_eq (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hq_mem, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) coeff_complex_height_bound), h_eval_pair,
    delta2_invariant_under_smul Δ _ height_of_finite_family_nonneg]
  exact hC F hd z (fun a ha => hypothesis_z a (by simp [ha])) null_space_span_bound_bounded_integral_element

end bounded_height_framework_2.schneider_transcendence_height
