module
public import Proofs.derivation_height_basis
public import Proofs.height_finite_place_bounds
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuations_heights
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

section val
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem val_additive_on_A_height_and_valuation_bounds {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y + y') = z.val y + z.val y' := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos hy, dif_pos hy', dif_pos (z.A.add_mem hy hy')]
  rw [← map_add]
  rfl

theorem valuation_preserves_multiplication_algebraic_independence_derivations_2 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos hy, dif_pos hy', dif_pos (z.A.mul_mem hy hy')]
  rw [← map_mul]
  rfl

theorem valuation_preserves_one_algebraic_independence_derivations_2 : z.val 1 = 1 := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos z.A.one_mem]
  exact map_one z.φ

theorem val_inverse_on_A {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hy hy', mul_inv_cancel₀ h0, valuation_preserves_one_algebraic_independence_derivations_2]
  exact eq_inv_of_mul_eq_one_right h1

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 [Algebra k K] [Algebra k F]
    (hk : ∀ c : k, algebraMap k K c ∈ z.A ∧ z.val (algebraMap k K c) = algebraMap k F c)
    {n : Type} (y : n → K) (hy : ∀ l, y l ∈ z.A) (p : MvPolynomial n k) :
    aeval y p ∈ z.A ∧ z.val (aeval y p) = aeval (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [aeval_C] using hk c
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, val_additive_on_A_height_and_valuation_bounds z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hy l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hp.1 (hy l), hp.2]

theorem valuation_divisor_inverse_in_ring {n : Type} [Algebra k K] (ξ : n → K) (hA : ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A)
    {q a : MvPolynomial n k} (hq : (aeval ξ q)⁻¹ ∈ z.A) (block_sign_matrix : a ∣ q) (h0 : aeval ξ q ≠ 0) :
    (aeval ξ a)⁻¹ ∈ z.A := by
  obtain ⟨c, rfl⟩ := block_sign_matrix
  have hc : aeval ξ c ≠ 0 := fun h => h0 (by rw [map_mul, h, mul_zero])
  have : (aeval ξ a)⁻¹ = aeval ξ c * (aeval ξ (a * c))⁻¹ := by
    rw [map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  rw [this]
  exact z.A.mul_mem (hA c) hq

end val

theorem normalized_zero_of_nonzero_coord (ω : gluing_data_structure_derivation_height_main ρ) (hρ : aeval_scaling_coefficients ρ) {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hg : ω.good_point_condition_good_points_derivations o ξ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (hz : ∀ i, aeval z (ρ i) = 0) (h_cross_block : z o ≠ 0) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : aeval ξ p = 0) : aeval (fun l => z l / z o) p = 0 := by
  classical
  have hx : (fun l => z l / z o) = (z o)⁻¹ • z := by
    funext l
    simp [div_eq_inv_mul]
  have hxo : (fun l => z l / z o) o = 1 := div_self h_cross_block
  have h_fun_eq : ∀ i, aeval (fun l => z l / z o) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, hz i, mul_zero]
  obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h_fun_eq ⟨o, hg.1.1, by rw [hxo]; exact one_ne_zero⟩
  obtain ⟨p', hp', homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate p o p.totalDegree le_rfl
  have h1 : aeval ξ p' = 0 := by rw [homogeneous_form_eval_diophantine_approximation_main_2 K ξ hg.1.2.1, hp]
  have h2 := hg.2.2 F P p' p.totalDegree hp' h1
  have h3 := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset (σ := fun _ : Unit => p') (fun _ => ⟨_, hp'⟩) hP).1 (fun _ => h2) ()
  rw [← homogeneous_form_eval_diophantine_approximation_main_2 F _ hxo]
  exact h3

theorem gen_element_cleared_by_denominator {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) (h_inr_eq_one : ξ o = 1) (g : K) :
    ∃ (Q P : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Q.IsHomogeneous m ∧ aeval ξ Q ≠ 0 ∧
      g * aeval ξ Q = aeval ξ P := by
  have hg : g ∈ IntermediateField.adjoin k (Set.range ξ) := by
    rw [hξ]
    exact IntermediateField.mem_top
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k ξ g).1 hg
  by_cases hQ : aeval ξ Q = 0
  · exact ⟨1, 0, 0, isHomogeneous_one _ _, by simp, by simp [hPQ, hQ]⟩
  · obtain ⟨Q', hQ', homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_homogeneous_component_matching_at_coordinate Q o Q.totalDegree le_rfl
    refine ⟨Q', P, Q.totalDegree, hQ', by rwa [homogeneous_form_eval_diophantine_approximation_main_2 K ξ h_inr_eq_one], ?_⟩
    rw [homogeneous_form_eval_diophantine_approximation_main_2 K ξ h_inr_eq_one, hPQ, div_mul_cancel₀ _ hQ]

theorem number_field_valuation_smul_invariant (ω : gluing_data_structure_derivation_height_main ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) {c : F}
    (hc : c ≠ 0) : ω.restricted_log_height_good_points_derivations (c • z) = ω.restricted_log_height_good_points_derivations z := by
  classical
  rw [schmidt_bunnell_jacobian.omega_as_finite_place_sum, schmidt_bunnell_jacobian.omega_as_finite_place_sum]
  refine finsum_congr fun w => ?_
  have hw : 0 < w c := (FinitePlace.pos_iff).2 hc
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_lt_mul_iff_of_pos_left hw]

theorem trdeg_of_maximal_transcendence_basis [CharZero k] (ω : gluing_data_structure_derivation_height_main ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.good_basis_structure_derivation_height_main o ξ) : (Φ.n : Cardinal) = Algebra.trdeg k K := by
  obtain ⟨t, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (E := k) (C := K) (K := K) Φ.adjoin
  obtain ⟨b, -⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := K) hy
  have h1 : Φ.n = t := by
    have := (Module.finrank_eq_card_basis Φ.D).symm.trans (Module.finrank_eq_card_basis b)
    simpa using this
  rw [h1, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]

theorem trdeg_lower_bound_with_specialization [CharZero k] (ω : gluing_data_structure_derivation_height_main ρ) (hρ : aeval_scaling_coefficients ρ) {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.base_point_condition o ξ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h_complement_codiscrete : ω.transcendence_degree_bound_good_points_derivations K σ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (tail_in_ball : ξ b ≠ 0) (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L)
    (hx : def_specialization k (fun l => ξ l / ξ b) x) (hσ : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  have opaque_X_property_from_group_data : ω.base_point_condition b x := by
    refine ⟨hb, ?_, fun i => ?_⟩
    · have := hx (X b - 1) (by simp [tail_in_ball])
      simpa [sub_eq_zero] using this
    · obtain ⟨e, he⟩ := hρ i
      apply hx
      have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, hξ.2.2 i, mul_zero]
  rw [trdeg_of_maximal_transcendence_basis ω Φ]
  exact h_complement_codiscrete L b x opaque_X_property_from_group_data hσ

end valuation_height_bounds_4.derivation_height_main.valuations_heights
