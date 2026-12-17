import Proofs.derivation_height_bundle
import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.valuation_ring_hom_properties_6
import Proofs.valuation_aeval_commutation

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity (valuation_zero_at_zero_valuation_residue_field_approximation valuation_val_mul val_sum_on_A)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step.valuation_aeval_commutation (val_respects_aeval val_preserves_ite_one_zero)

namespace lifted_derivative_evaluation

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e' y x :=
  eval_vanishes_monotone h hx

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 0 :=
  ⟨X none, X_ne_zero _, (bounded_poly_closure_properties_holds (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem val_inverse {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← valuation_val_mul z hf hi, mul_inv_cancel₀ h0, bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.ring_hom_preserves_one_discriminant_height_main]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem derivation_sum_linearity {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem exists_map_global (dual : derivation_logarithmic_matrix.existence_dual_derivations) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (frame_derivative_formula : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) frame_derivative_formula.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, frame_derivative_formula.injective.eq_iff]

theorem derivation_expansion_via_transcendence_basis_derivations_monotonicity_valuations (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (E : alg_indep_data_algebraic_independence_bounding) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, derivation_sum_linearity]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, derivation_sum_linearity]
    simp [hD]

theorem size_le_iff {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.iterate_bound_apply_g hx) (by omega)

end lifted_derivative_evaluation

open lifted_derivative_evaluation in
theorem lift_preserves_property_c_height_conjecture_bundle_2 : lift_preserves_property_c_height_conjecture_bundle_3 := by
  intro dual ext G G' hL f_is_additive cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨height_closed_under_ring_ops, analytic_clear_denominator, dependent, -, -, -, -, deriv, -⟩ := f_is_additive
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have j_range : ∀ {f : E.K} {e : ℕ}, bounded_dependence_with_constant e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (evaluation_divisibility_monotone he hf)
  have norm_nonneg_z := divisibility_at_zero_divisibility_degree_wronskian_bound E.y
  have h12 : G 1 ≤ G^[2] g := hG.iterate_bound_apply_g (i := 1) (Nat.one_le_of_lt (hG.lower_tail_sup g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → bounded_dependence_with_constant (G^[2] g) E.y (m : E.K) :=
    fun m hm => evaluation_divisibility_monotone h12 ((height_closed_under_ring_ops E 1 0 0 norm_nonneg_z norm_nonneg_z).2.2.2.2.2 m hm)
  have h1 : bounded_dependence_with_constant (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : bounded_dependence_with_constant (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.le_iterate_self 2 g
  have h_d_eq_eval : ∀ a, E.good_tuple_structure_truncated_gauge_approximation (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have rep_zero_witness : ∀ a l, bounded_dependence_with_constant (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (h_d_eq_eval a) (evaluation_divisibility_monotone hg2 (hx l))
  have h_algebraic_element : ∀ a l, D a (x l) ∈ z.A := fun a l => j_range (rep_zero_witness a l) (size_le_iff hL (k := 2) (by norm_num) le_rfl)
  have h_x_in_z_set : ∀ l, x l ∈ z.A := fun l => j_range (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have h_inv_in_za : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    j_range (height_closed_under_ring_ops E g _ _ (hx l) (hx l)).2.2.2.1 (size_le_iff hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨h_x_in_z_set l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, valuation_zero_at_zero_valuation_residue_field_approximation]
    · rw [div_eq_mul_inv, valuation_val_mul z (h_algebraic_element a l) (h_inv_in_za l), (val_inverse z (h_x_in_z_set l) (h_inv_in_za l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra kernel_nonzero
      have hm := val_respects_aeval z x (z.val ∘ x) hxA p
      have log_height_upper_bound_height_bounds_and_monotonicity : bounded_dependence_with_constant (G g) E.y (aeval x p) :=
        (analytic_clear_denominator E g ι).1 x _ hx ⟨p, 1, hp, constant_one_genericity g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        j_range (height_closed_under_ring_ops E (G g) _ _ log_height_upper_bound_height_bounds_and_monotonicity log_height_upper_bound_height_bounds_and_monotonicity).2.2.2.1 (size_le_iff hL (k := 1) (by norm_num) le_rfl)
      exact (val_inverse z hm.1 hi kernel_nonzero).2 (hm.2.trans hp0)
    have hc := derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (D a) x p
    rw [hpx, map_zero] at hc
    have frame_derivative_formula := congrArg z.val hc
    rw [valuation_zero_at_zero_valuation_residue_field_approximation z, val_sum_on_A z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (val_respects_aeval z x _ hxA (pderiv l p)).1 (h_algebraic_element a l)] at frame_derivative_formula
    refine Eq.trans ?_ frame_derivative_formula.symm
    simp only [one_point_from_gamma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [valuation_val_mul z (val_respects_aeval z x _ hxA (pderiv l p)).1 (h_algebraic_element a l), (val_respects_aeval z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := exists_map_global dual hind
      have h_delta_prime_bound : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.lower_tail_sup _).le
      have h_solution_exists : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [evaluation_divisibility_monotone (hG.lower_tail_sup _).le h1, evaluation_divisibility_monotone (hG.lower_tail_sup _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, rep_zero_witness a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (derivation_expansion_via_transcendence_basis_derivations_monotonicity_valuations ext E D hy hD (δ t)) (x (T s))
            rw [h_delta_prime_bound t s, derivation_sum_linearity] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have h_mem_z_a : ∀ a, c a ∈ z.A := fun a =>
          j_range (hc a).2 (size_le_iff hL (k := 3) (by norm_num) (hG.iterate_bound_apply_g le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [val_preserves_ite_one_zero, val_sum_on_A z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (h_algebraic_element a (T s)) (h_mem_z_a a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (valuation_val_mul z (h_algebraic_element a (T s)) (h_mem_z_a a)).symm
      choose c hc using h_solution_exists
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have k_nonneg : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [k_nonneg]
    · left
      obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_nonneg_12⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) h_second_component_24, ?_⟩
      have hm := val_respects_aeval z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [h_nonneg_12, valuation_zero_at_zero_valuation_residue_field_approximation])

end bounded_height_framework.height_conjecture_bundle
