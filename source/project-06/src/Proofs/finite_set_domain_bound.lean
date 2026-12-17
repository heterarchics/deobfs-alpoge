module
public import Proofs.growth_function_iterates
import Proofs.polynomial_l1_norm_height
import Proofs.poly_coefficient_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_valuation_framework bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace intermediate_field_evaluation

theorem mono_valuation_growth_transfer {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem one_has_property {σ : Type} (e : ℕ) : main_estimates_and_descent e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.max_coeff_one_polynomial_l1_norm_height (σ := σ)
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h
  rw [h]
  exact Nat.one_le_two_pow

theorem product_degree_bound_homogenization_degree_bounds_2 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P)
    (hQ : main_estimates_and_descent e' Q) : main_estimates_and_descent (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_mul_le P Q
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

theorem pow_bounded_complexity_framework {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) (k : ℕ) :
    main_estimates_and_descent (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.max_coeff_pow_le_pow_polynomial_l1_norm_height P k
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

theorem smul_finite_set_domain_bound_algebraic_properties {σ : Type} {e f m : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) (hm : m ≤ 2 ^ f) :
    main_estimates_and_descent (f + e) (m • P) := by
  classical
  refine ⟨(totalDegree_smul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), ?_⟩
  have h₁ : ∑ u ∈ (m • P).support, ((m • P).coeff u).natAbs =
      ∑ u ∈ (m • P).support, m * (P.coeff u).natAbs :=
    Finset.sum_congr rfl fun u _ => by
      rw [coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h₁]
  calc ∑ u ∈ (m • P).support, m * (P.coeff u).natAbs
      ≤ ∑ u ∈ P.support, m * (P.coeff u).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_smul fun _ _ _ => Nat.zero_le _
    _ = m * ∑ u ∈ P.support, (P.coeff u).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ f * 2 ^ e := Nat.mul_le_mul hm hP.2
    _ = 2 ^ (f + e) := (pow_add 2 f e).symm

theorem option_equiv_left_coeff_preserves_degree_bound {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : main_estimates_and_descent g H) (k : ℕ) : main_estimates_and_descent g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

theorem option_eval2_eq_aeval {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aeval_nonzero_alg_independent {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem derivative_coeff_finite_set_domain_bound_algebraic_properties {σ : Type} {h : ℕ} {P : Polynomial (MvPolynomial σ ℤ)}
    (total_coeff_degree : P.natDegree ≤ h) (hP : ∀ k, main_estimates_and_descent h (P.coeff k)) (j k : ℕ) :
    main_estimates_and_descent (h * h + h) ((Polynomial.derivative^[j] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k + j ≤ h
  · refine smul_finite_set_domain_bound_algebraic_properties (hP _) ?_
    calc (k + j).descFactorial j ≤ (k + j) ^ j := Nat.descFactorial_le_pow _ _
      _ ≤ (2 ^ h) ^ j := Nat.pow_le_pow_left (hk.trans Nat.lt_two_pow_self.le) _
      _ = 2 ^ (h * j) := (pow_mul 2 h j).symm
      _ ≤ 2 ^ (h * h) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    exact ⟨by simp, by simp⟩

theorem integral_normalization_derivative_nonzero {R K : Type} [CommRing R] [Field K] [CharZero K] (f : R →+* K)
    {Q : Polynomial R} (hd : 1 ≤ Q.natDegree) (hl : f Q.leadingCoeff ≠ 0) {x : K}
    (hx : Q.derivative.eval₂ f x ≠ 0) :
    Q.integralNormalization.derivative.eval₂ f (f Q.leadingCoeff * x) ≠ 0 := by
  set c := f Q.leadingCoeff
  have key : (Q.integralNormalization.map f).comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ (Q.natDegree - 1)) * Q.map f := by
    apply Polynomial.funext
    intro r
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    exact Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd f r
  have homogeneous_poly_deriv_at_zero := congrArg (fun p => (Polynomial.derivative p).eval x) key
  simp only [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_mul, zero_add, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.derivative_map, Polynomial.eval_map] at homogeneous_poly_deriv_at_zero
  intro h0
  rw [h0, mul_zero] at homogeneous_poly_deriv_at_zero
  exact mul_ne_zero (pow_ne_zero _ hl) hx homogeneous_poly_deriv_at_zero.symm

theorem ring_hom_eq_of_agree_on_generators {K A : Type} [Field K] [CharZero K] [Field A] {s : ℕ} {w : Fin s → K}
    (hw : gen w = ⊤) {φ ψ : K →+* A} (h : ∀ l, φ (w l) = ψ (w l)) : φ = ψ := by
  ext x
  have hx : x ∈ gen w := hw ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap q => rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast, map_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem card_algebraic_closure_bound {K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (A : Type) [Field A]
    [Algebra F A] [Fintype (K →ₐ[F] A)] {s : ℕ} {w : Fin s → K} (hw : gen w = ⊤) (g : ℕ)
    (Q : Fin s → Polynomial A) (h_log_height_nonneg_2 : ∀ l, Q l ≠ 0) (hq_exists : ∀ l, (Q l).natDegree ≤ g)
    (bounded_integral_power_and_root : ∀ (φ : K →ₐ[F] A) l, (Q l).IsRoot (φ (w l))) : Fintype.card (K →ₐ[F] A) ≤ g ^ s := by
  classical
  have hinj : Set.InjOn (fun φ : K →ₐ[F] A => fun l => φ (w l)) (Finset.univ : Finset (K →ₐ[F] A)) := by
    intro φ _ ψ _ h
    exact AlgHom.coe_ringHom_injective (ring_hom_eq_of_agree_on_generators hw fun l => congrFun h l)
  have hmaps : ∀ φ ∈ (Finset.univ : Finset (K →ₐ[F] A)),
      (fun l => φ (w l)) ∈ Fintype.piFinset fun l => (Q l).roots.toFinset := by
    intro φ _
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (h_log_height_nonneg_2 l)]
    exact bounded_integral_power_and_root φ l
  calc Fintype.card (K →ₐ[F] A) = (Finset.univ : Finset (K →ₐ[F] A)).card := rfl
    _ ≤ (Fintype.piFinset fun l => (Q l).roots.toFinset).card :=
        Finset.card_le_card_of_injOn _ (fun φ hφ => hmaps φ hφ) hinj
    _ = ∏ l, (Q l).roots.toFinset.card := Fintype.card_piFinset _
    _ ≤ ∏ _l : Fin s, g := Finset.prod_le_prod' fun l _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hq_exists l))
    _ = g ^ s := by simp

theorem exists_primitive_element_power_sum {K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional F K]
    {s : ℕ} {w : Fin s → K} (hw : gen w = ⊤) (E : ℕ)
    (hE : Fintype.card (K →ₐ[F] AlgebraicClosure K) ≤ E) :
    ∃ c : ℕ, c ≤ s * E ^ 2 ∧ IntermediateField.adjoin F {∑ l : Fin s, (c : K) ^ (l : ℕ) * w l} = ⊤ := by
  classical
  let H := K →ₐ[F] AlgebraicClosure K
  let R : H × H → Polynomial (AlgebraicClosure K) := fun p =>
    ∑ l : Fin s, Polynomial.C (p.1 (w l) - p.2 (w l)) * Polynomial.X ^ (l : ℕ)
  have r_nonneg : ∀ p : H × H, p.1 ≠ p.2 → R p ≠ 0 := by
    intro p hp h0
    apply hp
    apply AlgHom.coe_ringHom_injective
    refine ring_hom_eq_of_agree_on_generators hw fun l => ?_
    have h1 := congrArg (fun q => Polynomial.coeff q (l : ℕ)) h0
    simp only [R, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single l (fun b _ hb => if_neg fun h => hb (Fin.ext h.symm)) (by simp)] at h1
    simpa [sub_eq_zero] using h1
  have h_has_fderiv : ∀ p, (R p).natDegree ≤ s := fun p => Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans l.2.le
  have eval_at_x_zero : ∀ (p : H × H) (c : ℕ), (R p).eval (c : AlgebraicClosure K) =
      p.1 (∑ l : Fin s, (c : K) ^ (l : ℕ) * w l) - p.2 (∑ l : Fin s, (c : K) ^ (l : ℕ) * w l) := by
    intro p c
    simp only [R, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_sum, map_mul, map_pow, map_natCast, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let rule_pair_list := (Finset.univ : Finset (H × H)).filter fun p => p.1 ≠ p.2
  let option_condition : H × H → Finset ℕ := fun p =>
    (Finset.range (s * E ^ 2 + 1)).filter fun c => (R p).eval (c : AlgebraicClosure K) = 0
  have ht_result : ∀ p ∈ rule_pair_list, (option_condition p).card ≤ s := by
    intro p hp
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    calc (option_condition p).card ≤ (R p).roots.toFinset.card :=
          Finset.card_le_card_of_injOn (fun c : ℕ => (c : AlgebraicClosure K))
            (fun c hc => by
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (r_nonneg p hp')]
              exact (Finset.mem_filter.1 hc).2)
            (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ (R p).natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      _ ≤ s := h_has_fderiv p
  have hU : (rule_pair_list.biUnion option_condition).card < (Finset.range (s * E ^ 2 + 1)).card := by
    rw [Finset.card_range]
    calc (rule_pair_list.biUnion option_condition).card ≤ ∑ p ∈ rule_pair_list, (option_condition p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ rule_pair_list, s := Finset.sum_le_sum ht_result
      _ = rule_pair_list.card * s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card (H × H) * s := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ E ^ 2 * s := Nat.mul_le_mul_right _ (by rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul hE hE)
      _ < s * E ^ 2 + 1 := by rw [mul_comm]; exact Nat.lt_succ_self _
  obtain ⟨c, hc, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨c, Nat.lt_succ_iff.1 (Finset.mem_range.1 hc), ?_⟩
  rw [Field.primitive_element_iff_algHom_eq_of_eval' F (AlgebraicClosure K) fun x => IsAlgClosed.splits _]
  intro φ ψ hφψ
  simp only at hφψ
  by_contra kernel_nonzero
  apply hcU
  rw [Finset.mem_biUnion]
  refine ⟨(φ, ψ), Finset.mem_filter.2 ⟨Finset.mem_univ _, kernel_nonzero⟩, Finset.mem_filter.2 ⟨hc, ?_⟩⟩
  rw [eval_at_x_zero]
  exact sub_eq_zero.2 hφψ

theorem nat_pow_sum_exponential_bound {a g s c : ℕ} (hs : s ≤ a) (hc : c ≤ s * (g ^ s) ^ 2) :
    s * (c + 1) ^ s ≤ 2 ^ (a + g + 2) ^ 16 := by
  generalize hB : a + g + 2 = B
  have etale_lifting_3 : 2 ≤ B := by omega
  have hsB : s ≤ B := by omega
  have hgB : g ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have h1 : c ≤ B ^ (2 * B + 1) := by
    calc c ≤ s * (g ^ s) ^ 2 := hc
      _ ≤ B * (B ^ B) ^ 2 := Nat.mul_le_mul hsB
          (Nat.pow_le_pow_left ((Nat.pow_le_pow_left hgB s).trans (Nat.pow_le_pow_right hB1 hsB)) 2)
      _ = B ^ (2 * B + 1) := by ring
  have h2 : c + 1 ≤ B ^ (2 * B + 2) := by
    have he : B ^ (2 * B + 2) = B * B ^ (2 * B + 1) := by ring
    have hp : 1 ≤ B ^ (2 * B + 1) := Nat.one_le_pow _ _ (by omega)
    rw [he]
    nlinarith
  have h3 : s * (c + 1) ^ s ≤ B ^ (1 + (2 * B + 2) * B) := by
    calc s * (c + 1) ^ s ≤ B * (B ^ (2 * B + 2)) ^ B :=
          Nat.mul_le_mul hsB ((Nat.pow_le_pow_left h2 s).trans
            (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hsB))
      _ = B ^ (1 + (2 * B + 2) * B) := by rw [← pow_mul, ← pow_succ', add_comm]
  have h4 : B ^ (1 + (2 * B + 2) * B) ≤ 2 ^ (B * (1 + (2 * B + 2) * B)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have h5 : B * (1 + (2 * B + 2) * B) ≤ B ^ 16 := by
    have reduction_coordinate_height_dichotomy : B * (1 + (2 * B + 2) * B) ≤ 5 * B ^ 3 := by
      have hr : B * (1 + (2 * B + 2) * B) = 2 * B ^ 3 + 2 * B ^ 2 + B ^ 1 := by ring
      have hb1 : B ^ 1 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
      have hb2 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
      omega
    have h7 : 5 ≤ B ^ 13 := le_trans (by norm_num) (Nat.pow_le_pow_left etale_lifting_3 13)
    have z_sub_x_ne_zero : 5 * B ^ 3 ≤ B ^ 16 := by
      calc 5 * B ^ 3 ≤ B ^ 13 * B ^ 3 := Nat.mul_le_mul_right _ h7
        _ = B ^ 16 := by rw [← pow_add]
    exact reduction_coordinate_height_dichotomy.trans z_sub_x_ne_zero
  exact h3.trans (h4.trans (Nat.pow_le_pow_right (by norm_num) h5))

end intermediate_field_evaluation

theorem inductive_step_main_existence : intermediate_field_evaluation := by
  intro a G G' reduce_polynomial_identity_to_S g K _ _ n z h_deformation
  classical
  have hT := reduce_polynomial_identity_to_S.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_deformation
  have hind : AlgebraicIndependent ℚ z := hz.1
  have law := hT.field K n z hz hn
  have am := hT.height_closed_under_ring_ops ⟨K, Fin n, z, hind⟩
  let F : IntermediateField ℚ K := gen z
  let canonical_lift_to_function : Fin n → F := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let main_upper_bound_expression : MvPolynomial (Fin n) ℤ →+* F := (aeval canonical_lift_to_function).toRingHom
  let f : MvPolynomial (Fin n) ℤ →+* K := (aeval z).toRingHom
  have hcomp : (algebraMap F K).comp main_upper_bound_expression = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [main_upper_bound_expression, f]
    · intro i
      simp [main_upper_bound_expression, canonical_lift_to_function, f]
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq => by
    by_contra zero_character_bounded_denominator
    exact intermediate_field_evaluation.aeval_nonzero_alg_independent hind zero_character_bounded_denominator hq
  have in_tsch_eval : Function.Injective main_upper_bound_expression := by
    intro q q' h
    apply hf
    rw [← hcomp, RingHom.comp_apply, RingHom.comp_apply, h]
  have hrel : ∀ l, ∃ P : Polynomial (MvPolynomial (Fin n) ℤ), P ≠ 0 ∧ P.natDegree ≤ g ∧
      P.eval₂ ((algebraMap F K).comp main_upper_bound_expression) (w l) = 0 := by
    intro l
    obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_analytic_on_nhd⟩ := hw l
    refine ⟨optionEquivLeft ℤ (Fin n) H, (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin n)).injective).2 h_alg_indep_apply, ?_, ?_⟩
    · rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree H none).trans h_second_component_11.1
    · rw [hcomp, intermediate_field_evaluation.option_eval2_eq_aeval]
      exact h_analytic_on_nhd
  choose P hP0 h_divides hPe using hrel
  have hint : ∀ l, IsIntegral F (w l) := fun l =>
    (show IsAlgebraic F (w l) from ⟨(P l).map main_upper_bound_expression, (Polynomial.map_ne_zero_iff in_tsch_eval).2 (hP0 l), by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hPe l⟩).isIntegral
  have h_adjoin_top : IntermediateField.adjoin F (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : gen w ≤ (IntermediateField.adjoin F (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin F (Set.range w))
    exact h1 (by rw [hgen]; exact IntermediateField.mem_top)
  haveI : FiniteDimensional F (IntermediateField.adjoin F (Set.range w)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
  haveI : FiniteDimensional F K :=
    ((IntermediateField.equivOfEq h_adjoin_top).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  have hE : Fintype.card (K →ₐ[F] AlgebraicClosure K) ≤ g ^ s := by
    refine intermediate_field_evaluation.card_algebraic_closure_bound F (AlgebraicClosure K) hgen g
      (fun l => (P l).map ((algebraMap F (AlgebraicClosure K)).comp main_upper_bound_expression))
      (fun l => (Polynomial.map_ne_zero_iff (f := (algebraMap F (AlgebraicClosure K)).comp main_upper_bound_expression)
        (by rw [RingHom.coe_comp]; exact (RingHom.injective _).comp in_tsch_eval)).2 (hP0 l))
      (fun l => Polynomial.natDegree_map_le.trans (h_divides l)) fun φ l => ?_
    have h1 := congrArg (φ : K →+* AlgebraicClosure K) (hPe l)
    rw [Polynomial.hom_eval₂, map_zero, ← RingHom.comp_assoc, AlgHom.comp_algebraMap] at h1
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact h1
  obtain ⟨c, hc, hprim⟩ := intermediate_field_evaluation.exists_primitive_element_power_sum F hgen (g ^ s) hE
  set y₀ := ∑ l : Fin s, (c : K) ^ (l : ℕ) * w l
  have hg2 : (a + g + 2) ^ 16 ≤ G^[2] g := by
    show _ ≤ G (G g)
    calc (a + g + 2) ^ 16 = ((a + g + 2) ^ 4) ^ 4 := by rw [← pow_mul]
      _ ≤ (a + G g + 2) ^ 4 := Nat.pow_le_pow_left ((hT.grow_function g).trans (by omega)) 4
      _ ≤ G (G g) := hT.grow_function (G g)
  have hsum : s * (c + 1) ^ s ≤ 2 ^ G^[2] g :=
    (intermediate_field_evaluation.nat_pow_sum_exponential_bound hs hc).trans (Nat.pow_le_pow_right (by norm_num) hg2)
  let form : MvPolynomial (Fin s) ℤ := ∑ l : Fin s, monomial (Finsupp.single l 1) ((c : ℤ) ^ (l : ℕ))
  have h_aeval_eq_7 : aeval w form = y₀ := by
    simp [form, y₀, aeval_monomial, Finsupp.prod_single_index]
  have group_convolution_form : main_estimates_and_descent (G^[2] g) form := by
    refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_), ?_⟩
    · refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_single_index rfl]
      have := hT.iterate_g_sum_bound 2 g
      show 1 ≤ _
      omega
    · have h := size_bound_class.coefficient_norm_option_reindexing.sum_le_algebraic_independence_bounding Finset.univ
        (fun l : Fin s => monomial (Finsupp.single l 1) ((c : ℤ) ^ (l : ℕ)))
      simp only [size_bound_class.coefficient_norm_option_reindexing.nat_degree_monomial_eq_nat_abs_coeff] at h
      show size_bound_class.coefficient_norm_option_reindexing.polynomial_coefficient_norm form ≤ _
      refine h.trans (le_trans ?_ hsum)
      calc ∑ l : Fin s, ((c : ℤ) ^ (l : ℕ)).natAbs ≤ ∑ _l : Fin s, (c + 1) ^ s :=
            Finset.sum_le_sum fun l _ => by
              rw [Int.natAbs_pow, Int.natAbs_natCast]
              exact (Nat.pow_le_pow_left (Nat.le_succ c) _).trans (Nat.pow_le_pow_right (Nat.succ_pos c) l.2.le)
        _ = s * (c + 1) ^ s := by simp
  have hq : bounded_rational_expression (G^[2] g) w y₀ :=
    ⟨form, 1, group_convolution_form, intermediate_field_evaluation.one_has_property _, by simp, by rw [map_one, one_mul, h_aeval_eq_7]⟩
  have hcard : Fintype.card (Fin s) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    exact hs.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))
  have hy₀ : bounded_dependence_with_constant (G^[3] g) z y₀ :=
    law.quot (G^[2] g) (Fin s) w y₀ hcard (fun l => property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g) (hw l)) hq
  obtain ⟨H₀, h_mem_ideal, h_third_4, h_last⟩ := hy₀
  set P₀ := optionEquivLeft ℤ (Fin n) H₀ with h_p_zero_def
  have hP₀ : P₀ ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin n)).injective).2 h_mem_ideal
  have eval_p0_zero : P₀.eval₂ f y₀ = 0 := by
    rw [h_p_zero_def, intermediate_field_evaluation.option_eval2_eq_aeval]
    exact h_last
  have h_nat_degree_4 : P₀.natDegree ≤ G^[3] g := by
    rw [h_p_zero_def, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H₀ none).trans h_third_4.1
  have h_map_ne_zero_3 : P₀.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hP₀
  have bounded_integral_power_and_root : (P₀.map f).IsRoot y₀ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact eval_p0_zero
  set m := (P₀.map f).rootMultiplicity y₀
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos h_map_ne_zero_3).2 bounded_integral_power_and_root
  set Q := Polynomial.derivative^[m - 1] P₀
  have is_unit_preserved_under_ring_map : ∀ j, (Polynomial.derivative^[j] P₀).map f = Polynomial.derivative^[j] (P₀.map f) :=
    fun j => (Polynomial.iterate_derivative_map P₀ f j).symm
  have ideal_restriction_norm_bound := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative h_map_ne_zero_3).1 (by omega : m - 1 < m)
  have hQe : Q.eval₂ f y₀ = 0 := by
    have h1 := ideal_restriction_norm_bound (m - 1) le_rfl
    rw [← is_unit_preserved_under_ring_map, Polynomial.IsRoot, Polynomial.eval_map] at h1
    exact h1
  have h_deriv_ne_zero : Q.derivative.eval₂ f y₀ ≠ 0 := by
    intro h0
    have cubic_diophantine_bound_for_helper_fn : ∀ j ≤ m, (Polynomial.derivative^[j] (P₀.map f)).IsRoot y₀ := by
      intro j hj
      rcases Nat.lt_or_ge j m with hj' | hj'
      · exact ideal_restriction_norm_bound j (by omega)
      · have hjm : j = m - 1 + 1 := by omega
        rw [hjm, Function.iterate_succ_apply', ← is_unit_preserved_under_ring_map, Polynomial.derivative_map, Polynomial.IsRoot,
          Polynomial.eval_map]
        exact h0
    exact lt_irrefl m ((Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative h_map_ne_zero_3).2 cubic_diophantine_bound_for_helper_fn)
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, Polynomial.eval₂_zero] at h_deriv_ne_zero
    exact h_deriv_ne_zero rfl
  have q_nat_degree_ge_one : 1 ≤ Q.natDegree := by
    by_contra hlt
    rw [Polynomial.derivative_of_natDegree_zero (by omega), Polynomial.eval₂_zero] at h_deriv_ne_zero
    exact h_deriv_ne_zero rfl
  have hq_exists : Q.natDegree ≤ G^[3] g := (Polynomial.natDegree_iterate_derivative P₀ (m - 1)).trans (by omega)
  set e := G^[3] g * G^[3] g + G^[3] g with he
  have hQb : ∀ k, main_estimates_and_descent e (Q.coeff k) :=
    intermediate_field_evaluation.derivative_coeff_finite_set_domain_bound_algebraic_properties h_nat_degree_4 (intermediate_field_evaluation.option_equiv_left_coeff_preserves_degree_bound h_third_4) (m - 1)
  have hl : f Q.leadingCoeff ≠ 0 :=
    intermediate_field_evaluation.aeval_nonzero_alg_independent hind (Polynomial.leadingCoeff_ne_zero.2 h_log_height_nonneg_2)
  have hte : G^[3] g ≤ e := by rw [he]; exact Nat.le_add_left _ _
  have h_component_weight_3 : e ≤ G^[4] g := by
    have h4 : 4 * (G^[3] g * G^[3] g + G^[3] g + G^[3] g + 1) ≤ G^[4] g :=
      hT.iterate_bound_sum_product (i := 3) (b := g) (by omega) (by omega)
    rw [he]
    linarith
  have h_e_sq_le_iterate : e * e ≤ G^[5] g := by
    have h5 : 4 * (e * e + e + e + 1) ≤ G^[5] g := hT.iterate_bound_sum_product (i := 4) (b := g) (by omega) (by omega)
    linarith
  have h3 := hT.iterate_g_sum_bound 3 g
  have h_pow_le_pow : G (G^[5] g) ≤ G' g := (reduce_polynomial_identity_to_S.le (i := 6) (by norm_num) le_rfl : G^[6] g ≤ G' g)
  have power_ineq_hy1 : e * e ≤ G' g := h_e_sq_le_iterate.trans ((hT.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 _).trans h_pow_le_pow)
  set W := Q.integralNormalization with h_span_2
  have h_int_structure : W.Monic := Polynomial.monic_integralNormalization h_log_height_nonneg_2
  have h_bound_58 : bounded_univariate_poly_of_mv (e * e) W := by
    refine ⟨?_, fun k => ?_⟩
    · rw [h_span_2, Polynomial.natDegree_integralNormalization]
      exact hq_exists.trans (hte.trans (Nat.le_mul_self e))
    · rw [h_span_2, Polynomial.integralNormalization_coeff]
      split_ifs
      · exact intermediate_field_evaluation.one_has_property _
      · have h := intermediate_field_evaluation.product_degree_bound_homogenization_degree_bounds_2 (hQb k) (intermediate_field_evaluation.pow_bounded_complexity_framework (hQb Q.natDegree) (Q.natDegree - 1 - k))
        refine intermediate_field_evaluation.mono_valuation_growth_transfer ?_ h
        have ht : (Q.natDegree - 1 - k) + 1 ≤ e := by omega
        calc e + (Q.natDegree - 1 - k) * e = ((Q.natDegree - 1 - k) + 1) * e := by ring
          _ ≤ e * e := Nat.mul_le_mul_right e ht
  refine ⟨f Q.leadingCoeff * y₀, W, ⟨h_int_structure, ?_, ?_, ?_⟩,
    ⟨h_bound_58.1.trans power_ineq_hy1, fun k => intermediate_field_evaluation.mono_valuation_growth_transfer power_ineq_hy1 (h_bound_58.2 k)⟩, ?_⟩
  · show W.eval₂ f (f Q.leadingCoeff * y₀) = 0
    rw [h_span_2, Polynomial.integralNormalization_eval₂_leadingCoeff_mul q_nat_degree_ge_one, hQe, mul_zero]
  · show W.derivative.eval₂ f (f Q.leadingCoeff * y₀) ≠ 0
    exact intermediate_field_evaluation.integral_normalization_derivative_nonzero f q_nat_degree_ge_one hl h_deriv_ne_zero
  · set L := gen fun o : Option (Fin n) => o.elim (f Q.leadingCoeff * y₀) z
    have z_not_in_lattice : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have hyL : f Q.leadingCoeff * y₀ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have h_norm_bound_3 : F ≤ L := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact z_not_in_lattice i)
    have h_log_f : f Q.leadingCoeff ∈ F := by
      rw [← hcomp, RingHom.comp_apply]
      exact (main_upper_bound_expression Q.leadingCoeff).2
    have quotient_is_unit : y₀ ∈ L := by
      have h1 : y₀ = (f Q.leadingCoeff * y₀) / f Q.leadingCoeff := by field_simp
      rw [h1]
      exact div_mem hyL (h_norm_bound_3 h_log_f)
    rw [eq_top_iff]
    intro x h_in_closure
    clear h_in_closure
    have hx : x ∈ IntermediateField.adjoin F {y₀} := by
      rw [hprim]
      exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact quotient_is_unit
    | algebraMap r => exact h_norm_bound_3 r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · have hq' : bounded_rational_expression e z (f Q.leadingCoeff) :=
      ⟨Q.leadingCoeff, 1, hQb Q.natDegree, intermediate_field_evaluation.one_has_property _, by simp, by rw [map_one, one_mul]; rfl⟩
    have hnc : Fintype.card (Fin n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))
    have l_ne_one : bounded_dependence_with_constant (G e) z (f Q.leadingCoeff) :=
      law.quot e (Fin n) z _ hnc
        (fun i => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (size_bound_class.coefficient_norm_option_reindexing.interpolant_base_case z i)) hq'
    have h_norm_bound_6 : bounded_dependence_with_constant (G^[5] g) z (f Q.leadingCoeff) :=
      property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_bound_apply_g h_component_weight_3 : G e ≤ G^[5] g) l_ne_one
    have bounded_dependence_2 : bounded_dependence_with_constant (G^[5] g) z y₀ :=
      property_monotone_degree_transcendence_basis_existence_3_3 (hT.iterate_monotone_field_jacobian_criterion_main (by norm_num) le_rfl) ⟨H₀, h_mem_ideal, h_third_4, h_last⟩
    exact property_monotone_degree_transcendence_basis_existence_3_3 h_pow_le_pow (am (G^[5] g) _ _ h_norm_bound_6 bounded_dependence_2).2.1

end bounded_height_framework.transcendence_degree_height_bounds
