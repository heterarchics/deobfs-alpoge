module
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace involution_pairing_structure
variable {σ k : Type*} [Field k]

def weighted_degree_filter (u : σ → ℤ) (e : ℤ) : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    show ∀ a, ∀ c ∈ ((1 : (MvPolynomial σ k)[X]).coeff a).support, Finsupp.weight u c + e * a ≤ 0
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [weighted_grading_homomorphism.constant_polynomial_support_is_zero hc]; simp
    · simp at hc
  mul := by
    intro _ _ G H hG hH
    rename_i x y
    show ∀ a, ∀ c ∈ ((G * H).coeff a).support, Finsupp.weight u c + e * a ≤ x + y
    intro a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨d, hd, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc)
    have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : Finsupp.weight u d + e * p.1 ≤ x := hG p.1 d hd
    have h2 : Finsupp.weight u f + e * p.2 ≤ y := hH p.2 f hf
    rw [map_add, ← h0]; push_cast; linarith

theorem filtered_degree_membership {u : σ → ℤ} {e x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (weighted_degree_filter u e).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x := Iff.rfl
theorem filtration_is_monotone_weighted_degree_filtration_3 (u : σ → ℤ) (e : ℤ) : Monotone (weighted_degree_filter (k := k) u e).F := by
  intro x y hxy G hG
  exact filtered_degree_membership.2 fun a c hc => (filtered_degree_membership.1 hG a c hc).trans hxy
theorem constants_in_filtration_zero_weighted_degree_filtration_3 (u : σ → ℤ) (e : ℤ) (c : k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (weighted_degree_filter u e).F 0 := by
  refine filtered_degree_membership.2 fun n d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · rw [MvPolynomial.algebraMap_eq] at hd
    rw [weighted_grading_homomorphism.constant_polynomial_support_is_zero hd, h]
    simp
  · simp at hd
theorem generators_in_valuation_subring (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℤ) (e x : ℤ)
    (P : MvPolynomial σ k) (hg : ∀ v ∈ P.vars, T (X v) ∈ (weighted_degree_filter u e).F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) : T P ∈ (weighted_degree_filter u e).F x := by
  rw [DFunLike.congr_fun (MvPolynomial.aeval_unique T) P]
  exact step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le _ (filtration_is_monotone_weighted_degree_filtration_3 u e) (constants_in_filtration_zero_weighted_degree_filtration_3 u e) u _ x P hg hP
theorem finsupp_weight_negation {w : σ → ℕ} (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← finsupp_weight_coe_int_valuation_weight_filtration]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem coeff_support_preserved_under_map (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℕ) (t : Set σ)
    (hu : ∀ v ∈ t, u v = 0) (h_const_apply : ∀ Q : MvPolynomial σ k, Q ∈ supported k t ↔ mv_polynomial_weight_bounded u 0 Q)
    (hT : ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P : MvPolynomial σ k}
    (hP : P ∈ supported k t) (a : ℕ) : (T P).coeff a ∈ supported k t := by
  rw [h_const_apply]
  intro c hc
  have := filtered_degree_membership.1 (generators_in_valuation_subring T (fun v => (u v : ℤ)) 0 0 P (fun v boolean_component_weight => filtered_degree_membership.2 fun b c hc => by
      have hvt : v ∈ t := mem_supported.1 hP (Finset.mem_coe.2 boolean_component_weight)
      have := (h_const_apply _).1 (hT v hvt b) c hc
      simp only [finsupp_weight_coe_int_valuation_weight_filtration, hu v hvt]
      omega) fun b hb => by simpa [finsupp_weight_coe_int_valuation_weight_filtration] using (h_const_apply P).1 hP b hb) a c hc
  simp only [finsupp_weight_coe_int_valuation_weight_filtration] at this
  omega
end involution_pairing_structure

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem good_shift_structure.wt_mu_dot_product_bound (hT : good_shift_structure w rk T) {P : MvPolynomial σ k} {N : ℕ} (h : mv_polynomial_weight_bounded w N P) (i : α)
    (a : ℕ) : ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c + a ≤ N := by
  intro c hc
  have := involution_pairing_structure.filtered_degree_membership.1 (involution_pairing_structure.generators_in_valuation_subring (T i) (fun v => (w v : ℤ)) 1 N P
    (fun v _ => involution_pairing_structure.filtered_degree_membership.2 fun b c hc => by
      have := hT.hom i v b c hc; simp only [finsupp_weight_coe_int_valuation_weight_filtration]; omega)
    fun b hb => by simpa [finsupp_weight_coe_int_valuation_weight_filtration] using h b hb) a c hc
  simp only [finsupp_weight_coe_int_valuation_weight_filtration] at this
  omega
theorem good_shift_structure.filtered_map_degree_shift (hT : good_shift_structure w rk T) {P : MvPolynomial σ k} {s : ℕ} (h : mv_polynomial_weight_lower_bound w s P) (i : α)
    (a : ℕ) : mv_polynomial_weight_lower_bound w (s - a) ((T i P).coeff a) := by
  intro c hc
  have := involution_pairing_structure.filtered_degree_membership.1 (involution_pairing_structure.generators_in_valuation_subring (T i) (fun v => -(w v : ℤ)) (-1) (-s) P
    (fun v _ => involution_pairing_structure.filtered_degree_membership.2 fun b c hc => by
      have := hT.hom i v b c hc; simp only [involution_pairing_structure.finsupp_weight_negation]; omega)
    fun b hb => by simpa [involution_pairing_structure.finsupp_weight_negation] using h b hb) a c hc
  simp only [involution_pairing_structure.finsupp_weight_negation] at this
  omega
theorem good_shift_structure.taylor_coeff_preserves_support (hT : good_shift_structure w rk T) {P : MvPolynomial σ k} {l : ℕ}
    (h : P ∈ supported k {v | rk v < l}) (i : α) (a : ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} := by
  classical
  exact involution_pairing_structure.coeff_support_preserved_under_map (T i) _ {v | rk v < l} (fun v boolean_component_weight => by simp [boolean_component_weight])
    (weighted_grading_homomorphism.supported_iff_weighted_degree_zero _) (fun v boolean_component_weight a => supported_mono
      (fun u (hu : rk u ≤ rk v) => show rk u < l from hu.trans_lt boolean_component_weight) (hT.supp i v a)) h a
namespace involution_pairing_structure
theorem dense_non_divisibility (hT : good_shift_structure w rk T) {P F : MvPolynomial σ k} {t : ℕ} (hP : P ≠ 0)
    (hF : Irreducible F) (abs_fp_eq_fp : F ∣ P)
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨m, R, hR, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  obtain ⟨i, hi⟩ := hT.ker F hF
  have spectrum_map_composition : ¬ F ∣ (T i F).coeff 1 := fun hd => by
    obtain ⟨c, hc⟩ := support_nonempty.2 hi
    have h1 := hT.wt_mu_dot_product_bound ((weighted_degree_le_iff _ F).2 le_rfl) i 1
    have := (weighted_degree_le_iff _ _).1 (mv_polynomial_weight_bounded.congruent_mod_divisor (w := w) (N := weightedTotalDegree w F - 1)
      (fun d hd' => by have := h1 d hd'; omega) hi hd)
    have := h1 c hc
    omega
  refine ⟨i, m, ht F m hF (dvd_mul_right _ _), fun hd => ?_⟩
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hF.ne_zero).2
    (_root_.irreducible_iff_prime.1 hF)
  set π := Ideal.Quotient.mk (Ideal.span {F})
  have hπ : ∀ x, π x = 0 ↔ F ∣ x := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have h0 : ((T i F).map π).coeff 0 = 0 := by
    rw [Polynomial.coeff_map, hT.zero, hπ]
  obtain ⟨A, hA⟩ := Polynomial.X_dvd_iff.2 h0
  have h_poly_coeff_nonneg : A.coeff 0 = π ((T i F).coeff 1) := by
    rw [← Polynomial.coeff_map π, hA, Polynomial.coeff_X_mul]
  have h2 : ((T i (F ^ m * R)).map π).coeff m = A.coeff 0 ^ m * π R := by
    rw [map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow, hA,
      show (Polynomial.X * A) ^ m = Polynomial.X ^ m * A ^ m by ring, mul_assoc,
      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.mul_coeff_zero,
      Polynomial.coeff_map, hT.zero, Polynomial.coeff_zero_eq_eval_zero (A ^ m),
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
  rw [Polynomial.coeff_map, (hπ _).2 hd, h_poly_coeff_nonneg] at h2
  exact mul_ne_zero (pow_ne_zero _ (mt (hπ _).1 spectrum_map_composition)) (mt (hπ _).1 hR) h2.symm
end involution_pairing_structure

theorem one_point_to_sign_map [Infinite k] (hT : good_shift_structure w rk T) {P : MvPolynomial σ k} {N t l : ℕ} (hP : P ≠ 0)
    (hN : mv_polynomial_weight_bounded w N P) (hl : P ∈ supported k {v | rk v < l})
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ Q : MvPolynomial σ k, IsRelPrime P Q ∧ mv_polynomial_weight_bounded w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, pairwise_orthogonality T τ → ∀ s, mv_polynomial_weight_lower_bound w s (τ P) → mv_polynomial_weight_lower_bound w (s - t) (τ Q) := by
  classical
  let good_function_structure_probabilistic_independence_bounds : MvPolynomial σ k → Prop := fun Q => mv_polynomial_weight_bounded w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
    ∀ τ, pairwise_orthogonality T τ → ∀ s, mv_polynomial_weight_lower_bound w s (τ P) → mv_polynomial_weight_lower_bound w (s - t) (τ Q)
  have closure_under_linear_comb : ∀ (c : k) Q Q', good_function_structure_probabilistic_independence_bounds Q → good_function_structure_probabilistic_independence_bounds Q' → good_function_structure_probabilistic_independence_bounds (Q + c • Q') := fun c Q Q' h h' =>
    ⟨h.1.add (h'.1.smul c), add_mem h.2.1 (SMulMemClass.smul_mem c h'.2.1), fun τ hτ s hs => by
      rw [map_add, map_smul]
      exact (h.2.2 τ hτ s hs).add ((h'.2.2 τ hτ s hs).smul c)⟩
  have diff_times_count : ∀ i, ∀ a ≤ t, good_function_structure_probabilistic_independence_bounds ((T i P).coeff a) := fun i a ha =>
    ⟨fun c hc => by
      have := hT.wt_mu_dot_product_bound hN i a c hc
      omega, hT.taylor_coeff_preserves_support hl i a, fun τ hτ s hs => by
      rw [hτ i P a]
      exact (hT.filtered_map_degree_shift hs i a).mono (by omega)⟩
  have cancel : ∀ (F D : MvPolynomial σ k) (c : k), c ≠ 0 → F ∣ c • D → F ∣ D :=
    fun F D c hc h => by
      rw [← inv_smul_smul₀ hc D, smul_eq_C_mul]
      exact dvd_mul_of_dvd_right h _
  have key : ∀ S : Finset (MvPolynomial σ k), (∀ F ∈ S, Irreducible F ∧ F ∣ P) →
      ∃ Q, good_function_structure_probabilistic_independence_bounds Q ∧ ∀ F ∈ S, ¬ F ∣ Q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨0, ⟨mv_polynomial_weight_bounded.integrable_zero_2 N, zero_mem _, fun τ _ s _ => by
        rw [map_zero]; exact mv_polynomial_weight_lower_bound.integrable_zero_2 _⟩, by simp⟩
    | insert G S hG ih =>
      intro hS
      obtain ⟨Q₀, prod_monic, h_inductive⟩ := ih fun F hF => hS F (Finset.mem_insert_of_mem hF)
      obtain ⟨i, a, ha, hD⟩ := involution_pairing_structure.dense_non_divisibility hT hP (hS G (by simp)).1 (hS G (by simp)).2 ht
      set D := (T i P).coeff a
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert G S).image fun F =>
        if h : ∃ c : k, F ∣ Q₀ + c • D then h.choose else 0)
      refine ⟨Q₀ + c • D, closure_under_linear_comb c _ _ prod_monic (diff_times_count i a ha), fun F hF h_exists_f => ?_⟩
      have hex : ∃ c' : k, F ∣ Q₀ + c' • D := ⟨c, h_exists_f⟩
      have h2 := dvd_sub h_exists_f hex.choose_spec
      rw [add_sub_add_left_eq_sub, ← sub_smul] at h2
      have h_finite_dim_4 := cancel _ _ _ (sub_ne_zero.2 fun h =>
        hc (Finset.mem_image.2 ⟨F, hF, by rw [dif_pos hex, h]⟩)) h2
      obtain rfl | hF := Finset.mem_insert.1 hF
      · exact hD h_finite_dim_4
      · refine h_inductive F hF ((dvd_add_left ?_).1 h_exists_f)
        rw [smul_eq_C_mul]
        exact dvd_mul_of_dvd_right h_finite_dim_4 _
  obtain ⟨Q, hQ, h_q_lt_two_pow⟩ := key (UniqueFactorizationMonoid.factors P).toFinset fun F hF =>
    ⟨UniqueFactorizationMonoid.irreducible_of_factor F (Multiset.mem_toFinset.1 hF),
      UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.1 hF)⟩
  refine ⟨Q, ?_, hQ.1, hQ.2.1, hQ.2.2⟩
  refine WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1) fun z hz element_in_b h_eventually_eq_2 => ?_
  obtain ⟨q, hq, h_witness_91⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz element_in_b
  exact h_q_lt_two_pow q (Multiset.mem_toFinset.2 hq) (h_witness_91.symm.dvd.trans h_eventually_eq_2)
end valuation_weight_filtration
