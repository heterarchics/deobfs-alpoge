import Proofs.localized_subalgebra_jacobian
import Proofs.transcendence_basis_transfer_2
set_option autoImplicit false

namespace transcendence_main_conjectures.derivation_valuation_discriminant.C
open IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J
variable {k K M σ : Type} [Field k] [Field K] [Field M] [Algebra k M] (δ : Derivation k M M) {f g y : M}
theorem trace_and_rank_formula {F : Type} [Field F] [CharZero F] [Algebra F M] (h : ∀ c, δ (algebraMap F M c) = 0) (n : δ f ≠ 0) : Transcendental F f := fun a => by
  have e : ∀ p : Polynomial F, δ (Polynomial.aeval f p) = Polynomial.aeval f p.derivative * δ f := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [map_add, a, b, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial, δ.leibniz, δ.leibniz_pow, h, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  exact mul_ne_zero ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F f)) n (by rw [← e, minpoly.aeval, map_zero])
theorem log_deriv_product_rule_log_derivative_valuation_ring (a : f ≠ 0) (b : g ≠ 0) : δ (f * g) / (f * g) = δ f / f + δ g / g := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a b, add_comm, mul_comm g]
theorem log_deriv_power_rule_log_derivative_valuation_ring (a : f ≠ 0) (n : ℤ) : δ (f ^ n) / f ^ n = n * (δ f / f) := by
  rw [δ.leibniz_zpow, zpow_sub_one₀ a, smul_eq_mul, zsmul_eq_mul, div_eq_iff (zpow_ne_zero n a)]
  ring
theorem iterate_F_R (s : Finset σ) {f : σ → M} (a : ∀ i, f i ≠ 0) : δ (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, δ (f i) / f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, log_deriv_product_rule_log_derivative_valuation_ring δ (a i) (Finset.prod_ne_zero_iff.2 fun i _ => a i), ih]
theorem eventually_valuation_power_lt_one {I : ValuationSubring M} [IsDiscreteValuationRing I] (un : uniform_random_variable I y⁻¹) (f : M) : ∃ c : ℕ, I.valuation f ≤ I.valuation y ^ c := by
  by_cases m : f ∈ I
  · exact ⟨0, ((I.valuation_le_one_iff _).2 m).trans_eq (pow_zero _).symm⟩
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => m (e ▸ zero_mem I)
  obtain ⟨ϖ, p⟩ := IsDiscreteValuationRing.exists_irreducible I
  obtain ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (⟨f⁻¹, (I.mem_or_inv_mem f).resolve_left m⟩ : I)) (fun e => inv_ne_zero pair_zero_eq_encode_decode_state (congrArg Subtype.val e)) p
  obtain ⟨u, e⟩ := a.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (p.maximalIdeal_eq ▸
    (I.valuation_lt_one_iff ⟨y⁻¹, (I.valuation_le_one_iff _).1 un.2.1.le⟩).2 un.2.1)) n)
  replace e : y⁻¹ ^ n = f⁻¹ * u := congrArg Subtype.val e
  rw [eq_inv_mul_iff_mul_eq₀ pair_zero_eq_encode_decode_state, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero n (inv_eq_zero.not.1 un.1))] at e
  exact ⟨n, by rw [e, map_mul, map_pow]; exact mul_le_of_le_one_left' (I.valuation_le_one u)⟩
theorem transcendence_degree_lower_bound_log_derivative_valuation_ring {A B : Type} [Field A] [Field B] [Algebra A M] [Algebra B M] [Algebra B K] [Algebra K M] [IsScalarTower B K M] (ty : Transcendental K y)
    (n : ¬ Algebra.IsAlgebraic B K) (f : A →+* B) (h : ∀ x, algebraMap A M x = algebraMap B M (f x)) : 2 ≤ Algebra.trdeg A M := by
  let _ := f.toAlgebra
  have : IsScalarTower A B M := .of_algebraMap_eq h
  have := Algebra.transcendental_iff_not_isAlgebraic.2 n
  have : Algebra.Transcendental K M := ⟨y, ty⟩
  rw [← trdeg_add_eq A B, ← trdeg_add_eq B K, ← one_add_one_eq_two]
  exact le_add_left (add_le_add (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)) (Cardinal.one_le_iff_pos.2 (trdeg_pos _ _)))
variable [CharZero k] [Fintype σ] [DecidableEq σ]
theorem def_reindex_slice (lifted_char_poly_eval : implies_full_data) (monomial_weight : valuation_extension_property_derivation_approximation_framework) {z ξ : σ → M} {E : σ → Derivation k M M} (teichmuller_rep_eval : tangent_space_structure z E) (n : wronskian_det_derivation_valuation_bounds_6 E ξ ≠ 0) (x0 : ∀ i, ξ i ≠ 0) {a : σ → ℤ} (ha : ∀ i, δ (ξ i) / ξ i = a i)
    {j : σ} (transition_matrix_e7_padic_matrix_and_dense_action : a j ≠ 0) (s : ℤ) : ∃ O π, derivation_on_ideal_derivation_extension_algebraic k O ∧ uniform_random_variable O π ∧ (∀ f ≠ 0, ∀ r : ℤ, δ f / f = r → (r ≠ 0 → O.valuation f ≠ 1) ∧ (r = s → 1 ≤ O.valuation f)) ∧
      ∀ u, (∀ i, u i ∈ O) → O.valuation (wronskian_det_derivation_valuation_bounds_6 E u) ≤ O.valuation π * O.valuation (wronskian_det_derivation_valuation_bounds_6 E ξ / ∏ i, ξ i) := by
  have := char_zero_extension k M
  obtain ⟨N, b, valuation_bound_submodule, index_three, bs, hN⟩ : ∃ (N : Matrix σ σ ℤ) (b : ℤ), N.det ≠ 0 ∧ b ≠ 0 ∧ s * b ≤ 0 ∧ ∀ i, ∑ l, N l i * a l = if j = i then b else 0 := by
    obtain ⟨ε, e0, e⟩ : ∃ ε ≠ (0 : ℤ), s * (ε * a j) ≤ 0 := (le_total (s * a j) 0).elim (fun h => ⟨1, one_ne_zero, by linarith⟩) fun h => ⟨-1, by decide, by linarith⟩
    have d : (Matrix.updateRow 1 j a).det = a j := by rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]; rfl
    refine ⟨ε • (Matrix.updateRow 1 j a).adjugate, ε * a j, ?_, mul_ne_zero e0 transition_matrix_e7_padic_matrix_and_dense_action, e, fun i => ?_⟩
    · rw [Matrix.det_smul, Matrix.det_adjugate, d]
      exact mul_ne_zero (pow_ne_zero _ e0) (pow_ne_zero _ transition_matrix_e7_padic_matrix_and_dense_action)
    · have := congrFun₂ (Matrix.mul_adjugate (Matrix.updateRow 1 j a)) j i
      rw [Matrix.mul_apply, Matrix.updateRow_self, d] at this
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_comm (Matrix.adjugate _ _ _), this, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  obtain ⟨η, h0, hη⟩ : ∃ η : σ → M, (∀ i, η i ≠ 0) ∧ ∀ (d : Derivation k M M) i, d (η i) / η i = ∑ l, N l i * (d (ξ l) / ξ l) :=
    ⟨fun i => ∏ l, ξ l ^ N l i, fun i => Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (x0 l), fun d i =>
      (iterate_F_R d _ fun l => zpow_ne_zero _ (x0 l)).trans (Finset.sum_congr rfl fun l _ => log_deriv_power_rule_log_derivative_valuation_ring d (x0 l) _)⟩
  have he : ∀ i, δ (η i) / η i = (if j = i then b else 0 : ℤ) := fun i => by simp only [hη, ha, ← hN, Int.cast_sum, Int.cast_mul]
  have hj : δ (η j) / η j = b := by rw [he, ite_eq_left rfl]
  have hi : ∀ i ≠ j, δ (η i) = 0 := fun i q => (div_eq_zero_iff.1 (by rw [he, ite_eq_right q.symm, Int.cast_zero])).resolve_right (h0 i)
  have e : wronskian_det_derivation_valuation_bounds_6 E η = (∏ i, η i) * (wronskian_det_derivation_valuation_bounds_6 E ξ / (∏ i, ξ i) * N.det) := by
    rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, wronskian_det_derivation_valuation_bounds_6, wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_mul_row, Int.cast_det, ← Matrix.det_mul, ← Matrix.det_mul_row]
    exact congrArg _ (Matrix.ext fun s i => ((div_eq_iff (h0 i)).1 (hη (E s) i)).trans ((mul_comm _ _).trans (congrArg _ (Finset.sum_congr rfl fun l _ =>
      (mul_comm _ _).trans (congrArg (· * _) (div_eq_inv_mul _ _))))))
  have tb := derivation_approximation_framework.valuation_approximation_main.degree_bound_structure.derivation_preserves_transcendence_basis teichmuller_rep_eval.tb (D := E) (h := η) (e ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
    (mul_ne_zero (div_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => x0 i)) (Int.cast_ne_zero.2 valuation_bound_submodule)))
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k M, ∀ f, f ∈ F ↔ δ f = 0 :=
    ⟨{ carrier := {f | δ f = 0}
       mul_mem' := fun {f g} (p : _ = _) (q : _ = _) => (δ.leibniz f g).trans (by rw [p, q, smul_zero, smul_zero, add_zero])
       add_mem' := fun {f g} (p : _ = _) (q : _ = _) => (map_add δ f g).trans (by rw [p, q, add_zero])
       algebraMap_mem' := δ.map_algebraMap
       inv_mem' := fun f (p : _ = _) => (δ.leibniz_inv f).trans (by rw [p, smul_zero]) }, fun _ => .rfl⟩
  obtain ⟨O, -, t1, un⟩ := exists_valuation_subring_for_prime_derivation_valuation_bounds_6 (f := (Polynomial.aeval (R := F) (η j)).toRingHom) (transcendental_iff_injective.1 (trace_and_rank_formula δ (fun c => (hF _).1 c.2) fun z =>
    index_three (Int.cast_eq_zero.1 (hj.symm.trans (by rw [z, zero_div]))))) Polynomial.prime_X
  replace t1 : O.valuation (η j) < 1 := by simpa using t1
  replace un : ∀ f ≠ 0, δ f = 0 → O.valuation f = 1 := fun f p q => by
    simpa using un (.C ⟨f, (hF f).2 q⟩) fun d => p (congrArg Subtype.val (Polynomial.coeff_C_zero.symm.trans (Polynomial.X_dvd_iff.1 d)))
  obtain ⟨height_data_distance, -, ⟨π, monic_polynomial_eval⟩, -, lt, -⟩ := monomial_weight k M teichmuller_rep_eval.fg σ O η j ⟨tb, t1, fun P p q => un _ (mt (algebraicIndependent_iff.1 tb.1 P) p) ((hF _).1 (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d m => mul_mem (F.algebraMap_mem _) (prod_mem fun i w => pow_mem ((hF _).2 (hi i fun z => q ((MvPolynomial.mem_vars_iff_mem_support j).2 ⟨d, m, z ▸ w⟩))) _)))⟩
  obtain ⟨⟨Δ, lifted_char_poly_result, -⟩, ch⟩ := lifted_char_poly_eval k M teichmuller_rep_eval.fg σ η tb
  have substitution_hom : ∀ f ≠ 0, 0 < O.valuation f := fun f => (Valuation.pos_iff _).2
  refine ⟨O, π, height_data_distance, monic_polynomial_eval, fun f p r h => ?_, fun u m => ?_⟩
  · have w := mul_ne_zero (zpow_ne_zero b p) (zpow_ne_zero (-r) (h0 j))
    have := un _ w ((div_eq_zero_iff.1 (by rw [log_deriv_product_rule_log_derivative_valuation_ring δ (left_ne_zero_of_mul w) (right_ne_zero_of_mul w), log_deriv_power_rule_log_derivative_valuation_ring δ p, log_deriv_power_rule_log_derivative_valuation_ring δ (h0 j), h, hj, Int.cast_neg]; ring)).resolve_right w)
    rw [map_mul, map_zpow₀, map_zpow₀, zpow_neg, mul_inv_eq_one₀ (zpow_pos (substitution_hom _ (h0 j)) r).ne'] at this
    refine ⟨fun q z => q ((zpow_eq_one_iff_right₀ zero_le t1.ne).1 (by rw [← this, z, one_zpow])), fun q => not_lt.1 fun z => ?_⟩
    refine (zpow_lt_one₀ (substitution_hom f p) z (mul_self_pos.2 index_three)).not_ge ?_
    rw [zpow_mul, this, ← zpow_mul, q]
    exact one_le_zpow_of_nonpos₀ (substitution_hom _ (h0 j)) t1.le bs
  · have := monic_polynomial_eval.2.2 _ ((lt Δ lifted_char_poly_result u).2 m)
    rw [(ch z E teichmuller_rep_eval).2 Δ lifted_char_poly_result u, e, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_single j (fun i _ q => un _ (h0 i) (hi i q)) fun q => (q (Finset.mem_univ j)).elim,
      un _ (Int.cast_ne_zero.2 valuation_bound_submodule) (δ.map_intCast _), mul_one, mul_right_comm, ← map_mul, mul_comm (η j)]
    exact mul_le_mul' this le_rfl
variable [Algebra k K] [Algebra K M] [IsScalarTower k K M] {R : ℕ → Submodule k K} {c : ℕ}
omit [CharZero k] in
theorem color_indicator (ty : Transcendental K y) {n : ℕ} {g : K} (h : algebraMap K M g * y ^ n ∈ Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}) : g ∈ R n := by
  obtain ⟨p, e, m⟩ : ∃ p : Polynomial K, Polynomial.aeval y p = algebraMap K M g * y ^ n ∧ p.coeff n ∈ R n := by
    refine Submodule.span_induction (p := fun f _ => ∃ p : Polynomial K, Polynomial.aeval y p = f ∧ p.coeff n ∈ R n) ?_ ⟨0, map_zero _, zero_mem _⟩ ?_ ?_ h
    · rintro _ ⟨a, -, g, m, rfl⟩
      refine ⟨.monomial a g, Polynomial.aeval_monomial _, ?_⟩
      rw [Polynomial.coeff_monomial]
      split_ifs with q
      exacts [q ▸ m, zero_mem _]
    · rintro _ _ - - ⟨p, rfl, a⟩ ⟨q, rfl, b⟩
      exact ⟨p + q, map_add _ _ _, Polynomial.coeff_add p q n ▸ add_mem a b⟩
    · rintro t _ - ⟨p, rfl, a⟩
      exact ⟨algebraMap k K t • p, by rw [map_smul, algebraMap_smul], by rw [Polynomial.coeff_smul, algebraMap_smul]; exact Submodule.smul_mem _ t a⟩
  rwa [transcendental_iff_injective.1 ty (e.trans (Polynomial.aeval_monomial _).symm), Polynomial.coeff_monomial, ite_eq_left rfl] at m
omit [CharZero k] in
theorem pair_satisfies (ty : Transcendental K y) {S : Set K} (n : ¬ Algebra.IsAlgebraic (adjoin k S) K) {T : Set M} (h : T ⊆ algebraMap K M '' S) : 2 ≤ Algebra.trdeg (adjoin k T) M := by
  have le : adjoin k T ≤ (adjoin k S).map (IsScalarTower.toAlgHom k K M) := adjoin_le_iff.2 (h.trans (image_mono (subset_adjoin k S)))
  let e := (adjoin k S).equivMap (IsScalarTower.toAlgHom k K M)
  exact transcendence_degree_lower_bound_log_derivative_valuation_ring ty n (e.symm.toAlgHom.comp (IntermediateField.inclusion le)).toRingHom fun x => (congrArg Subtype.val (e.apply_symm_apply (IntermediateField.inclusion le x))).symm
variable {z : σ → K} {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (teichmuller_rep_eval : tangent_space_structure z D) (lift_to_zmod_p_pow : tangent_space_structure (Option.elim · y (algebraMap K M ∘ z)) E)
include teichmuller_rep_eval lift_to_zmod_p_pow
theorem eval2_hom_from_base (s : Option σ) (g : K) : E s (algebraMap K M g) = algebraMap K M (s.elim 0 fun b => D b g) := by
  have := teichmuller_rep_eval.adjoin_separable
  refine (chain_property teichmuller_rep_eval.dual (IsScalarTower.toAlgHom k K M) (E s) g).trans ((Finset.sum_congr rfl fun b _ => congrArg (· * _) (lift_to_zmod_p_pow.dual s (some b))).trans ?_)
  cases s <;> simp
theorem y_property_transfer : Transcendental K y :=
  have := char_zero_extension k K
  trace_and_rank_formula (E none) (fun g => (eval2_hom_from_base teichmuller_rep_eval lift_to_zmod_p_pow none g).trans (map_zero _)) (((lift_to_zmod_p_pow.dual none none).trans (ite_eq_left rfl)).trans_ne one_ne_zero)
theorem single_element {f : Option σ → M} {a : Option σ → ℕ} (h : ∀ i, ∃ g, f i = algebraMap K M g * y ^ a i) : ∃ G, y ^ 2 * wronskian_det_derivation_valuation_bounds_6 E f = algebraMap K M G * y ^ (1 + ∑ i, a i) := by
  have : ∀ (s : Option σ) i, ∃ x : K, s.elim y (fun _ => 1) * E s (f i) = y ^ a i * algebraMap K M x := fun s i => by
    obtain ⟨g, e⟩ := h i
    rw [e, Derivation.leibniz, Derivation.leibniz_pow, eval2_hom_from_base teichmuller_rep_eval lift_to_zmod_p_pow, show E s y = _ from lift_to_zmod_p_pow.dual s none]
    cases s with
    | none => exact ⟨a i * g, by cases a i <;> simp; ring⟩
    | some b => exact ⟨D b g, by simp⟩
  choose x hx using this
  have := (Matrix.det_mul_column _ (.of fun s i => E s (f i))).symm.trans ((congrArg _ (Matrix.ext hx)).trans
    (Matrix.det_mul_row (fun i => y ^ a i) ((algebraMap K M).mapMatrix (.of x))))
  rw [← RingHom.map_det, Finset.prod_pow_eq_pow_sum, Fintype.prod_option] at this
  simp only [Option.elim, Finset.prod_const_one, mul_one] at this
  exact ⟨_, by rw [sq, mul_assoc, wronskian_det_derivation_valuation_bounds_6, this, pow_add, pow_one, mul_comm (algebraMap K M _), mul_assoc]⟩
theorem combined_construction (lifted_char_poly_eval : implies_full_data) (monomial_weight : valuation_extension_property_derivation_approximation_framework) {𝒱 : Set (ValuationSubring M)} (hV : ∀ O ∈ 𝒱, ∀ g, cone_small_valuation E O 1 g 1 → O.valuation g ≤ O.valuation (y ^ 2)⁻¹)
    (hU : ∀ a g, g ∈ R a ↔ ∀ O ∈ 𝒱, algebraMap K M g * y ^ a ∈ O)
    (hc : ∀ w > 0, ∀ g ∈ R w, ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, uniform_random_variable O π → cone_small_valuation E O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w * π ^ (w - w ⌈/⌉ w)) 1)
    (transcendence_linear_dependence_from_unique_derivation : ∀ (ξ : Option σ → M) Δ, tangent_space_structure (k := k) ξ Δ → ∀ J ≠ (0 : M), ∀ i₀, 2 ≤ Algebra.trdeg (adjoin k (range fun i => ξ i * Δ i J / J)) M →
      ∃ a ≠ (0 : Option σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : M) * (ξ i * Δ i J / J) = c)
    (al : Algebra.IsAlgebraic (adjoin k (Submodule.span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a} : Set M)) M) :
    ∃ m ≤ 2 * (1 + (Fintype.card σ + 1) * c), 0 < m ∧ R m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ R m, ∃ g' ∈ R m, a = g / g'}) K := by
  have y_is_nonzero : y ≠ 0 := lift_to_zmod_p_pow.tb.1.ne_zero none
  rw [isAlgebraic_adjoin_iff_top, Algebra.adjoin_span] at al
  obtain ⟨ξ, tb, hξ⟩ : ∃ ξ : Option σ → M, IsTranscendenceBasis k ξ ∧ ∀ i, ∃ a ≤ c, ∃ g ∈ R a, ξ i = algebraMap K M g * y ^ a := by
    obtain ⟨t, s, h⟩ := exists_isTranscendenceBasis_subset (R := k) {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap K M g * y ^ a}
    obtain ⟨e⟩ := Cardinal.eq.1 (lift_to_zmod_p_pow.tb.cardinalMk_eq h)
    exact ⟨_, h.comp_equiv e, fun i => s (e i).2⟩
  choose a ac g seq_E6_toM e using hξ
  obtain ⟨⟨Δ, lifted_char_poly_result, -⟩, ch⟩ := lifted_char_poly_eval k M lift_to_zmod_p_pow.fg _ ξ tb
  obtain ⟨n0, ch⟩ := ch _ E lift_to_zmod_p_pow
  have x0 := tb.1.ne_zero
  have optionEquivLeft_preserves_property : ∀ f : Option σ → M, ∀ O ∈ 𝒱, (∀ i, f i ∈ O) → y ^ 2 * wronskian_det_derivation_valuation_bounds_6 E f ∈ O := fun f O m h => (O.valuation_le_one_iff _).1 (by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (hV O m _ ⟨f, h, by simp⟩)).trans_eq (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 y_is_nonzero), map_one]))
  have sig_pair_from_fin3 : ∀ O ∈ 𝒱, ∀ i, ξ i ∈ O := fun O m i => e i ▸ (hU _ _).1 (seq_E6_toM i) O m
  have full_witness_prop := fun O m => optionEquivLeft_preserves_property ξ O m (sig_pair_from_fin3 O m)
  have eisenstein_lambert_series := mul_ne_zero (pow_ne_zero 2 y_is_nonzero) n0
  obtain ⟨G, hG⟩ := single_element teichmuller_rep_eval lift_to_zmod_p_pow fun i => ⟨g i, e i⟩
  generalize left_kernel_of_one_minus_eps : y ^ 2 * wronskian_det_derivation_valuation_bounds_6 E ξ = J at full_witness_prop eisenstein_lambert_series hG
  generalize hA : 1 + ∑ i, a i = A at hG
  have option_product_coproduct_index : algebraMap K M (G * G) * y ^ (2 * A) = J * J := by rw [hG, map_mul]; ring
  have exists_renaming_subgroup : G * G ∈ R (2 * A) := (hU _ _).2 fun O m => option_product_coproduct_index ▸ mul_mem (full_witness_prop O m) (full_witness_prop O m)
  have quaternion_complex_linear_matrix := left_ne_zero_of_mul (option_product_coproduct_index.trans_ne (mul_ne_zero eisenstein_lambert_series eisenstein_lambert_series))
  have γ : ∀ i, ξ i * Δ i J / J ∈ algebraMap K M '' {a | ∃ g ∈ R (2 * A), ∃ g' ∈ R (2 * A), a = g / g'} := fun i => by
    have u : y ^ 2 * wronskian_det_derivation_valuation_bounds_6 E (Function.update ξ i J) = J * Δ i J := by
      rw [ch Δ lifted_char_poly_result, ← mul_assoc, left_kernel_of_one_minus_eps]
      refine congrArg _ ((congrArg _ (Matrix.ext fun s l => ?_)).trans ((Matrix.cramer_apply 1 (fun s => Δ s J) i).symm.trans (by rw [Matrix.cramer_one]; rfl)))
      rcases eq_or_ne l i with rfl | q
      · simp
      · simp [q, lifted_char_poly_result.dual, Matrix.one_apply]
    obtain ⟨H, hH⟩ := single_element teichmuller_rep_eval lift_to_zmod_p_pow (f := Function.update ξ i J) (a := Function.update a i A) fun l => by
      rcases eq_or_ne l i with rfl | q
      · exact ⟨G, by simp [← hG]⟩
      · exact ⟨g l, by simp [q, ← e]⟩
    have s : a i + (1 + ∑ l, Function.update a i A l) = 2 * A := by
      have := Finset.add_sum_erase _ a (Finset.mem_univ i)
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      omega
    have w : ξ i * (J * Δ i J) = algebraMap K M (g i * H) * y ^ (2 * A) := by rw [← u, hH, e i, map_mul, ← s, pow_add]; ring
    refine ⟨_, ⟨g i * H, (hU _ _).2 fun O m => w ▸ mul_mem (sig_pair_from_fin3 O m i) (u ▸ optionEquivLeft_preserves_property _ O m ((Function.forall_update_iff ξ fun _ x => x ∈ O).2 ⟨full_witness_prop O m, fun l _ => sig_pair_from_fin3 O m l⟩)), _, exists_renaming_subgroup, rfl⟩, ?_⟩
    rw [map_div₀, div_eq_div_iff quaternion_complex_linear_matrix eisenstein_lambert_series]
    refine mul_right_cancel₀ (pow_ne_zero (2 * A) y_is_nonzero) ?_
    linear_combination -(ξ i * Δ i J) * option_product_coproduct_index - J * w
  refine ⟨2 * A, Nat.mul_le_mul_left 2 (hA ▸ Nat.add_le_add_left (by simpa using Finset.sum_le_card_nsmul Finset.univ a c fun i _ => ac i) 1), by omega,
    (Submodule.ne_bot_iff _).2 ⟨_, exists_renaming_subgroup, (map_ne_zero _).1 quaternion_complex_linear_matrix⟩, by_contra fun le_add_dup => ?_⟩
  obtain ⟨i, independent_2⟩ : ∃ i, a i ≠ 0 := not_forall.1 fun q => n0 (Matrix.det_eq_zero_of_row_eq_zero none fun i => by
    rw [Matrix.of_apply, e i, q i, pow_zero, mul_one, eval2_hom_from_base teichmuller_rep_eval lift_to_zmod_p_pow]
    exact map_zero _)
  obtain ⟨b, index_three, s, bi, hs⟩ := transcendence_linear_dependence_from_unique_derivation ξ Δ lifted_char_poly_result J eisenstein_lambert_series i (pair_satisfies (y_property_transfer teichmuller_rep_eval lift_to_zmod_p_pow) le_add_dup (range_subset_iff.2 γ))
  obtain ⟨j, commutator_maps_B_to_L⟩ := Function.ne_iff.1 index_three
  obtain ⟨θ, hθ⟩ : ∃ θ : Derivation k M M, ∀ f, θ f = ∑ i, b i * ξ i * Δ i f :=
    ⟨∑ i, ((b i : M) * ξ i) • Δ i, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := M) (M := M)) _ _) f).trans (Finset.sum_apply _ _ _)⟩
  have t1 : ∀ i, θ (ξ i) / ξ i = b i := fun i => by simp [hθ, lifted_char_poly_result.dual, x0 i]
  have t2 : θ J / J = s := by simp only [hθ, Finset.sum_div, ← hs, mul_assoc, mul_div_assoc]
  have p0 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  have q0 := mul_ne_zero p0 (zpow_ne_zero (-1) eisenstein_lambert_series)
  obtain ⟨O, π, height_data_distance, un, fatou_component, hl⟩ := def_reindex_slice θ lifted_char_poly_eval monomial_weight lift_to_zmod_p_pow n0 x0 t1 commutator_maps_B_to_L (b i + a i * (∑ i, b i - s))
  have one := (fatou_component _ (mul_ne_zero (x0 i) (zpow_ne_zero (a i) q0)) _ (by
    rw [log_deriv_product_rule_log_derivative_valuation_ring θ (x0 i) (zpow_ne_zero _ q0), log_deriv_power_rule_log_derivative_valuation_ring θ q0, log_deriv_product_rule_log_derivative_valuation_ring θ p0 (zpow_ne_zero _ eisenstein_lambert_series), iterate_F_R θ _ x0, log_deriv_power_rule_log_derivative_valuation_ring θ eisenstein_lambert_series, t2]
    simp only [t1]
    push_cast
    ring)).2 rfl
  have poly_f := mul_ne_zero (zpow_ne_zero (a i) (x0 j)) (zpow_ne_zero (-a j) (x0 i))
  have comap_uniformizer_surjectivity := (fatou_component _ poly_f (a i * b j) (by
    rw [log_deriv_product_rule_log_derivative_valuation_ring θ (left_ne_zero_of_mul poly_f) (right_ne_zero_of_mul poly_f), log_deriv_power_rule_log_derivative_valuation_ring θ (x0 j), log_deriv_power_rule_log_derivative_valuation_ring θ (x0 i), t1, t1, bi]
    simp)).1 (mul_ne_zero (Int.natCast_ne_zero.2 independent_2) commutator_maps_B_to_L)
  rw [show ξ j ^ (a i : ℤ) * ξ i ^ (-a j : ℤ) = algebraMap K M (g j ^ a i / g i ^ a j) by
    rw [zpow_neg, zpow_natCast, zpow_natCast, e i, e j, mul_pow, mul_pow, ← pow_mul, ← pow_mul', ← div_eq_mul_inv, mul_div_mul_right _ _ (pow_ne_zero _ y_is_nonzero), map_div₀,
      map_pow, map_pow]] at comap_uniformizer_surjectivity poly_f
  obtain ⟨u, valuation_subring_from_family, h⟩ := hc _ (Nat.pos_of_ne_zero independent_2) (g i) (seq_E6_toM i) O height_data_distance (not_forall.1 fun q => comap_uniformizer_surjectivity (((O.valuation_le_one_iff _).2 (q _)).antisymm (by
    rw [← inv_le_one₀ ((Valuation.pos_iff _).2 poly_f), ← map_inv₀, ← map_inv₀]
    exact (O.valuation_le_one_iff _).2 (q _)))) π un
  replace h := h.trans ((one_mul _).trans_le (pow_le_pow_left' (hl u valuation_subring_from_family) _))
  rw [← e, show a i ⌈/⌉ a i = 1 by simpa using smul_ceilDiv (Nat.pos_of_ne_zero independent_2) (1 : ℕ), show (y ^ 2)⁻¹ = (∏ i, ξ i) * J ^ (-1 : ℤ) * (wronskian_det_derivation_valuation_bounds_6 E ξ / ∏ i, ξ i) by
    rw [← left_kernel_of_one_minus_eps, zpow_neg_one]; field_simp, mul_pow, ← mul_assoc, map_mul, map_mul, ← zpow_natCast (_ * _), map_pow, map_pow, mul_pow, ← pow_sub_one_mul independent_2 (O.valuation π),
    mul_comm, mul_assoc, mul_le_mul_iff_right₀ (pow_pos ((Valuation.pos_iff _).2 un.1) _), mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 (div_ne_zero n0 p0)) _)] at h
  exact (h.trans_lt un.2.1).not_ge one
end transcendence_main_conjectures.derivation_valuation_discriminant.C
