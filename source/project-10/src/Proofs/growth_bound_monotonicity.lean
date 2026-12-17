module
public import Proofs.height_bound_conjecture
public import Proofs.place_bound_existence
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.height_bound_specialization bounded_height_framework.V.height_bound_specialization.weak_weight_structure bounded_height_framework.V.algebraic_independence_bounding.Field
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs nat_abs_sum_add_le_algebraic_height_bounds_5 nat_abs_sum_neg_algebraic_height_bounds_5 nat_abs_sum_monomial_algebraic_height_bounds_5 nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 nat_abs_sum_finset_prod_le_algebraic_height_bounds_5
  nat_abs_sum_mul_le_algebraic_height_bounds_5 nat_abs_sum_pow_le_algebraic_height_bounds_5 nat_abs_sum_one_algebraic_height_bounds_5)

section step_finite_decomposition
variable {G : ℕ → ℕ}

private theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem growth_dominates_identity (hG : good_function_structure_probabilistic_independence_bounds G) : id ≤ G := fun b => by
  have := (monotone_growth_bound hG b).1
  simp only [id]
  omega

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (growth_dominates_identity hG) hij b

private theorem growth_super_exponential (hG : good_function_structure_probabilistic_independence_bounds G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
  set a := G b
  have ha : 27 ≤ a := le_trans (by norm_num)
    ((Nat.pow_le_pow_left (show 3 ≤ b + 2 by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (show 3 ≤ b + 2 by omega)).trans (hG.2 b)))
  have h7 : (a + 2) ^ 7 ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : a ^ 5 ≤ (a + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 100 ≤ (a + 2) ^ 2 := by nlinarith
  calc 100 * a ^ 5 ≤ (a + 2) ^ 2 * (a + 2) ^ 5 := Nat.mul_le_mul h2 h5
    _ = (a + 2) ^ 7 := by ring
    _ ≤ G a := h7.trans (hG.2 a)

end step_finite_decomposition

section approximation_condition_weighted_triple_approximation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p)
    (hgh : g ≤ h) : main_estimates_and_descent h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : bounded_dependence_with_constant g y x) (hgh : g ≤ h) : bounded_dependence_with_constant h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding hb hgh, he⟩

private theorem integer_approximation {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : bounded_dependence_with_constant 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change mv_polynomial_coefficient_sum_abs (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (nat_abs_sum_add_le_algebraic_height_bounds_5 _ _).trans ?_
    rw [nat_abs_sum_neg_algebraic_height_bounds_5, X, C_apply, nat_abs_sum_monomial_algebraic_height_bounds_5, nat_abs_sum_monomial_algebraic_height_bounds_5]
    simp only [Int.natAbs_one]
    omega

private theorem coeff_degree_rename_le {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (rename e p) ≤ mv_polynomial_coefficient_sum_abs p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, nat_abs_sum_monomial_algebraic_height_bounds_5]

private theorem rename_preserved {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : main_estimates_and_descent g p) : main_estimates_and_descent g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (coeff_degree_rename_le e p).trans hp.2⟩

private theorem evaluation_bound_by_degree {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ mv_polynomial_coefficient_sum_abs p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [mv_polynomial_coefficient_sum_abs, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_eq_abs,
    Nat.cast_natAbs, Int.cast_abs]
  have H_product_rule : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left H_product_rule (abs_nonneg _)).trans (mul_one _).le

end approximation_condition_weighted_triple_approximation

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def pair_to_independent_data (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : alg_indep_data_algebraic_independence_bounding where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem approximation_inverse_height_bound_implication_chain (hL : size_bound_class.entropy_admissibility G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : bounded_dependence_with_constant h (P.x ∘ T) a) : bounded_dependence_with_constant (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (pair_to_independent_data P T hT) h a a ha ha).2.2.2.1

private theorem approximation_product_height_bound_implication_chain (hL : size_bound_class.entropy_admissibility G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : bounded_dependence_with_constant h (P.x ∘ T) a) (hb : bounded_dependence_with_constant h (P.x ∘ T) b) :
    bounded_dependence_with_constant (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (pair_to_independent_data P T hT) h a b ha hb).2.1

private theorem approximation_combination (hL : size_bound_class.entropy_admissibility G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, bounded_dependence_with_constant h (P.x ∘ T) (w l))
    (hx : bounded_rational_expression h w x) : bounded_dependence_with_constant (G h) (P.x ∘ T) x :=
  (hL.2.1 (pair_to_independent_data P T hT) h ι).1 w x hw hx

private theorem pair_size_bound {g : ℕ} (hP : pair_good_condition g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem approximation_quadruple_iterate (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {g : ℕ}
    (hP : pair_good_condition g P T) (hD : pair_orthogonality_condition P T) (v : Fin P.n → P.K)
    (boolean_component_weight : ∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (v i)) :
    bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio v) := by
  have hn : P.n ≤ G g := (pair_size_bound hP).trans (by have := (monotone_growth_bound hG g).1; omega)
  have homogeneous_poly_deriv_at_zero : ∀ i j, bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (P.shift_deriv j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (pair_to_independent_data P T hP.2.1) (G g) (P.shift_deriv j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (boolean_component_weight i)
    refine monotone_in_degree_parameter_height_bound_implication_chain (integer_approximation _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (monotone_growth_bound hG g).2.2; omega)
    change P.shift_deriv j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have h_p_divides : ∀ i j, bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.shift_deriv j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact approximation_product_height_bound_implication_chain hL hP.2.1 (homogeneous_poly_deriv_at_zero i j) (approximation_inverse_height_bound_implication_chain hL hP.2.1 (boolean_component_weight i))
  exact (hL.2.1 (pair_to_independent_data P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (iterate_monotone_teichmuller_lift_construction_3 hG (show 1 ≤ 3 by norm_num) g)) h_p_divides

private theorem iterate_five_preserves_property (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {g : ℕ}
    (hP : pair_good_condition g P T) (hD : pair_orthogonality_condition P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f) (hC : construction_good_condition g C) (i : Fin N) :
    bounded_dependence_with_constant (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.adjoin_subalgebra t = 0),
      eval_ratio_polynomial P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : eval_ratio_polynomial P (C.adjoin_subalgebra t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold eval_ratio_polynomial at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have h_implication_2 : G g ≤ G^[4] g := iterate_monotone_teichmuller_lift_construction_3 hG (show 1 ≤ 4 by norm_num) g
  have h_g4_le_a : g ≤ G^[4] g := (growth_dominates_identity hG g).trans h_implication_2
  have pow_four_pos : 4 * g ≤ G^[4] g := (by have := (monotone_growth_bound hG g).1; omega : 4 * g ≤ G g).trans h_implication_2
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.adjoin_subalgebra t)) fun j => P.x j / P.x (C.adjoin_subalgebra t))
      fun q => P.determinant_ratio (C.u t q.1 q.2)
  have hW : ∀ l, bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (hP.2.2.1 (C.adjoin_subalgebra t)) h_g4_le_a
    · change bounded_dependence_with_constant _ _ (P.x j / P.x (C.adjoin_subalgebra t))
      rw [div_eq_mul_inv]
      exact monotone_in_degree_parameter_height_bound_implication_chain (approximation_product_height_bound_implication_chain hL hT (monotone_in_degree_parameter_height_bound_implication_chain (hP.2.2.1 j) (growth_dominates_identity hG g))
        (approximation_inverse_height_bound_implication_chain hL hT (hP.2.2.1 (C.adjoin_subalgebra t))))
        (iterate_monotone_teichmuller_lift_construction_3 hG (show 2 ≤ 4 by norm_num) g)
    · exact approximation_quadruple_iterate hG hL hP hD _ fun i =>
        approximation_combination hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have hX : ∀ q,
      mv_polynomial_coefficient_sum_abs (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, nat_abs_sum_monomial_algebraic_height_bounds_5, Int.natAbs_one]
  have total_coeff_degree : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have l_ne_one : mv_polynomial_coefficient_sum_abs (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pseudo_rank_sum × Fin m)) ℤ))
        ≤ C.pseudo_rank_sum * 2 ^ g := by
    refine (nat_abs_sum_mul_le_algebraic_height_bounds_5 _ _).trans ?_
    refine (Nat.mul_le_mul ((nat_abs_sum_pow_le_algebraic_height_bounds_5 _ _).trans (by rw [hX, one_pow]))
      ((nat_abs_sum_finset_sum_le_algebraic_height_bounds_5 _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (nat_abs_sum_mul_le_algebraic_height_bounds_5 _ _).trans ?_
    refine (Nat.mul_le_mul ((coeff_degree_rename_le _ _).trans (hC.2.2.1 t i a).2)
      ((nat_abs_sum_finset_prod_le_algebraic_height_bounds_5 _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have h_upper_bound : C.pseudo_rank_sum ≤ 2 ^ g :=
    (show C.pseudo_rank_sum ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  refine Function.iterate_succ_apply' G 4 g ▸ approximation_combination hL hT hW ⟨_, _,
    poly_degree_monotone_algebraic_independence_bounding (⟨total_coeff_degree.trans (by have := hC.1; omega), l_ne_one.trans ?_⟩ : main_estimates_and_descent (4 * g) _) pow_four_pos,
    poly_degree_monotone_algebraic_independence_bounding (rename_preserved (Sum.inl ∘ some) (hC.2.1 t).1) h_g4_le_a, ?_, ?_⟩
  · calc C.pseudo_rank_sum * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ h_upper_bound
      _ = 2 ^ (2 * g) := by ring
      _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rwa [aeval_rename]
  · have he := C.expand t i
    unfold eval_ratio_polynomial at he
    simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
    change aeval (fun j => P.x j / P.x (C.adjoin_subalgebra t)) (C.s t) * f i =
      P.x (C.adjoin_subalgebra t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.adjoin_subalgebra t)) (C.c t i a) *
        ∏ l, P.determinant_ratio (C.u t a l)
    rw [← he]
    have := pow_ne_zero k (P.x_ne (C.adjoin_subalgebra t))
    field_simp

end Laws

theorem implication_chain_step_13_height_bound_implication_chain_3 : implication_chain_step_13_height_bound_implication_chain_2 := by
  classical
  intro G G' h_inj_result hL g P T m k N f C hf hP hD hC
  have hG := h_inj_result.1
  have hT := hP.2.1
  have h_pos_zero_two : ∀ {i x}, i ≤ 99 → bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) x → bounded_dependence_with_constant (G' g) (P.x ∘ T) x :=
    fun hi hx => monotone_in_degree_parameter_height_bound_implication_chain hx ((iterate_monotone_teichmuller_lift_construction_3 hG hi g).trans (h_inj_result.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, sieve_bound⟩ := P.proper
  have hu : ∀ t a l i, bounded_dependence_with_constant (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => approximation_combination hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have left_kernel_of_one_minus_eps : ∀ t a l, bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio (C.u t a l)) :=
    fun t a l => approximation_quadruple_iterate hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (monotone_growth_bound hG g).1
  have h_abs_bound_2 : 2 ^ g ≤ a := (monotone_growth_bound hG g).2.1
  have imaginary_part_inequality : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (pair_size_bound hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (growth_super_exponential hG (by have := C.den_pos; omega)).trans
      ((iterate_monotone_teichmuller_lift_construction_3 hG (show 2 ≤ 99 by norm_num) g).trans (h_inj_result.2 g))
  have h_pow_le_2 : a ≤ a ^ 5 := le_self_pow₀ imaginary_part_inequality (by norm_num)
  have h_iterate_product_bound_2 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right imaginary_part_inequality (by norm_num)
  have h_iterate_product_bound : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right imaginary_part_inequality (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m // P.determinant_ratio (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m) ⊕ (Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m)) ⊕
      ((Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m × Fin P.n) ⊕
        (Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.determinant_ratio (C.u q.1 q.2.1 q.2.2))
            fun q => (P.determinant_ratio (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m //
        P.determinant_ratio (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
      gcongr <;> omega
    have : a * (a * a) = a ^ 3 := by ring
    have : a * (a * a * a * a + 1) = a ^ 5 + a := by ring
    linarith
  ·
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ (a + a) + ((a + 2) + ((a * (a * a) + a * (a * a)) +
          (a * (a * (a * a)) + a * (a * (a * a))))) := by gcongr <;> omega
      _ ≤ 100 * a ^ 5 := by
        have : a * (a * a) = a ^ 3 := by ring
        have : a * (a * (a * a)) = a ^ 4 := by ring
        nlinarith
      _ ≤ G' g := hgg
  ·
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases q with ((b | b) | ((i | (_ | _)) | ((q | q) | (q | q))))
    · exact h_pos_zero_two (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact h_pos_zero_two (i := 1) (by norm_num) (approximation_inverse_height_bound_implication_chain hL hT (hP.2.2.1 b))
    · exact h_pos_zero_two (by norm_num) (iterate_five_preserves_property hG hL hP hD C hC i)
    · refine h_pos_zero_two (i := 2) (by norm_num) (approximation_inverse_height_bound_implication_chain hL hT (approximation_combination hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change mv_polynomial_coefficient_sum_abs (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [nat_abs_sum_one_algebraic_height_bounds_5]
      exact Nat.one_le_two_pow
    · exact h_pos_zero_two (i := 6) (by norm_num)
        (approximation_inverse_height_bound_implication_chain hL hT (iterate_five_preserves_property hG hL hP hD C hC i₀))
    · exact h_pos_zero_two (by norm_num) (left_kernel_of_one_minus_eps _ _ _)
    · exact h_pos_zero_two (i := 5) (by norm_num) (approximation_inverse_height_bound_implication_chain hL hT (left_kernel_of_one_minus_eps _ _ _))
    · exact h_pos_zero_two (i := 1) (by norm_num) (hu _ _ _ _)
    · exact h_pos_zero_two (i := 2) (by norm_num) (approximation_inverse_height_bound_implication_chain hL hT (hu _ _ _ _))
  ·
    intro F _ _ z h_z
    have mem : ∀ q, gen q ∈ z.A := fun q => h_z _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have h_in_restrict_support : ∀ t a l, P.determinant_ratio (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.determinant_ratio (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
    have hy : z.val (f i₀) ≠ 0 := (ultrafilter_val_inv z (hf i₀) hfi hi₀).2
    choose q_parameter bound_A_by_F squared_polynomial_bound hbF huF using fun w : FinitePlace F =>
      finite_place_bound_existence P C z hx hxi hf h_in_restrict_support hum hui hy
        (R := C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose binary_op_e_definable aI h_sum_bound_5 h_b_in_ideal using fun w : InfinitePlace F =>
      infinite_place_bound_existence P C z hx hxi hf h_in_restrict_support hy
        (R := C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (full_reduction_construction := 2 ^ g) w
        (fun t ξ hξ => (evaluation_bound_by_degree w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (evaluation_bound_by_degree w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (ultrafilter_val_inv z (h_in_restrict_support _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (ultrafilter_val_inv z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(binary_op_e_definable w, aI w, l), h_sum_bound_5 w l⟩, fun l w => e.symm ⟨(q_parameter w, bound_A_by_F w, l), squared_polynomial_bound w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (valuation_aeval_mem_and_commutes z P.x hx (P.g j₀)).2]
      exact (ultrafilter_val_inv z (valuation_aeval_mem_and_commutes z P.x hx (P.g j₀)).1 hgi sieve_bound).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using h_b_in_ideal w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
