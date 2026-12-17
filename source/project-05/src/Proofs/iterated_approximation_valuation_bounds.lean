module
public import Proofs.jacobian_recursive_id
public import Proofs.bounded_poly_cardinality
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
open Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding height_and_valuation_bounds schanuel_main_existence_2.bounded_polynomial_finset

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem order_monotone_in_degree {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure m P) (h : m ≤ m') :
    bounded_height_number_field_structure m' P :=
  (bounded_poly_closure_properties_holds σ σ m m' P 0).1 h hP

private theorem evaluation_divisibility_monotone {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : bounded_dependence_with_constant m y x) : bounded_dependence_with_constant m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, order_monotone_in_degree hb h, he⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : bounded_dependence_with_constant m y 0 :=
  ⟨X none, X_ne_zero _, order_monotone_in_degree ((bounded_poly_closure_properties_holds (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem card_sum_le_g (hΦ : Φ.setup_satisfies_conditions g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem n_le_g (hΦ : Φ.setup_satisfies_conditions g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra kernel_nonzero
    rw [if_neg kernel_nonzero] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem valuation_of_D (hΦ : Φ.setup_satisfies_conditions g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    bounded_dependence_with_constant m (vars_avoiding_subgroup c U ξ T) (Φ.D i (vars_avoiding_subgroup c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (vars_avoiding_subgroup c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (by have := hΦ.2.1; omega)
  | inr t => exact evaluation_divisibility_monotone hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem is_approximable {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : bounded_rational_expression m ξ (ξ l / ξ b) ∧ bounded_rational_expression m ξ (perturbed_ratio ξ b β l) := by
  have hX : ∀ i, bounded_height_number_field_structure m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    order_monotone_in_degree ((bounded_poly_closure_properties_holds (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have h_idempotent_eq : bounded_height_number_field_structure m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    order_monotone_in_degree ((bounded_poly_closure_properties_holds (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((bounded_poly_closure_properties_holds (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((bounded_poly_closure_properties_holds (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : bounded_rational_expression m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold perturbed_ratio
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, h_idempotent_eq, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem count_scaled (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with ha_def_2
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have reduction_coordinate_height_dichotomy : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact reduction_coordinate_height_dichotomy.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.lift_iterate_monotone (i := 2) (j := 3) (by norm_num) le_rfl

private def eval_option_mv_poly {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem eval_option_mv_poly_eval_eq {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (eval_option_mv_poly v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold eval_option_mv_poly
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem eval_option_mv_poly_ne_zero {σ : Type} {v : σ → K} (boolean_component_weight : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : eval_option_mv_poly v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [boolean_component_weight.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold eval_option_mv_poly
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem eval_option_mv_poly_degree_bound {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : bounded_height_number_field_structure e H) : (eval_option_mv_poly v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((bounded_poly_closure_properties_holds σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev height_data_structure_ultrafilter_limit_independence (g : ℕ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem good_pair_finite_and_bounded (hG : good_function_structure_probabilistic_independence_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) :
    Finite (height_data_structure_ultrafilter_limit_independence g Φ c U T) ∧ Nat.card (height_data_structure_ultrafilter_limit_independence g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (bounded_coefficient_monomial_finset (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ bounded_height_number_field_structure g H
  let F : Finset K := S.biUnion fun H => (eval_option_mv_poly (vars_avoiding_subgroup c U ξ T) H).roots.toFinset
  have hmem : ∀ β : height_data_structure_ultrafilter_limit_independence g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_nonneg_13⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨bounded_poly_membership_bounded_polynomial_finset h_second_component_16, h_alg_indep_apply, h_second_component_16⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (eval_option_mv_poly_ne_zero hΦ.2.2.2.2.1 h_alg_indep_apply), Polynomial.IsRoot,
      eval_option_mv_poly_eval_eq]
    exact h_nonneg_13
  let f : height_data_structure_ultrafilter_limit_independence g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (height_data_structure_ultrafilter_limit_independence g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (eval_option_mv_poly_degree_bound _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := card_sum_le_g hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (bounded_polynomial_card_bound.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (height_data_structure_ultrafilter_limit_independence g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (n_le_g hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := count_scaled hG g

theorem constants_algebraically_independent (hΦ : Φ.setup_satisfies_conditions g c U T) (j : γ) :
    bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_nonneg_13⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => h_alg_indep_apply (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (bounded_poly_closure_properties_holds (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 h_second_component_16 _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (vars_avoiding_subgroup c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, h_nonneg_13, map_zero]

theorem interpolant_base_case (hΦ : Φ.setup_satisfies_conditions g c U T) (l : Fin (r + 1)) :
    bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem quotient_and_perturbed_ratio_dependence (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (ξ l / ξ b) ∧
      bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (perturbed_ratio ξ b β l) := by
  obtain ⟨-, h_intro_var_38, -⟩ := hL
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := U ⊕ T, y := vars_avoiding_subgroup c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, bounded_dependence_with_constant (G g) E.y (ξ l) := fun l => evaluation_divisibility_monotone (hG.le_iterate_self 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.grows_at_least_b_plus_two g; omega
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := is_approximable hb β l h2
  exact ⟨(h_intro_var_38 E (G g) (Fin (r + 1))).1 ξ _ hw integral_valued_implies_bounded_denominator, (h_intro_var_38 E (G g) (Fin (r + 1))).1 ξ _ hw norm_inv_two_rat_le_one⟩

theorem inverse_and_derivative_ratio_conditions (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : bounded_dependence_with_constant m (vars_avoiding_subgroup c U ξ T) u) (i : Fin Φ.n) :
    bounded_dependence_with_constant (G^[3] m) (vars_avoiding_subgroup c U ξ T) u⁻¹ ∧ bounded_dependence_with_constant (G^[3] m) (vars_avoiding_subgroup c U ξ T) (Φ.D i u / u) := by
  haveI := scalar_tower_rat_k_K (k := k) (K := K)
  obtain ⟨h_extra_34, -, -, -, -, -, -, h_theta_transform, -⟩ := hL
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := U ⊕ T, y := vars_avoiding_subgroup c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (card_sum_le_g hΦ).trans hm
  have hinv : bounded_dependence_with_constant (G m) E.y u⁻¹ := (h_extra_34 E m u u hu hu).2.2.2.1
  have hD : bounded_dependence_with_constant (G m) E.y (Φ.D i u) :=
    h_theta_transform E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, valuation_of_D hΦ i hm⟩ hu
  have hq : bounded_dependence_with_constant (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (h_extra_34 E (G m) _ _ hD hinv).2.1
  exact ⟨evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem jacobian_determinant_dependence (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, bounded_dependence_with_constant m (vars_avoiding_subgroup c U ξ T) (y i)) :
    bounded_dependence_with_constant (G^[5] m) (vars_avoiding_subgroup c U ξ T) (jacobian_determinant_height_and_valuation_bounds Φ y) := by
  have h_p_divides : ∀ a t, bounded_dependence_with_constant (G^[3] m) (vars_avoiding_subgroup c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (inverse_and_derivative_ratio_conditions hL hG hΦ hm (hy a) t).2
  obtain ⟨-, h_intro_var_38, -⟩ := hL
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := U ⊕ T, y := vars_avoiding_subgroup c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((n_le_g hΦ).trans hm).trans (hG.le_iterate_self 3 m)
  have h := (h_intro_var_38 E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => h_p_divides a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact evaluation_divisibility_monotone (hG.lift_iterate_monotone (by norm_num) le_rfl) h

end valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
