module
public import Proofs.derivation_extension_bounds
import Proofs.fast_growing_iterate_bounds
import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

private theorem evaluation_divisibility_monotone {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 0 :=
  ⟨X none, X_ne_zero _, polynomial_l1_norm_height.degree_of_variable _, by simp⟩

private theorem exists_nonvanishing_derivative_at_root_approximation_derivation_extension {K : Type} [Field K] [CharZero K] {P : Polynomial K} {x : K} (hP : P ≠ 0)
    (hx : P.eval x = 0) : ∃ n, (Polynomial.derivative^[n] P).eval x = 0 ∧
      (Polynomial.derivative (Polynomial.derivative^[n] P)).eval x ≠ 0 := by
  have hm : 0 < P.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hP).2 hx
  obtain ⟨n, hn⟩ : ∃ n, P.rootMultiplicity x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  refine ⟨n, Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  have h := Polynomial.eval_iterate_derivative_rootMultiplicity (p := P) (t := x)
  have h0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hP
  rw [hn, Function.iterate_succ_apply'] at h
  rw [hn] at h0
  rw [h, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h0

private theorem height_preserved_under_iterated_derivative {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : has_nat_size.inverse_and_integer_relation_preservation G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ}
    {P : Polynomial E.K} (hd : P.natDegree ≤ g) (hc : ∀ j, bounded_dependence_with_constant g E.y (P.coeff j)) (n k : ℕ) :
    bounded_dependence_with_constant (G^[3] g) E.y ((Polynomial.derivative^[n] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hk : k + n ≤ g
  · have hc₁ : bounded_dependence_with_constant (G g) E.y (P.coeff (k + n)) := evaluation_divisibility_monotone (hG.le_iterate_self 1 g) (hc _)
    have hc₂ : bounded_dependence_with_constant (G (G g)) E.y (P.coeff (k + n)) := evaluation_divisibility_monotone (hG.le_iterate_self 2 g) (hc _)
    have hb : (((k + n).descFactorial n : ℕ) : ℤ).natAbs ≤ 2 ^ G g := by
      rw [Int.natAbs_natCast]
      calc (k + n).descFactorial n ≤ (k + n) ^ n := Nat.descFactorial_le_pow _ _
        _ ≤ (g + 2) ^ (g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ 2 ^ G g := Nat.lt_two_pow_self.le
    have h₁ := (hA E (G g) _ _ hc₁ hc₁).2.2.2.2.2 _ hb
    have h₂ := (hA E (G (G g)) _ _ h₁ hc₂).2.1
    rw [Int.cast_natCast] at h₂
    exact h₂
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact evaluation_divisibility_monotone (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega) (divisibility_at_zero_divisibility_degree_wronskian_bound _)

private abbrev variable_type_approximation_derivation_extension (τ : Type) (g : ℕ) : Type := τ ⊕ (Fin (g + 1) ⊕ Unit)

private def elem_poly {τ : Type} {g : ℕ} (k : Fin (g + 1)) (o : Option τ) : variable_type_approximation_derivation_extension τ g :=
  o.elim (Sum.inr (Sum.inl k)) Sum.inl

private def equations {τ : Type} (g : ℕ) (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) :
    variable_type_approximation_derivation_extension τ g → MvPolynomial (variable_type_approximation_derivation_extension τ g) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (elem_poly k) (R k))
    fun _ => ∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ))

private theorem pderiv_rename_irrelevant_var {σ ι : Type} (f : σ → ι) (p : MvPolynomial σ ℤ) {l : ι}
    (hl : ∀ s, f s ≠ l) : pderiv l (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact hl s hs

private theorem system_has_solution {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] {g : ℕ} (y : τ → K)
    (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) (Q : Polynomial K) (x : K) (pt : variable_type_approximation_derivation_extension τ g → K)
    (hpy : ∀ t, pt (Sum.inl t) = y t) (hpq : ∀ k, pt (Sum.inr (Sum.inl k)) = Q.coeff k)
    (hpx : pt (Sum.inr (Sum.inr ())) = x) (hq_exists : Q.natDegree < g + 1) (hQ : Q.eval x = 0)
    (hQ' : (Polynomial.derivative Q).eval x ≠ 0)
    (r_nonneg : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (R k) = 0)
    (hR1 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (pderiv none (R k)) ≠ 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map Function.Embedding.inl) (equations g R) pt := by
  classical
  have hcomp : ∀ k, pt ∘ elem_poly k = fun o : Option τ => o.elim (Q.coeff k) y := fun k => by
    funext o; cases o <;> simp [elem_poly, hpq, hpy]
  have hinj : ∀ k : Fin (g + 1), Function.Injective (elem_poly (τ := τ) k) := fun k a b h => by
    cases a <;> cases b <;> simp_all [elem_poly]
  have hsum : aeval pt (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) :
      MvPolynomial (variable_type_approximation_derivation_extension τ g) ℤ) = Q.eval x := by
    rw [Polynomial.eval_eq_sum_range' hq_exists, ← Fin.sum_univ_eq_sum_range]
    simp [hpq, hpx]
  have homogeneous_poly_deriv_at_zero : aeval pt (pderiv (Sum.inr (Sum.inr ())) (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) *
      X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (variable_type_approximation_derivation_extension τ g) ℤ)) = (Polynomial.derivative Q).eval x := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ hq_exists, ← Fin.sum_univ_eq_sum_range]
    simp [Derivation.leibniz, Derivation.leibniz_pow, hpq, hpx]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨fun i hi => ?_, fun v frame_derivative_formula hd => ?_⟩
  · rcases i with t | k | u
    · exact absurd (by simp) hi
    · simp only [equations, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp]
      exact r_nonneg k
    · simp only [equations, Sum.elim_inr]
      rw [hsum]
      exact hQ
  · have hT : ∀ t, v (Sum.inl t) = 0 := fun t => frame_derivative_formula _ (by simp)
    have hc : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      have h := hd (Sum.inr (Sum.inl k)) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl k))] at h
      · simp only [equations, Sum.elim_inr, Sum.elim_inl] at h
        rw [show (Sum.inr (Sum.inl k) : variable_type_approximation_derivation_extension τ g) = elem_poly k none from rfl, pderiv_rename (hinj k),
          aeval_rename, hcomp] at h
        exact (mul_eq_zero.1 h).resolve_right (hR1 k)
      · intro l _ hl
        rcases l with t | k' | u
        · simp [hT t]
        · have hk : k' ≠ k := fun h => hl (by rw [h])
          simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [pderiv_rename_irrelevant_var _ _ fun s => by cases s <;> simp [elem_poly, Ne.symm hk], map_zero, mul_zero]
        · simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [pderiv_rename_irrelevant_var _ _ fun s => by cases s <;> simp [elem_poly], map_zero, mul_zero]
      · simp
    have hx : v (Sum.inr (Sum.inr ())) = 0 := by
      have h := hd (Sum.inr (Sum.inr ())) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ()))] at h
      · simp only [equations, Sum.elim_inr] at h
        rw [homogeneous_poly_deriv_at_zero] at h
        exact (mul_eq_zero.1 h).resolve_right hQ'
      · intro l _ hl
        rcases l with t | k | u
        · simp [hT t]
        · simp [hc k]
        · exact absurd rfl hl
      · simp
    funext l
    rcases l with t | k | u
    · exact hT t
    · exact hc k
    · exact hx

private theorem height_restrict_to_inl {K τ β : Type} [CommRing K] [Fintype τ] {a : ℕ} (p : τ ⊕ β → K) (x : K)
    (h : bounded_dependence_with_constant a (fun t : (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) => p t) x) :
    bounded_dependence_with_constant a (p ∘ Sum.inl) x := by
  classical
  obtain ⟨H, hH, hb, he⟩ := h
  let e : τ ≃ (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) :=
    Equiv.ofBijective (fun t => ⟨Sum.inl t, by simp⟩) ⟨fun a b h => by simpa using h, fun ⟨i, hi⟩ => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨t, rfl⟩⟩
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH ?_, polynomial_l1_norm_height.height_rename_injective_number_field_approximation_and_witt_vectors hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    have hf : ((fun o : Option τ => o.elim x (p ∘ Sum.inl)) ∘ Option.map e.symm) =
        fun o => o.elim x fun t => p t := by
      funext o
      cases o with
      | none => rfl
      | some t => exact congrArg p (congrArg Subtype.val (e.apply_symm_apply t))
    rw [hf]
    exact he

theorem main_theorem_36 : step_base_auxiliary_bound := by
  intro G G' hL hS E g P x hτ hP hd hc hx
  classical
  obtain ⟨hA, -, -, -, -, -, h_lift_function, -, -, jacobian_nondegenerate, -, -⟩ := hS
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨n, hQ, hQ'⟩ := exists_nonvanishing_derivative_at_root_approximation_derivation_extension hP hx
  have hq_exists : (Polynomial.derivative^[n] P).natDegree < g + 1 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  have hq := height_preserved_under_iterated_derivative hG hA E hd hc n
  generalize Polynomial.derivative^[n] P = Q at hQ hQ' hq_exists hq
  choose R hRb r_nonneg hR1 using fun k : Fin (g + 1) => h_lift_function E _ _ (hq k)
  have h4 : ∀ b, G (G^[3] b) = G^[4] b := fun b => (Function.iterate_succ_apply' G 3 b).symm
  have hcard : card (variable_type_approximation_derivation_extension E.τ g) ≤ G^[4] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.iterate_growth_bound_growing_function_iteration_bounds 1 g
    have h2 := hG.up (hG.c_plus_8_le_C h1 h1) (show 2 ≤ 4 by norm_num)
    simp only [variable_type_approximation_derivation_extension, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i ∉ (Finset.univ.map Function.Embedding.inl : Finset (variable_type_approximation_derivation_extension E.τ g)),
      bounded_height_number_field_structure (G^[4] g) (equations g R i) := by
    intro i hi
    rcases i with t | k | u
    · exact absurd (by simp) hi
    · exact polynomial_l1_norm_height.height_rename_injective_number_field_approximation_and_witt_vectors (polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (h4 g).le (hRb k)) _
    · have log_height_bound : ∀ k ∈ (Finset.univ : Finset (Fin (g + 1))), bounded_height_number_field_structure (g + 1)
          (X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (variable_type_approximation_derivation_extension E.τ g) ℤ) :=
        fun k _ => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (by have := k.2; omega)
          (polynomial_l1_norm_height.valuation_mul_ball_containment_transcendence (polynomial_l1_norm_height.degree_of_variable _) (polynomial_l1_norm_height.height_pow_number_field_approximation_and_witt_vectors (polynomial_l1_norm_height.degree_of_variable _) k))
      have hs := polynomial_l1_norm_height.height_finset_sum_number_field_approximation_and_witt_vectors _ _ log_height_bound
      rw [Finset.card_univ, Fintype.card_fin] at hs
      refine polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding ?_ hs
      have h1 : g + 1 ≤ G^[1] g := hG.iterate_growth_bound_growing_function_iteration_bounds 1 g
      exact hG.up (hG.c_plus_8_le_C h1 h1) (show 2 ≤ 4 by norm_num)
  have hE := jacobian_nondegenerate (G^[4] g) (variable_type_approximation_derivation_extension E.τ g) E.K (Finset.univ.map Function.Embedding.inl) (equations g R)
    (Sum.elim E.y (Sum.elim (fun k : Fin (g + 1) => Q.coeff k) fun _ => x)) hcard homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    (system_has_solution E.y R Q x _ (fun _ => rfl) (fun _ => rfl) rfl hq_exists hQ hQ' r_nonneg hR1) (Sum.inr (Sum.inr ()))
  have hy := height_restrict_to_inl _ x hE
  refine evaluation_divisibility_monotone ?_ hy
  exact hL.le (Function.iterate_succ_apply' G 4 g).ge (by norm_num)

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
