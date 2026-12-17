module
public import Proofs.polynomial_size_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace step_base_auxiliary_bound

variable {σ τ : Type}

theorem valuation_diff_of_variables (a b : σ) : bounded_height_number_field_structure 2 (X a - X b : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := bounded_poly_closure_properties_holds σ σ 1 1 (X b) (X b)
  obtain ⟨-, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := bounded_poly_closure_properties_holds σ σ 1 1 (X a) (-X b)
  rw [sub_eq_add_neg]
  exact bound_add_diophantine_approximation_bounds_7 (step_base_weak_bound.degree_of_variable a) (hneg (step_base_weak_bound.degree_of_variable b))

theorem height_rename_injective_number_field_approximation_and_witt_vectors {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (f : σ → τ) : bounded_height_number_field_structure g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g g P P
  exact h hP f

theorem valuation_mul_ball_containment_transcendence {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g' P Q
  exact h hP hQ

theorem height_pow_number_field_approximation_and_witt_vectors {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (k : ℕ) : bounded_height_number_field_structure (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g P P
  exact h hP k

theorem height_finset_sum_number_field_approximation_and_witt_vectors {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) :
    bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g g 0 0
  exact (h s f hf).1

theorem aeval_X_eq_finite_set_domain_bound_valuation {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (s : σ) :
    @aeval ℤ S σ _ _ inst f (X s) = f s :=
  aeval_X f s

theorem aeval_C_eq {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (a : ℤ) :
    @aeval ℤ S σ _ _ inst f (C a) = a := by
  rw [aeval_C]
  exact eq_intCast _ a

end step_base_auxiliary_bound

theorem main_theorem_36 : step_base_auxiliary_bound := by
  intro G G' left_kernel_of_one_minus_eps hT E g R x _ hR total_coeff_degree h_deg hx
  classical
  have hL : Lift G G' := level_relation.lift (i := 0) left_kernel_of_one_minus_eps
  have h_valuation_norm_2 : has_nat_size.polynomial_restriction_existence G := hT.1.2.2.2.2.2.2.2.2.1
  let y' : Option E.τ → (RatFunc E.K) := fun o => o.elim RatFunc.X fun j => algebraMap E.K (RatFunc E.K) (E.y j)
  have hind : AlgebraicIndependent ℚ y' := by
    have h0 : AlgebraicIndependent E.K fun _ : PUnit.{1} => (RatFunc.X : (RatFunc E.K)) :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := E.K))
    have h1 := AlgebraicIndependent.sumElim_comp (A := (RatFunc E.K)) E.indep h0
    refine (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit E.τ).trans (Equiv.sumComm _ _)) ?_).2 h1
    funext o
    cases o <;> rfl
  let E' : alg_indep_data_algebraic_independence_bounding := { K := (RatFunc E.K), τ := Option E.τ, y := y', indep := hind }
  let product_over_complement_vars : Option E.τ ⊕ Fin (g + 1) → Polynomial E.K :=
    Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (E.y j)) fun i => Polynomial.C (R.coeff i)
  let w : Option E.τ ⊕ Fin (g + 1) → E'.K := Sum.elim y' fun i => algebraMap E.K (RatFunc E.K) (R.coeff i)
  let w' : Option E.τ ⊕ Fin (g + 1) → E.K := Sum.elim (fun o => o.elim x E.y) fun i => R.coeff i
  let h : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ :=
    ∑ i : Fin (g + 1), X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ)
  have hw : w = algebraMap (Polynomial E.K) (RatFunc E.K) ∘ product_over_complement_vars := by
    funext l
    rcases l with (_ | j) | i
    · simp [w, product_over_complement_vars, y', RatFunc.algebraMap_X]
    · simp [w, product_over_complement_vars, y', RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [w, product_over_complement_vars, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hw' : w' = Polynomial.evalRingHom x ∘ product_over_complement_vars := by
    funext l
    rcases l with (_ | j) | i <;> simp [w', product_over_complement_vars]
  have aeval_eq_r_2 : aeval product_over_complement_vars h = R := by
    simp only [h, product_over_complement_vars, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) (g + 1)]
    conv_rhs => rw [R.as_sum_range' (g + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have key : ∀ f : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ,
      @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w f = algebraMap (Polynomial E.K) (RatFunc E.K) (aeval product_over_complement_vars f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [step_base_auxiliary_bound.aeval_C_eq (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, step_base_auxiliary_bound.aeval_X_eq_finite_set_domain_bound_valuation (inst := Ring.toIntAlgebra E'.K), aeval_X,
        congrFun hw l]
      rfl
  have kernel_nonzero : @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w h ≠ 0 := by
    rw [key, aeval_eq_r_2]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).2 hR
  have key₂ : ∀ (v : Option E.τ → E.K) (P : MvPolynomial (Option E.τ) ℤ),
      @aeval ℤ E'.K (Option E.τ) _ _ (Ring.toIntAlgebra E'.K) (fun o => algebraMap E.K (RatFunc E.K) (v o)) P =
        algebraMap E.K (RatFunc E.K) (aeval v P) := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C a => rw [step_base_auxiliary_bound.aeval_C_eq (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, step_base_auxiliary_bound.aeval_X_eq_finite_set_domain_bound_valuation (inst := Ring.toIntAlgebra E'.K), aeval_X]
  have hsize : ∀ l, bounded_dependence_with_constant (2 * g + 2) E'.y (w l) := by
    rintro (o | i)
    · refine ⟨X none - X (some o), fun h0 => ?_, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by omega) (step_base_auxiliary_bound.valuation_diff_of_variables _ _), ?_⟩
      · exact absurd (X_injective (sub_eq_zero.1 h0)) (by simp)
      · simp [w, E']
    · obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := h_deg (i : ℕ)
      refine ⟨rename (Option.map some) H, fun h0 => h_alg_indep_apply (rename_injective _ (Option.map_injective (Option.some_injective _))
        (h0.trans (map_zero _).symm)), step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by omega) (step_base_auxiliary_bound.height_rename_injective_number_field_approximation_and_witt_vectors h_second_component_24 _), ?_⟩
      rw [aeval_rename]
      have e : ((fun o : Option (Option E.τ) => o.elim (w (Sum.inr i)) E'.y) ∘ Option.map some) =
          fun o : Option E.τ => (algebraMap E.K (RatFunc E.K) (o.elim (R.coeff i) E.y) : E'.K) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact (key₂ (fun o => o.elim (R.coeff i) E.y) H).trans (by rw [h_remaining_21, map_zero])
  have hh : bounded_height_number_field_structure (2 * g + 2) h := by
    have := step_base_auxiliary_bound.height_finset_sum_number_field_approximation_and_witt_vectors (g := g + 1) (Finset.univ : Finset (Fin (g + 1)))
      (fun i => (X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ) : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ))
      fun i _ => step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by have := i.2; omega)
        (step_base_auxiliary_bound.valuation_mul_ball_containment_transcendence (step_base_weak_bound.degree_of_variable _) (step_base_auxiliary_bound.height_pow_number_field_approximation_and_witt_vectors (step_base_weak_bound.degree_of_variable _) _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding (by omega) this
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hHs⟩ := h_valuation_norm_2 E' (2 * g + 2) _ w Sum.inl h rfl hsize hh kernel_nonzero
  have hspec : zero_preserving_map w w' := by
    intro f hf
    rw [key] at hf
    have hf' : aeval product_over_complement_vars f = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).1 hf
    rw [hw', step_base_weak_bound.aeval_ring_hom_commute_polynomial_size_bounds, hf', map_zero]
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval w' h = 0 := by
    rw [hw', step_base_weak_bound.aeval_ring_hom_commute_polynomial_size_bounds, aeval_eq_r_2]
    simpa using hx
  refine ⟨H, h_alg_indep_apply, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding ?_ h_second_component_24, hHs E.K w' hspec house_zero_eq_zero_house_function_and_theta_polynomials⟩
  have h1 : 2 * g + 2 ≤ G g :=
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (left_kernel_of_one_minus_eps.1.2 g))
  exact hL.le (i := 2) (show G (2 * g + 2) ≤ G^[2] g from left_kernel_of_one_minus_eps.1.1 h1) (by norm_num)

end valuation_height_bounds_3.derivation_height_main
