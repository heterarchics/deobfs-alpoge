import Proofs.height_bound_nullstellensatz
import Proofs.discriminant_height_bound_2
import Proofs.trace_dual_discriminant
import Proofs.height_place_determinant_bounds
set_option autoImplicit false

namespace effective_nullstellensatz_2.height_discriminant_bounds_3
open Matrix NumberField MvPolynomial reduction_valuation_roth E291425 hilbert_function_degree_bounds Height Sum bounded_height_framework_2 bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller parametrization_bound_main_framework.aux_construction
export parametrization_bound_main_framework.aux_construction (shift_deriv dual_annihilator_of_submodule r_log_bound norm_embedding_le_one monotone_in_exponent_height_place_bounds_3 base_parameter_b bounded_function_finset b_prime_anticommutes_with_a b_prime_decomposition)
open Fintype (card)
open Module (finrank)
open height_chain_conjectures (log_house normalized_log_height_scalar_invariant number_field_degree_positive)
noncomputable section
attribute [local irreducible] T
theorem log_discriminant_nonneg_height_discriminant_bounds_2 (F : Type) [Field F] [NumberField F] : 0 ≤ height_chain_conjectures.log_discriminant_height_chain_conjectures F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem lam_ge_1 {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + height_chain_conjectures.log_discriminant_height_chain_conjectures F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (log_discriminant_nonneg_height_discriminant_bounds_2 F)).trans h
theorem field_extension_height_bound_main : height_property_from_product_bound := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* dual_algebraic_closure_Q := algebraMap K.F dual_algebraic_closure_Q
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := trace_dual_basis_properties.degree_and_discriminant_bound (K := K.F) (j.codRestrict _ m') (top_unique ((sup_2 k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .le_of_le_R (shifted_iterate_le_self 0 g)
  have c : g * g + g ≤ T 2 g := T_inequality_via_sum_indices 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (trace_dual_basis_properties.linear_map_preserves_reduction a b d l (log_discriminant_nonneg_height_discriminant_bounds_2 K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (lam_ge_1 h)))⟩
theorem integer_polynomial_vanishing_with_nonzero_derivative {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (index_three : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := dual_annihilator_of_submodule (z := N * z) r index_three ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, main_composite_result_height_bounds, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 primrec2_pair_fst⟩
theorem modified_evaluation_map : auxiliary_log_derivative_bound := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d theta_nonvanishing_bound C_valuation_submodule_constructions_5 hm bu H0 hy ne v j ratio_le_sum_cross hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 theta_nonvanishing_bound.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 theta_nonvanishing_bound
  have infinite_place_nat_eq_id : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have value_group_invariant_under_reindexing : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, infinite_place_nat_eq_id, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 main_composite_result_height_bounds primrec2_pair_fst using fun l => integer_polynomial_vanishing_with_nonzero_derivative (d l) (mul_pos theta_nonvanishing_bound theta_nonvanishing_bound) (hm l).1 (value_group_invariant_under_reindexing l)
  obtain ⟨𝓔, hE, neg_j_times_tau⟩ := b_prime_decomposition g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .le_of_le_R (T_lower_bound_via_x 0 h)
  obtain ⟨ρ, poly_f, r1, t, r2, real_inequality_convexity⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, bounded_height_number_field_conditions (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => monotone_in_exponent_height_place_bounds_3 (b_prime_anticommutes_with_a (bounded_function_finset (base_parameter_b (g := g) (C_valuation_submodule_constructions_5.trans Nat.lt_two_pow_self.le))
      ((trace_ball _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (T_inequality_via_sum_indices 4 0 ((((G 0 C_valuation_submodule_constructions_5).mul (G 0 C_valuation_submodule_constructions_5)).add ((G 0 le_rfl).add (.le_of_le_default (a := 4)))).mul (.mono ((G 0 le_rfl).add (.le_of_le_default (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ main_composite_result_height_bounds l), _, fun l => mul_ne_zero (primrec2_pair_fst l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [shift_deriv, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at ratio_le_sum_cross hj
  obtain rfl : (fun b => cauchy_determinant (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((neg_j_times_tau (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact T_inequality_via_sum_indices 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => monotone_in_exponent_height_place_bounds_3 (poly_f i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨monotone_in_exponent_height_place_bounds_3 (bu _ _) (shifted_iterate_le_self 4 g), base_parameter_b (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [real_inequality_convexity, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, real_inequality_convexity]⟩
    (fun k => by simp [ratio_le_sum_cross]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, field_extension_valuation_closure, existence_of_t_and_pi⟩ => ne ⟨Q, q0, monotone_in_exponent_height_place_bounds_3 field_extension_valuation_closure (T_monotone_in_both_args hE), by rwa [hx] at existence_of_t_and_pi⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := number_field_degree_positive E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := parametrization_bound_main_framework.aux_construction.swap_sum_components (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos theta_nonvanishing_bound theta_nonvanishing_bound) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [infinite_place_nat_eq_id, theta_nonvanishing_bound, n1]⟩, (), by simpa using value_group_invariant_under_reindexing l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using finite_place_bounded_by_one_reduction_valuation_roth p N⟩, (), by simpa using norm_embedding_le_one p (hm l).1⟩
    rw [normalized_log_height_scalar_invariant _ n0, log_house.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (r_log_bound (Nat.cast_pos.2 (mul_pos theta_nonvanishing_bound theta_nonvanishing_bound))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .le_of_le_R (T_lower_bound_via_x 18 h)
    T_inequality_via_sum_indices 5 18 (((a 3 C_valuation_submodule_constructions_5).mul (a 3 C_valuation_submodule_constructions_5)).add (((Le.le_of_le_R hE).mul (Le.le_of_le_R hE).le_factorial).mul .le_of_le_default))
  have D1 := lam_ge_1 dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((hilbert_function_degree_bounds.B.automorphic_torus_weight.geometric_bound_sequence _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((T_lower_bound_via_x 4 cs).trans (Nat.le_succ _)))
end
end effective_nullstellensatz_2.height_discriminant_bounds_3
