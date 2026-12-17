import Proofs.integral_closure_adjoin

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField

theorem exists_nonindep_polynomial (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) : h_zero_set_characterization := by
  intro D C ζ z c₀
  have B := (C.base 3 three_pos dvd_rfl).1.model
  let φ : MvPolynomial (Option (Fin (C.r 3))) ℤ →+* MvPolynomial (Fin (C.r 3)) ℂ :=
    (aeval fun o => o.elim (MvPolynomial.C ζ) MvPolynomial.X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (Fin (C.r 3)) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (Fin (C.r 3)) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ D.X | C.θ 3 τ c₀ ≠ 0}, RingHom.ker ((eval (proportional_entries_from (C.θ 3) c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (proportional_entries_from (C.θ 3) c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun x off => ⟨fun hx => ?_, by rintro ⟨τ, a, b, rfl⟩ f c; exact (hE f).1 (Ideal.subset_span c) τ a b⟩⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (proportional_entries_from (C.θ 3) c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have combined_left_adjustment : ∀ c, MvPolynomial.X c ∈ φ.range := fun c => ⟨MvPolynomial.X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, MvPolynomial.C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap MvPolynomial.C)).2
    (Set.singleton_subset_iff.2 ⟨MvPolynomial.X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (combined_left_adjustment c₀) (one_mem _)) fun τ _ b => by simp [proportional_entries_from, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x (by rintro rfl; simp at one) off fun k P h y => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ D.X (C.θ 3) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v => by
          obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (ring_aut_fixes_primitive_root z (u ζ (Subfield.subset_closure rfl)))
          obtain ⟨p', w, a, b⟩ := e1 p v
          exact ⟨p', e2 _ _ _ a b⟩) k P h y)
    rintro Q ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩
    have mono : ∀ m, ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, boolean_component_weight, w⟩ := Subfield.mem_closure_iff.1 (pm_identity m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v boolean_component_weight, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (combined_left_adjustment i) _)
    obtain ⟨b, index_three, -, bound_iterated⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ =>
        ⟨a * b, mul_ne_zero a0 index_three, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (MvPolynomial.C a) (MvPolynomial.C b), mul_assoc]
          exact ⟨mul_mem bound_iterated a1, add_mem (mul_mem bound_iterated a2) (mul_mem a1 k_leq_R_bound)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at bound_iterated
    have := hx _ bound_iterated fun τ a _ => by
      rw [map_mul, show proportional_entries_from (C.θ 3) c₀ τ = (C.θ 3 τ c₀)⁻¹ • C.θ 3 τ from funext fun _ => div_eq_inv_mul _ _,
        matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.homogeneous_poly_scaling_analytic_independent_extension q_bracket_bound, ev_negation_identity τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left index_three
  replace one : s * C.θ 3 τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [proportional_entries_from, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem real_exponent_bound_triple {X Y : ℕ} (h : 2 ≤ X) : Y + (X * Y + (Y + X * Y) + X * Y * Y) ≤ (X + Y) ^ 3 := by
  have a := Nat.mul_le_mul_right Y h
  have b := Nat.mul_le_mul_right (X * Y) h
  have e : (X + Y) ^ 3 = X ^ 3 + 3 * (X * (X * Y)) + 3 * (X * Y * Y) + Y ^ 3 := by ring
  omega
theorem theorem_aux (field_automorphism_transfer_instance : field_automorphism_transfer) (aut : matrix_quadratic_form_bounds.F.structural_axioms) : linear_independence_and_finite_rank := fun D C ζ z m n _ => ⟨3, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G monomial_to_poly span_of_pair ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, two_pow_le_ack_three⟩, e⟩ := factorization_exponent_stability_result ok
    obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := monic_poly_scaling_root p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast monomial_to_poly.le
    have degree_triple := real_exponent_bound_triple (Y := Y) span_of_pair
    refine ((holds_free_lattice_evaluation.coordinate_height_comparison_coordinate_height_dichotomy _ L T monomial_to_poly.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q q_bracket_bound ev_negation_identity fun k h => ?_).mono (by omega) ?_
    · rw [four_arg_typed_product k h]
      refine ((approximation_bound_transfer monomial_to_poly (I.u j) (two_pow_le_ack_three k)).mul (((lattice_reindexing_linear_maps.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (pm_identity.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two degree_triple
  have al : Algebra.IsAlgebraic (kernel_sub T) L := monomial_to_poly.basis.isAlgebraic_field
  have supported_by_K_only := finsupp_of_tuple monomial_to_poly.basis
  have l_fixes_vector_c := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (kernel_sub T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (kernel_sub T) := by
    rw [IntermediateField.adjoin_adjoin_left, TransferData.K, ← Set.union_assoc]
  have lifted_point_value : FiniteDimensional (kernel_sub T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have iterated_shift_composition : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := matrix_quadratic_form_bounds.symplectic_congruence_valuation.unit_submodule_dim_le (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.iterated_power_tower_bounded_height_finiteness (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := matrix_quadratic_form_bounds.symplectic_congruence_valuation.automorphism_conjugacy aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using automorphism_action_on_units field_automorphism_transfer_instance z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (kernel_sub T) E K, (Module.finrank_mul_finrank (kernel_sub T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul monomial_to_poly.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩

end almost_complex_lattice_automorphic.H.U
