import Proofs.inductive_nonsingular_independence
import Proofs.valuation_subring_separation
import Proofs.bounded_predicate_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.dependence_transfer
open MvPolynomial almost_complex_lattice_automorphic.Z fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties Indep)

variable {σ τ κ : Type} {η y : κ → ℂ} {S : Subring (ℂ × ℂ)} {D D' : ℕ} {B B' : ℝ} {f : MvPolynomial σ ℤ}
theorem x_var_high (g : quasi_regular_sequence algebraic_closure_Q_in_C S) (h : ∀ j, (η j, y j) ∈ S) : y ∈ local_index_type η := fun _ u =>
  Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) y)).2 (fun P v => g.1 _ (v.2.subst (motive := fun a => (a, _) ∈ S)
    (to_onnf_abbrev (RingHom.id ℂ) h P fun m => g.2 _ (v.1 m)))) u
theorem parameterized_level_map {η y : σ → ℂ} (h : ∀ j, (η j, y j) ∈ S) (P : MvPolynomial σ ℤ) : (aeval η P, aeval y P) ∈ S :=
  to_onnf_abbrev (algebraMap ℤ ℂ) h P fun m => intCast_mem S (P.coeff m)
theorem monotone_in_parameters_valuation_subring_separation_2 (h : integer_matrix_properties f D B) (d : D ≤ D') (b : B ≤ B') (p : 0 ≤ B') : integer_matrix_properties f D' B' := fun t ρ r u =>
  (h t ρ r u).trans (mul_le_mul b (pow_le_pow_right₀ r d) (by positivity) p)
theorem rename_preserves_coeff_bound (h : integer_matrix_properties f D B) (e : σ → τ) : integer_matrix_properties (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem cubic_bound_by_quadratic (n : ℕ) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 3 n ≤ A 1 n := by
  have p : ∀ a b, a ≤ b → 2 ^ a ≤ nat_poly_bound_growth_bound_predicates b := fun a b h => two_pow_q_leq_C (by omega) (by omega)
  have := add_add_one_le_ack (4 + 1) n
  exact (p _ _ (p _ _ (p n n le_rfl))).trans ((iterate_finrank_span_bound_by_ackermann 3 n).trans (((ack_mono_right 4 (by omega)).trans (ack_succ_succ 4 n).ge).trans
    (ack_succ_right_le_ack_succ_left 5 n)))

theorem approximation_main_estimate (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (dep : good_triples_height.H.iterative_auxiliary_existence) : auxiliary_field_reduction := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := dep κ ℂ x ∅ ∅ f R g subset_rfl fun n => (cubic_bound_by_quadratic n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (property_N algebraic_closure_Q_in_C ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have root_group_element : ∀ j, x j ∈ algebraic_closure_Q_in_C := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen algebraic_closure_Q_in_C (ht.comp e e.injective) fun i => ⟨x i, root_group_element i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => parameterized_level_map (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (root_group_element j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (root_group_element j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (root_group_element j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (cubic_bound_by_quadratic _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ algebraic_closure_Q_in_C).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), monotone_in_parameters_valuation_subring_separation_2 (rename_preserves_coeff_bound (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, x_var_high G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (rename_preserves_coeff_bound u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

theorem scaled_sum_in_span (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (p2 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lie_adjoint_and_bilinear_forms) : main_spec_uniqueness := by
  rintro s κ _ η _ R g n ⟨inverse_map_roundtrip, eq⟩ ι _ π I rfl x hx ind
  obtain ⟨S, G, h, H⟩ := spec algebraic_closure_Q_in_C (ξ := η ∘ π) (x := x) fun P u => (aeval_map_algebraMap ℂ x P).symm.trans (hx _ (Ideal.subset_span
    ⟨fun m => coeff_map (algebraMap algebraic_closure_Q_in_C ℂ) P m ▸ (P.coeff m).2, (aeval_map_algebraMap ℂ _ P).trans u⟩))
  have c : Fintype.card (Fin s) ≤ R := (Fintype.card_le_of_injective _ inverse_map_roundtrip.injective.of_comp).trans n
  let ψ : MvPolynomial (Fin s) ℤ →+* MvPolynomial ι algebraic_closure_Q_in_C := eval₂Hom (Int.castRingHom _) (X ∘ I)
  suffices k : ∀ j, ∃ y, (η j, y) ∈ S by
    choose y hy using k
    exact ⟨y, x_var_high G hy, funext fun i => sub_eq_zero.1 (G.1 _ (by simpa using sub_mem (hy (π i)) (h i)))⟩
  · intro j
    obtain ⟨Q, a, b, d⟩ := eq j
    obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
    refine H (η j) (ψ (optionEquivLeft ℤ _ Q).leadingCoeff) (fun z => d ?_) ?_
    · rw [(map_eq_zero_iff _ (optionEquivLeft ℤ _).injective).1 (Polynomial.leadingCoeff_eq_zero.1 (ind _ (monotone_in_parameters_valuation_subring_separation_2 (p2 _ _ R (2 ^ R)
        ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => (optionEquivLeft_coeff_coeff ℤ Q _ μ).symm.subst (motive := fun a : ℤ => |(a : ℝ)| ≤ _) (a2 _))
        (iterated_map_bound_bounded_k (k := 0) g) ?_ (by positivity)) ((RingHom.congr_fun (ringHom_ext (f := (aeval (R := ℤ) (x ∘ I)).toRingHom)
          (g := (aeval (R := algebraic_closure_Q_in_C) x).toRingHom.comp ψ) (by simp) (by simp [ψ])) _).trans z))), map_zero, map_zero]
      exact_mod_cast ((matrix_mul_span_mem (two_pow_q_leq_C (a := R + 1) (b := Fintype.card (Fin s)) (x := R) (by omega) (by omega))
        (two_pow_q_leq_C (a := 2) (b := R) (by omega) (by omega))).trans (iterated_map_bound_bounded_k (k := 2) g)).trans Nat.lt_two_pow_self.le
    obtain ⟨P, m, e⟩ := ((aeval (R := algebraic_closure_Q_in_C) (η ∘ π)).toRingHom.comp ψ).isIntegralElem_leadingCoeff_mul (optionEquivLeft ℤ _ Q) (η j)
      ((opt _ _ Q).1.trans (by simpa [ψ, Function.comp_def] using b))
    exact ⟨P.map ψ, m.map ψ, (Polynomial.eval₂_map _ _ _).trans e⟩

end fast_growing_bounds_algebraic.Z.dependence_transfer
