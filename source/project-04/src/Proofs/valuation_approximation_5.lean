import Proofs.spanning_set_filtration
import Proofs.residue_ring_hom_props
import Proofs.derivation_adjoin_trace
import Proofs.frobenius_transfer_monomial
import Proofs.valuation_approximation_4
import Proofs.valuation_trace_bounds
import Proofs.monic_poly_evaluation
import Proofs.integral_valuation_invertibility

set_option autoImplicit false
namespace derivation_approximation_framework.valuation_approximation_main
open IntermediateField Submodule Set Filter monic_poly_invertibility_envelope
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily good_function_structure_probabilistic_independence_bounds full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem probability_x [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : transcendence_basis_special_element k O u i) :
    valuation_adic_condition u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t (extend_by_default d) (mem_2 d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := valuation_approximation_main.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact mem_and_inv_mem_implies_reduction_nonzero d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem algebra_extension_property_valuation_approximation_main {W : def_bounded_approximation_arrays_2 k} (R : GoodValuationFamily W) (L : Type) [Field L] [Algebra k L] [good_ring k L] : almost_everywhere_ring_hom_monic_poly_invertibility_envelope approximation_transfer_3 fun p => reduction_mod_W (W L p) :=
  ⟨fun _ => indicator_of_zero_is_zero, fun _ => norm_one_residue_norm_map, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => indicator_additive_on_set h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => indicator_multiplicative_on_set h.1 h.2⟩

theorem submodule_transfer_along_hom [CharZero k] [Algebra.IsAlgebraic ℚ k] (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) {W : def_bounded_approximation_arrays_2 k} (R : GoodValuationFamily W) [g : good_ring k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (constraint_function : G.FG) (vanishing_condition_set : H.FG) (S : Type) [Field S] [Algebra k S] [good_ring k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : transcendence_basis_special_element k O u i) (un : uniform_random_variable O (u i)) (log_house : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (quadratic_form_expr : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (scaled_square_minus_one : ∀ g ∈ H ⊔ M, u i * g ∈ O) (kernel_induced_distance : transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds W u s G {r} (fun _ => H) M) :
    transcendence_bounded_freeness.char_zero_reduction_valuation.good_function_structure_probabilistic_independence_bounds W w s (span k (sub_of_unit φ G)) {r} (fun _ => span k (sub_of_unit φ ((u i * ·) '' H))) (sub_of_unit φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, mem_2 d j.1⟩ := funext fun j => (hw j).2.symm
  have : good_ring k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : good_ring k (adjoin k (range u)) := transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime.adjoin_finite_charZero u
  obtain ⟨⟨D, f, -⟩, -⟩ := lifted_char_poly_eval k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : dual_pair_separation (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, cylinder_indicator⟩ := (exists_polynomial_extending_derivations k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := integral_element_in_valuation_ring_monic_poly_invertibility_envelope O θ χ cylinder_indicator.1 cylinder_indicator.2.1 cylinder_indicator.2.2.1 cylinder_indicator.2.2.2 top
  have deg_lex_monomial_order := monic_poly_decompose (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, cylinder_indicator.1, cylinder_indicator.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc constraint_function 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc vanishing_condition_set (u i) fun g m => scaled_square_minus_one g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc quadratic_form_expr (u i) fun g m => scaled_square_minus_one g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have extended_model := rank_bound_induction φ hc (algebra_extension_property_valuation_approximation_main R L) (algebra_extension_property_valuation_approximation_main R S) (fun j => ⟨u j, mem_2 d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := rational_representation_with_coprime_denominator d.1.1 a.2
      exact ⟨P, Q, (probability_x d).2.2 Q (q _ O MvPolynomial.X_prime (probability_x d) o), e⟩)
    ((aeval_monic_poly_eq_eval _ θ).symm.trans ((congrArg _ deg_lex_monomial_order.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((aeval_derivative_monic_poly_eq_deriv_eval _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) deg_lex_monomial_order.symm))).trans t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, mem_2 d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (log_house.map_nonunit _ (Ne.isUnit n)))
  unfold sub_of_unit
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have lqlam_eq_j := full_closure_structure_instance W R k L
  have cod_restrict_ring_hom := full_closure_structure_instance W R k S
  filter_upwards [kernel_induced_distance, extended_model, lqlam_eq_j.1, (full_closure_structure_instance W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (reduction_preserves_trace_and_discriminant_foundations_2 W R L L).2 σ u D fr, lqlam_eq_j.2.2.1 _ (finite_range g₁), lqlam_eq_j.2.2.1 _ (finite_range g₂), lqlam_eq_j.2.2.1 _ (finite_range g₃),
    cod_restrict_ring_hom.2.2.1 _ (finite_range (φ ∘ a₁)), cod_restrict_ring_hom.2.2.1 _ (finite_range (φ ∘ a₂)), cod_restrict_ring_hom.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ approximation_transfer_3), R.mem L θ, eventually_all.2 fun l => (algebra_extension_property_valuation_approximation_main R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (algebra_extension_property_valuation_approximation_main R L).mul (u i) (g₃ l)] with p kernel_induced_distance extended_model ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li degree_formula_local_embedding_approximation b₁ b₂ b₃ c₁ c₂ c₃ hp h_aeval m₂ m₃ h_compat_residue C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := degree_formula_local_embedding_approximation
  obtain ⟨C, hC⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main p (residue_field_of_W (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, A_is_normal, cs, upper_half_digit, mu, ge⟩ := extended_model (residue_field_of_W (W k p)) hp (fun c => ⟨reduction_mod_W _ c, residue_map_algebra_map_commutes c, residue_map_algebra_map_commutes c⟩) fr'.ind
    (algebraMap (residue_field_of_W (W (adjoin k (range u)) p)) (residue_field_of_W (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := residue_map_surjective_residue_ring_homomorphism c
      exact ⟨reduction_mod_W _ (algebraMap k _ c), (residue_map_algebra_map_commutes _).symm.trans (residue_map_algebra_map_commutes c)⟩)
    (fun j => ⟨reduction_mod_W _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (residue_map_algebra_map_commutes _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, reduction_map_pow h_aeval]) q) l, map_zero]
  have t : reduction_mod_W (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have mv_poly_add_coeff := derivation_like_map_membership (U := fun j => (reduction_mod_W (W L p) (u j), reduction_mod_W (W S p) (φ ⟨u j, mem_2 d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans indicator_of_zero_is_zero) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := last_active_index (F := residue_field_of_W (W k p)) A_is_normal cs t mv_poly_add_coeff (a := reduction_mod_W (W L p) ∘ g₁) (b := reduction_mod_W (W L p) ∘ g₂) (d := reduction_mod_W (W L p) ∘ g₃) (d' := reduction_mod_W (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := upper_half_digit (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := upper_half_digit (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := upper_half_digit (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (kernel_induced_distance C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := reduction_map_mem_iff_exists_preimage.1 la
  exact ⟨x, m, q⟩

theorem main_result_valuation_approximation_main (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) : derivation_approximation_framework.residue_field_transfer_property := by
  intro W R L σ _ _ _ _ _ u s r G H _ constraint_function vanishing_condition_set S _ _ _ O i φ w M d un _ log_house
  have : Algebra.IsAlgebraic ℚ special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  exact submodule_transfer_along_hom lifted_char_poly_eval exists_polynomial_extending_derivations R u s r G H constraint_function vanishing_condition_set S O i φ w M d un log_house

end derivation_approximation_framework.valuation_approximation_main
