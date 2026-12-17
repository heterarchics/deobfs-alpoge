import Proofs.bounded_field_degree_height
import Proofs.rank_bound_monotonicity
import Proofs.approximation_relation_properties_2
import Proofs.hensel_lift_positivity
import Proofs.approximation_integrality
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_closure_coefficient_map
open MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining tower_exp_and_integral_bounds NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem card_bound_implies_dim_bound (h : Fintype.card σ ≤ R) : to_lex_ordering ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le h
theorem membership_preserved_under_A (b : growth_param_conditions R) (k : ℕ) : growth_param_conditions (A k R) := b.trans (bound_A_monotone k R)
theorem algebraic_degree_monotone_algebraic_closure_and_lie_algebra {x : σ → ℂ} {z : τ → ℂ} (h : triangular_group_structure ℂ R x z) (l : R ≤ R') : triangular_group_structure ℂ R' x z := fun j => (h j).imp fun _ k => ⟨mv_poly_height_bound_mono k.1 l, k.2⟩
theorem preserved_under_complex_map {K : Type} [CommRing K] [Algebra K ℂ] {P : MvPolynomial σ K} (d : P.totalDegree ≤ R)
    (h : ∀ m, vanishing_ideal_cone_geometry R (algebraMap K ℂ (P.coeff m))) : analytic_path_structure R (map (algebraMap K ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ P)).trans d, fun m => by rw [coeff_map]; exact h m⟩
theorem eval_preserved_under_equivalence {a a' : (σ → ℂ) × (τ → ℂ)} {w w'} (e : Eqv base_scale_factor R w a w' a') {P Q : MvPolynomial (σ ⊕ τ) ℂ} (p : analytic_path_structure R P) (q : analytic_path_structure R Q)
    (h : eval (Sum.elim a.1 a.2) P = eval (Sum.elim a.1 a.2) Q) : eval (Sum.elim a'.1 a'.2) P = eval (Sum.elim a'.1 a'.2) Q := by
  let f : σ ⊕ τ → derivation_basis_structure.ι ℂ ((σ → ℂ) × (τ → ℂ)) := Sum.map (·, ()) (·, ())
  have i : Function.Injective f := (Prod.mk_left_injective ()).sumMap (Prod.mk_left_injective ())
  have k : ∀ (a : (σ → ℂ) × (τ → ℂ)) P, ev a (rename f P) = eval (Sum.elim a.1 a.2) P := fun a P =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  have := (e _ _ (rank_preserved_under_injective_rename i p) (rank_preserved_under_injective_rename i q)).1
  rw [k, k, k, k] at this
  exact this h
theorem existence_of_eta_in_subfield (k : IntermediateField ℚ ℂ) (f : FiniteDimensional ℚ k) {x : σ → ℂ} (h : ∀ i, x i ∈ k) : ∃ η, lattice_reindexing_linear_maps k η x := by
  classical
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨s, s0, hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun i => (⟨x i, h i⟩ : k))
  have a : ∀ i : Option σ, IsIntegral ℤ (s * i.elim 1 x) := by
    rintro (_ | i)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := s)
    · simpa using map_isIntegral_int (algebraMap k ℂ) (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨η, hη⟩ := ((Set.finite_iUnion fun i : Option σ => (minpoly ℤ (s * i.elim 1 x : ℂ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨|η|, f, abs_nonneg _, s, Int.cast_ne_zero.2 s0, fun i => ⟨mul_mem (intCast_mem _ s) (by cases i; exacts [one_mem _, h _]), a i,
    fun t => (hη ⟨_, Set.mem_iUnion.2 ⟨i, (minpoly.monic (a i)).mem_rootSet.2 ?_⟩, rfl⟩).trans (by
      linarith [le_abs_self η, Real.add_one_le_exp |η|])⟩⟩
  exact (Polynomial.aeval_algHom_apply t.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
theorem eta_membership_and_property {k η} {z : τ → ℂ} (h : lattice_reindexing_linear_maps k η z) (j : τ) : z j ∈ k ∧ bounded_rational_scaling η (z j) := by
  obtain ⟨-, -, s, a, b⟩ := h
  have c := b none
  rw [Option.elim_none, mul_one] at c
  exact ⟨inv_mul_cancel_left₀ a (z j) ▸ mul_mem (inv_mem c.1) (b (some j)).1, s, a, c.2, (b (some j)).2⟩

theorem unique_solution_bound (omega_matrix_def : K.tensor_ranking_instance_1) (hg : K.solution_set_linear_encoding) (integrality_conditions_main : pair_to_lie_eval) : field_extension_degree_bound_field_extension_approximation := fun κ κ' _ _ R 𝓡 b n n' p x k X f hX h ⟨z, hz⟩ => by
  obtain ⟨z, integer_matrix_one, total_scale⟩ := (omega_matrix_def (κ → ℂ) (κ' → ℂ) R b (card_bound_implies_dim_bound n) (card_bound_implies_dim_bound n') (fun _ a => ∀ f ∈ 𝓡, aeval (Sum.elim a.1 a.2) f = 0)
    (fun _ a _ a' e h f m => by
      simpa only [eval_map, eval_C, aeval_def] using eval_preserved_under_equivalence e (preserved_under_complex_map (p f m).1 fun μ => K.P.algebraic_element_preserved_forward _ ((p f m).2 μ))
        (constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b))) (by simpa only [eval_map, eval_C, aeval_def] using h f m)) () x z hz).1
  obtain ⟨η, hη⟩ := existence_of_eta_in_subfield k f fun i => (h i).1
  obtain ⟨k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := hg _ _ _ x z k η (membership_preserved_under_A b 2) (n.trans (bound_A_monotone _ _)) (n'.trans (bound_A_monotone _ _)) hη total_scale
  have := integrality_conditions_main _ _ _ x z X (membership_preserved_under_A b 2) (n.trans (bound_A_monotone _ _)) hX (fun i => (h i).2) total_scale
  rw [A_composition_law_bounded_growth_height_transcendence] at matrix_left_inverse this
  exact ⟨z, k', matrix_right_inverse, unit_shift_lemma.1, matrix_left_inverse, fun i => ⟨(eta_membership_and_property unit_shift_lemma i).1, this i⟩, integer_matrix_one⟩

theorem box_sum_over_finite_set {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s K N} (g : matrix_degree_bounded.tale_data_structure C s K N) [FiniteDimensional ℚ K] (p : Fin (C.r 3) → ℂ) :
    {x : g.R →+* ℂ | x ∘ g.f = p}.Finite := by
  have : NumberField K := {}
  have : Finite (𝓞 K →+* ℂ) := .of_injective _ RingHom.toIntAlgHom_injective
  refine (Set.finite_iUnion fun ι : 𝓞 K →+* ℂ => (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)).subset
    fun x m => Set.mem_iUnion.2 ⟨_, rfl, m⟩
  obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
  · exact Set.finite_empty.subset e.le
  obtain ⟨u, u1, double_submodule_via_product⟩ := g.eta
  refine (data_structure_height_bounds_and_theta_series_approximation.fin _ double_submodule_via_product x₀).subset fun x m => ?_
  have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
    (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
  exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
    ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)

def height_growth_structure (P : σ → MvPolynomial τ ℤ) (a : σ → ℂ) (b : τ → ℂ) : Prop := a = fun l => aeval b (P l)
theorem aeval_preserves_definable (b : growth_param_conditions R) {S : (τ → ℂ) → Prop} (d : complex_invariance R S) {P : σ → MvPolynomial τ ℤ} (p : ∀ l, spectral_gap_data R (P l)) :
    complex_invariance R fun a : (σ → ℂ) × (τ → ℂ) => S a.2 ∧ height_growth_structure P a.1 a.2 := fun _ a _ a' e h => ⟨d _ _ _ _ (equiv_preserves_second_component e) h.1, funext fun l => by
  have k : ∀ a : (σ → ℂ) × (τ → ℂ), eval (Sum.elim a.1 a.2) (rename Sum.inr (map (algebraMap ℤ ℂ) (P l))) = aeval a.2 (P l) := fun a => by
    rw [eval_rename, eval_map]; rfl
  have := eval_preserved_under_equivalence e (variable_satisfies (K.P.iterate_R_ge_two b) (.inl l)) (rank_preserved_under_injective_rename Sum.inr_injective (preserved_under_complex_map (p l).1 fun μ => alpha_k_is_integer ((p l).2 μ) (K.P.iterate_R_ge_two b)))
  rw [eval_X, eval_X, k, k] at this
  exact this (congrFun h.2 l)⟩

theorem algebraic_transitivity_step (x : σ → ℂ) {ζ : ℂ} (h : vanishing_ideal_cone_geometry R ζ) : ∃ P : MvPolynomial (derivation_basis_structure.ι ℂ ((σ → ℂ) × ℂ)) ℂ, analytic_path_structure R P ∧ ev (x, ζ) P = 0 ∧ ∃ t : ℂ, ev (x, t) P ≠ 0 := by
  classical
  have o := predicate_implies_R_at_least_one h
  obtain ⟨p, p0, p1, p2, two_pow_le_ack_three⟩ := h
  let y : derivation_basis_structure.ι ℂ ((σ → ℂ) × ℂ) := Sum.inr ()
  have k : ∀ t : ℂ, ev (x, t) (∑ i ∈ Finset.range (R + 1), monomial (Finsupp.single y i) (p.coeff i : ℂ)) = Polynomial.aeval t p := fun t => by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le p1), ev, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial, zsmul_eq_mul]; exact congrArg _ (Finsupp.prod_single_index (h := fun n e => derivation_basis_structure.e (x, t) n ^ e) (pow_zero _))
  refine ⟨_, ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans (by simpa [Nat.lt_succ_iff] using m), fun m => ?_⟩,
    (k ζ).trans two_pow_le_ack_three, not_forall.1 fun z => p0 (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (Polynomial.funext fun t => ?_))⟩
  · rw [coeff_sum, Finset.sum_eq_ite (m y) fun i _ n => by
      rw [coeff_monomial, if_neg fun e => n (by rw [← e, Finsupp.single_eq_same])], coeff_monomial]
    split_ifs
    exacts [alpha_k_is_integer (p2 _) o, zero_bounded_tower_exp_and_integral_bounds o, zero_bounded_tower_exp_and_integral_bounds o]
  · rw [Polynomial.eval_map_algebraMap, ← k, z]; simp

theorem gen (hg : K.solution_set_linear_encoding) (pt : hodge_locus_property) : adjoin_closure_property := fun D C s K N g R fd b r submatrix_2 ζ ⟨n, υ, _, z, _, _, e, _⟩ a => by
  have nR : n ≤ R := by simpa using z.1
  refine ⟨n, nR, υ, fun S h a => Subring.closure_le.2 (Set.range_subset_iff.2 h) (z.2.1.ge trivial), fun x y E k η o i ⟨eta_pos, t, t0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := hg _ _ (A 4 R) (x ∘ g.f) (fun i : Option _ => i.elim ζ (x ∘ υ)) k η (membership_preserved_under_A b 4) (by simpa using r.trans (bound_A_monotone 4 R))
    (by simpa using (nR.trans_lt (lt_ack_right 6 R)).trans_le (tower_index_monotone (by omega : 1 ≤ 4) R)) ⟨i.2.1, eta_pos, t * C.θ 3 y g.i,
    mul_ne_zero t0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl),
    Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show t * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = t * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩⟩ (by
      rintro ⟨_ | j, _⟩
      exacts [algebraic_transitivity_step _ (denominator_monotone a (bound_A_monotone 4 R)), pt D C s K N g R fd b r submatrix_2 n υ z e x (j, ())])
  rw [A_composition_law_bounded_growth_height_transcendence] at matrix_left_inverse unit_shift_lemma
  exact ⟨k', matrix_right_inverse, unit_shift_lemma.1, matrix_left_inverse, eta_membership_and_property unit_shift_lemma⟩
end fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_closure_coefficient_map
