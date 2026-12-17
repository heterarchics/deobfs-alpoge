import Proofs.analytic_deformation_zeros

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
variable {ι σ F : Type} [Fintype ι]

theorem support_card_le_bound {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem mv_poly_monomial_degree_bound {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem locally_val_equals_ratio [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mv_poly_monomial_degree_bound h hμ)
  simp only [aeval_monomial_2, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem homogenization_preserves_growth_bound {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : integer_matrix_properties f D B) :
    integer_matrix_properties (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := form_preservation_diophantine.poly_q_is _ f D B h
  refine (integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (support_card_le_bound h1)) h.s_nonneg)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mv_poly_monomial_degree_bound h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.s_nonneg
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem adjoin_finite_degree_bound {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem nilpotent_index_existence [IsAlgClosed F] (h : matrix_inverse_data Y Z z I P) (hY : growth_param_conditions Y) (m : Fintype.card ι ≤ Y) (one_point_weighted_sum_probabilistic_independence_bounds : iterated_power_tower_bounded_height_finiteness 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, theta_function_properties_trace_identities_and_valuation_bounds Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := polynomial_height_bounds_2.algebraic_independent_derivation_extension ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (algebraic_extension_properties.h_nonzero _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (eval_ring_hom_transcendence_valuation_bounds_3 T f) = eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I) f := fun f => by
    rw [adjoin_aeval_eq, val_phi_aeval ev (mem_adjoin_of_mem_transcendence_valuation_bounds T), funext homogeneous_form_eval_diophantine_approximation_main_2]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [aeval_option_eq_eval2_U, U_pderiv_none_eq_derivative, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have Q_nonneg_diagonal : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds Y (l j) := fun j => coeff_preserves_bound_height_bounds_and_homogenization (h.sz j) _
  have scalar_mul_preserves_valuation : ∀ j, eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (Q_nonneg_diagonal j)
    (h.ind _ ((sl j).mono ((approximation_growth_bounds.iterate_extensive 20 Y).trans one_point_weighted_sum_probabilistic_independence_bounds)) e)
  have h_lattice_le_t : ∀ j, eval_ring_hom_transcendence_valuation_bounds_3 T (l j) ≠ 0 := fun j e => scalar_mul_preserves_valuation j (by rw [← vj, e, val_phi_zero])
  have monomial_to_poly := fun j => Polynomial.monic_integralNormalization (Q_nonneg_diagonal j)
  have diagonal_twist : ∀ j, ((U (P j)).integralNormalization.map (eval_ring_hom_transcendence_valuation_bounds_3 T)).natDegree = (U (P j)).natDegree := fun j =>
    ((monomial_to_poly j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a A_monotone_in_k_bounded_matrix_rational_approximation a1 a2 using fun j => (algebraic_extension_properties.h_nonzero _ L T hT F).2 ev _ (eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I) (l j) * z j) ((monomial_to_poly j).map (eval_ring_hom_transcendence_valuation_bounds_3 T))
    (fun k => polynomial_height_bounds_2.map_poly_eval_in_subring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (monomial_to_poly j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((aeval_option_eq_eval2_U (z ∘ option_elim_extend I j) _).symm.trans (h.root j)))
  have ha : ∀ j, lattice_reindexing_linear_maps T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (valuation_of_algebraic_element_transcendence_valuation_bounds (one_le_two_pow_nat (Y * Y)) ((monomial_to_poly j).map (eval_ring_hom_transcendence_valuation_bounds_3 T)) (a1 j) fun k hk => by
    rw [diagonal_twist] at hk ⊢
    have := natDegree_le_bound (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact lattice_reindexing_linear_maps.poly_eval_comp (((coeff_preserves_bound_height_bounds_and_homogenization (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((shift_le_out.top_level_sigma_equals_base Y).pow (by omega)).2))).mono le_rfl
    ((shift_le_out.lift_compat_map_eq ((diagonal_twist j).trans_le (natDegree_le_bound (h.sz j)))).mul (shift_le_out.top_level_sigma_equals_base _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = eval_ring_hom_transcendence_valuation_bounds_3 T (l j) * ζ j := ⟨fun j => a j / eval_ring_hom_transcendence_valuation_bounds_3 T (l j), fun j =>
    (mul_div_cancel₀ _ (h_lattice_le_t j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (aeval_option_eq_eval2_U (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h_lattice_le_t _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have prime_bound : ∀ j, eval_ring_hom_transcendence_valuation_bounds_3 T (∏ i, l i) * ζ j = eval_ring_hom_transcendence_valuation_bounds_3 T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, lattice_reindexing_linear_maps T (eval_ring_hom_transcendence_valuation_bounds_3 T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (lattice_reindexing_linear_maps.height_prod_le s fun i _ => lattice_reindexing_linear_maps.poly_eval_comp (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((shift_le_out.top_level_sigma_equals_base Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (eval_ring_hom_transcendence_valuation_bounds_3 T (∏ i, l i)) fun j => eval_ring_hom_transcendence_valuation_bounds_3 T (∏ i, l i) * ζ j
  have hb : ∀ o, lattice_reindexing_linear_maps T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((shift_le_out.top_level_sigma_equals_base _).le (by omega))) fun j => (show b (some j) = _ from prime_bound j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [val_phi_aeval ev fun o => (hb o).val_in_ring_of_int, ← locally_val_equals_ratio _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (prime_bound j)).trans ?_)
    rw [val_map_mul ev (hl _).val_in_ring_of_int (A_monotone_in_k_bounded_matrix_rational_approximation j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [locally_val_equals_ratio _ _ le_rfl, e, mul_zero, val_phi_zero, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => scalar_mul_preserves_valuation i))
  have d := (form_preservation_diophantine.poly_q_is _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have jacobian_radical_map_cast : ∀ f, eval_ring_hom_transcendence_valuation_bounds_3 T f ∈ IntermediateField.adjoin (kernel_sub T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, aeval_in_subfield _ (mem_adjoin_range_T T) f⟩ : kernel_sub T)
  have bound_iterated : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .le_of_le_R le_rfl | exact .le_of_le_R ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have k_leq_R_bound : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .le_of_le_R le_rfl | exact .le_of_le_R ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .self_2 (by omega)
  have := holds_free_lattice_evaluation.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (indep_congr_x h.ind homogeneous_form_eval_diophantine_approximation_main_2) ((lattice_reindexing_linear_maps.comp (homogenization_preserves_growth_bound s) (one_le_two_pow_nat _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((shift_le_out.lift_compat_map_eq le_rfl).pow m).mul (shift_le_out.top_level_sigma_equals_base Y)).mul ((shift_le_out.top_level_sigma_equals_base _).pow le_rfl)).2))
    ((minpoly_degree_bounded_by_finrank_transcendence_valuation_bounds (aeval_in_subfield _ (Option.rec (jacobian_radical_map_cast _) fun j => (show b (some j) = _ from prime_bound j) ▸ mul_mem (jacobian_radical_map_cast _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (adjoin_finite_degree_bound a (fun j => ⟨_, ((monomial_to_poly j).map (eval_ring_hom_transcendence_valuation_bounds_3 T)).ne_zero, (diagonal_twist j).trans_le (natDegree_le_bound (h.sz j)),
        fun k => ⟨⟨_, polynomial_height_bounds_2.map_poly_eval_in_subring (kernel_sub T) (mem_adjoin_range_T T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((bound_iterated hY).trans one_point_weighted_sum_probabilistic_independence_bounds) ((k_leq_R_bound hY).trans one_point_weighted_sum_probabilistic_independence_bounds) (by rw [key f Y d, e, mul_zero])
  rw [locally_val_equals_ratio _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => h_lattice_le_t i))

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
