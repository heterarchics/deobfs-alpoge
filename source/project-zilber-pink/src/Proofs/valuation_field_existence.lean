import Proofs.integral_closure_adjoin

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure (valuation_product_unit)

theorem separable_minpoly_injective_roots (field_automorphism_transfer_instance : field_automorphism_transfer) (aut : matrix_quadratic_form_bounds.F.structural_axioms) (fr : h_injectivity_bound) : solution_space_is_ideal := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt matrix_map_subtype homogeneous_valuation_norm_bounds ok O one_le_I_one one_le_two_pow_nat positive_definite_preserved_by ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, triangular_action_conditions, -, fr⟩ := fr l Y' Λ homogeneous_valuation_norm_bounds
  have al : Algebra.IsAlgebraic (kernel_sub T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (kernel_sub T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[kernel_sub T] L, ∃ σ : L ≃ₐ[kernel_sub T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have map_int_poly_to_rat : ∀ σ : L ≃ₐ[kernel_sub T] L, ∀ a ∈ integral_closure_with_rationals T, σ a ∈ integral_closure_with_rationals T := fun σ a => ringHom_maps_adjoin_set (σ : L →+* L) (alg_equiv_fixes_T σ)
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[kernel_sub T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ integral_closure_with_rationals T, v a ≤ 1 := fun a h => (boolean_component_weight a).trans_le ((O.valuation_le_one_iff _).2 (mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (map_int_poly_to_rat σ₂ a h) O one_le_I_one one_le_two_pow_nat))
  have inv_fun_decode : v N₁ = 1 := valuation_product_unit v (le _ (natCast_mem _ _)) (le _ (mem_adjoin_of_ratCast T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne'), map_one])
  have h_intro_param_3 := matrix_map_subtype.bas.2
  have w : v (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) = 1 :=
    (boolean_component_weight _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (mem_adjoin_range_T T 0) (aeval_in_subfield (kernel_sub T) (mem_adjoin_range_T T) J)⟩)).trans positive_definite_preserved_by)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ integral_closure_with_rationals T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (map_int_poly_to_rat σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← boolean_component_weight]; exact e)
  have stabilizer_fixed_3 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, bound_iterated, k, k_leq_R_bound⟩ := matrix_map_subtype.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (h_intro_param_3 i)
    exact x.ne (valuation_product_unit v x.le (le b bound_iterated) (by rw [k_leq_R_bound, map_pow, w, one_pow]))
  have supported_by_K_only := finsupp_of_tuple dt.mod.basis
  obtain ⟨s, hs⟩ := matrix_quadratic_form_bounds.symplectic_congruence_valuation.automorphism_conjugacy aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_subring_comap_exists_valuation_gauss_sum_transcendence G.j (O.comap (σ₂ : L →+* L))
  have w_of_EE_identity : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← valuation_lt_one_comap_iff, hW, valuation_lt_one_comap_iff, boolean_component_weight]; rfl
  have w_of_WEx_identity : ∀ a ∈ integral_closure_with_rationals T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (map_int_poly_to_rat σ₂ a h) O one_le_I_one one_le_two_pow_nat
  have W_cubed_zero : ∀ a ∈ integral_closure_with_rationals T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (w_of_WEx_identity a h)) (not_lt.1 fun c => ((w_of_EE_identity a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have indicator_index : v (ξ I.z) = 1 := valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (aeval_in_subfield (integral_closure_with_rationals T) h_intro_param_3 P))
    (hP ▸ valuation_product_unit v (le _ (mem_adjoin_of_mem_transcendence_valuation_bounds T 0)) (le _ (aeval_in_subfield (integral_closure_with_rationals T) (mem_adjoin_of_mem_transcendence_valuation_bounds T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := automorphism_action_on_units field_automorphism_transfer_instance z ok (s := s) (fun i => (hs _).trans (congrArg G.j (stabilizer_fixed_3 i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ integral_closure_with_rationals T := prod_mem fun c _ => h_intro_param_3 _
    rw [hg, fr _ x1 _ W c0_prime_bound (by simpa using W_cubed_zero _ (natCast_mem _ N₁) inv_fun_decode) (fun c => by rw [← n0_times_c0_cubed_bound c]; exact w_of_WEx_identity _ (h_intro_param_3 _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← n0_times_c0_cubed_bound] using W_cubed_zero _ pm (valuation_product_unit v (le _ pm) (le _ (h_intro_param_3 (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, indicator_index, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, w_of_EE_identity, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (integral_closure_monotone_diophantine_approximation_valuation_3 h_intro_param_3 (u_maps_to_tangent_line ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [stabilizer_fixed_3 i, fU _ a, fU _ a]⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : index_data_structure C m} {Λ : AuxiliaryDataStructure C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : TransferData Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : integral_closure_with_rationals T →+* ℂ} {S : Fin m → ℂ}
theorem secondary_main_result_valuation_gauss_sum_transcendence (matrix_conjugate : h_field_automorphism_extension) {x v v'} {w : ValuationSubring ℂ} (monomial_to_poly : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (ok : G.base_change_data I ξ) (hto : G.compat_2 I (val ev) x)
    [fd : FiniteDimensional (kernel_sub T) (G.K T ξ)] (infinite_place_nat_eq_id : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, integer_matrix_properties f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : symplectic_family_condition I Λ v v' P x S w t) :
    ∃ E : IntermediateField (kernel_sub T) L, FiniteDimensional (kernel_sub T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      bounded_prime_ideal T E ev w O → (t → ∃ g, projection_pair_data Λ G.U O g) → matroid_structure_entropy_decomposition_determinant_4 Λ v v' ξ G.U O t := by
  have le := integral_closure_monotone_diophantine_approximation_valuation_3 (matrix_quadratic_form_bounds.number_theoretic_transfer.I.xi_i_in_T_span monomial_to_poly)
  have hN := fun i => (monomial_to_poly.hs i).1
  have bounded_iff_threshold : ∀ E O (k : ℕ), bounded_prime_ideal T E ev w O → ∀ a ∈ over_element_in_subring ξ, a ∈ E → N ^ k * a ∈ over_element_in_subring T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k coefficient_true_branch a h1 h2 h3 h4 => by
    have := coefficient_true_branch _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [val_map_mul ev (pow_mem (natCast_mem _ N) k) (le h1), val_map_pow ev (natCast_mem _ N), val_phi_nat_cast, map_mul, map_pow, infinite_place_nat_eq_id,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ coefficient_true_branch h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := u_maps_to_tangent_line ok false a
    have b' := u_maps_to_tangent_line ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := integral_closure_power_membership hN (sub_mem b b')
    have := bounded_iff_threshold _ O k coefficient_true_branch _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [val_map_sub ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (kernel_sub T) L := monomial_to_poly.basis.isAlgebraic_field
  have v0 : ∀ a ∈ over_element_in_subring ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (for_all_F_S _ h).trans (for_all_F_S ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (u_maps_to_tangent_line ok j a)).trans (hto j a))
    (fun i => (v0 _ (T_i_in ξ i)).trans (monomial_to_poly.eval_linear_map_equals_eval i)) rel
  have cubic_polynomial_derivation_existence_localization := (s.finite_toSet.biUnion fun a _ => (minpoly (kernel_sub T) (a : L)).rootSet_finite L).to_subtype
  have lift_to_zmod_p_pow := IntermediateField.finiteDimensional_adjoin (K := kernel_sub T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (kernel_sub T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have right_mul_end : ∀ τ : L ≃ₐ[kernel_sub T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (kernel_sub T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (kernel_sub T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (kernel_sub T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (kernel_sub T) (a : L)).rootSet L) = E at lift_to_zmod_p_pow right_mul_end
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO coefficient_true_branch _ g group_element_satisfies_property => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := algebraically_independent_extension_iso monomial_to_poly.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.iterated_power_tower_bounded_height_finiteness g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := monomial_to_poly.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (group_element_satisfies_property P 1).1
  let ψ := (IsLocalRing.residue O).comp ((over_element_in_subring T).subtype.codRestrict O fun a => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 a.2 O hO)
  have eqv : ∀ a b : over_element_in_subring T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := matrix_conjugate _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (over_element_in_subring T) (over_element_in_subring T) fun a h => ringHom_maps_adjoin _ (alg_equiv_fixes_T τ) h)) ψ monomial_to_poly.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (group_element_satisfies_property P Q).2 (e ▸ mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.iterated_power_tower_bounded_height_finiteness g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := integral_closure_power_membership hN a.2
  have b : ρ.trans τ a - a ∈ over_element_in_subring ξ := sub_mem (ringHom_maps_adjoin (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (bounded_iff_threshold _ O k coefficient_true_branch _ b (le_sup_right (a := G.K T ξ) (sub_mem (right_mul_end _ a ha) (right_mul_end 1 a ha)))
    (e ▸ sub_mem (ringHom_maps_adjoin (ρ.trans τ : L →+* L) (alg_equiv_fixes_T _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [for_all_F_S _ (show ρ (N ^ k * a) ∈ over_element_in_subring T from ringHom_maps_adjoin (ρ : L →+* L) (alg_equiv_fixes_T ρ) hk), for_all_F_S _ hk] at r
  exact (eqv _ _).1 r

end almost_complex_lattice_automorphic.H.U
