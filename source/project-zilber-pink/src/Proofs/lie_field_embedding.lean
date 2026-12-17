import Proofs.lagrange_basis_approximation
import Proofs.nilpotent_commutator_results

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Top.galois_span_eigenvectors
open Polynomial Finset IntermediateField Module
theorem lie_field_existence_with_embedding (s : Finset filtration_structure_filtration_weight_decomposition) (n : ℕ) (cm : ∀ E ∈ s, Lie.matrix_entrywise_bounded_analytic E) {r : ℕ} (left_right_mul : n * n + n * s.sup (fun E => finrank ℚ E) + 4 ≤ r) (p : r.Prime) :
    ∃ E, E = adjoin ℚ ((root_set_union (n * n) (r ^ (n * n + 1)) ∪ (X ^ (4 * r) - C 1 : ℚ[X]).rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)) ∧ 3 < r ∧ Lie.matrix_entrywise_bounded_analytic E ∧
      weight_data_structure_analytic_structural_axioms r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * finrank ℚ E' ≤ finrank ℚ E := by
  have fin24_to_fin4_integer_table : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have entropy_bound_m : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero fin24_to_fin4_integer_table 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ root_set_union (n * n) (r ^ (n * n + 1)), star a = a := fun a h => G_real_coe_incidence (Set.mem_iUnion.1 h).choose_spec
  let S := (root_set_union (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(root_set_union (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := root_set_union (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((entropy_bound_m z).2 h)))
  refine ⟨adjoin ℚ S, rfl, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    good_tuple_structure_polynomial_representation_and_determinant_solvers.val_adjugate ?_⟩, fun ν le_add_dup h f monomial_to_poly d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ root_set_union _ _ := Set.mem_iUnion.2 ⟨_, automorphism_preserves_rational_roots σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((entropy_bound_m z).1 h) fin24_to_fin4_integer_table.ne')).symm
      exact ⟨.inl (.inr (automorphism_preserves_rational_roots σ h)), by rw [k _ h, k _ (automorphism_preserves_rational_roots σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := epsilon_approximation_by_adjoin (m := n * n) le_add_dup p h (by omega) monomial_to_poly (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, exp_action_on_X re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : filtration_structure_filtration_weight_decomposition => finrank ℚ E) hE)
    omega
end almost_complex_lattice_automorphic.Top.galois_span_eigenvectors
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.nilpotent_commutator_results
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds almost_complex_lattice_automorphic.Top.special_element_embedding Submodule
open matrix_degree_bounded (good_submodule_condition growth_param_conditions)
set_option maxSynthPendingDepth 3 in
theorem comap_mulvec_preserves_structure (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (sp : transfer_structure_congruence.step_2_commutator_property) {D : data_bundle_almost_complex_lattice_automorphic} {c 𝔱 U} (b : growth_param_conditions D c 𝔱) (r : good_submodule_condition c 𝔱 U) {D₁ : data_bundle_almost_complex_lattice_automorphic} {φ : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℤ}
    (inj : Function.Injective φ.mulVec) (hom : ∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) (la : ∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁)
    (z : ad D.L ℝ (c - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0) :
    torus_chart_compatibility c 𝔱 U D₁ (𝔱.comap (φ.map Int.cast).mulVecLin) φ (c - φ.map Int.cast *ᵥ D₁.y₀) := by
  have t := r.1
  have entrywise_differentiability_quadratic_form_factorization := ((field_descent_valuation_3 D U c).2 t).2.1
  have iq := LinearMap.ker_eq_bot.1 (mulvec_injective_trivial_kernel inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := ad_int_to_ring_transfer_special_element_embedding hom ℝ
  have hq := ad_int_to_ring_transfer_special_element_embedding hom ℚ
  have S_maps_basis_into_U := submodule_eq_image_of_mul_vec la
  have int_weight_to_lie := algebra_map_int_to_real φ
  rw [← int_weight_to_lie] at z hr
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → derivations_valuations_frobenius.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.morphism_data_spectral_diophantine_framework D₁ D α (c - map_to_real_x α *ᵥ D₁.y₀) ∧
      D.shifted_set U c = (map_to_real_x α *ᵥ · + (c - map_to_real_x α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := k _ rfl
    ⟨⟨matrix_right_inverse, b, r⟩, ⟨int_weight_to_lie ▸ matrix_left_inverse, inj, la⟩, ⟨(add_sub_cancel _ _).symm, int_weight_to_lie ▸ unit_shift_lemma⟩, pair_four_eq_neg_2⟩
  intro α eα
  simp only [← eα] at iq hq hr S_maps_basis_into_U z
  clear eα int_weight_to_lie la hom inj φ
  have commutator_x : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ map_to_real_x α *ᵥ v = map_to_real_x α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ real_span_lie U ↔ ∃ z, map_to_real_x α *ᵥ z = x := fun x => by
    rw [S_maps_basis_into_U, span_map_eq_map_span]; exact exists_congr fun z => and_iff_right mem_real_span_top
  have nat_literal_bound : respects_quadratic_scaling D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨top_contains_X x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => commutator_x x x', by rw [← coe_matrix_vecMul_commute, e]⟩⟩
    refine (map_injective_of_injective iq ((S_maps_basis_into_U.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, commutator_x x x'⟩
    · obtain ⟨v, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields w).1 c.1
      rw [← neg_mem_iff, ← ad_y_squared_neg_one t.1.1 c.2, e, e, span_map_eq_map_span]
      exact ⟨_, b ⟨mem_real_span_top, _, rfl⟩, rfl⟩
  have matrix_entry_bound_conjTranspose : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun a => mem_iff_ad_zero.trans
    ((forall₂_congr fun x _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]).trans (b.2.1 a).symm)
  have trans_basis_subset : ∀ y ∈ real_span_lie 𝔱, ∀ a ∈ real_span_lie U, y - a ∈ real_span_lie (D.exists_commute U) → a ∈ real_span_lie 𝔱 := fun y p a q o => matrix_entry_bound_conjTranspose ▸ mem_span_iff_ad_zero.2 fun s w => by
    have n := ad_real_span_pair_closure (L := D.L) (W := real_span_lie U) (fun x a x' b => coe_mem_real_span (r.2.1 x a x' b)) s w
    refine trivial_intersection_implies_zero sp t.1 entrywise_differentiability_quadratic_form_factorization (n a q) (mem_span_iff_ad_zero.2 fun u m => ?_)
    have := twisted_discriminant (L := D.L) s u (y - a)
    rwa [mem_span_iff_ad_zero.1 o u m, mem_span_iff_ad_zero.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, mem_span_iff_ad_zero.1 (matrix_entry_bound_conjTranspose.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have one_le_y_x := trans_basis_subset c b.1.2.2 _ ((uniform_exponent_for_power_equality_in_number_fields _).2 ⟨_, rfl⟩) (mem_span_iff_ad_zero.2 fun u m => by
    obtain ⟨v, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields u).1 m
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, S_maps_basis_into_U, Submodule.map_top]
  have fr := fun V : nat_le_mul_class D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : good_submodule_condition D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨nat_literal_bound.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← S_maps_basis_into_U, r.2.2.1],
    fun x _ n => (ad_nilpotent_has_preimage D₁ n).elim fun y q => iq ((r.2.2.2 _ (S_maps_basis_into_U.ge ⟨x, trivial, rfl⟩) (multiplicative_map_preserves_nilpotent (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← ad_antisymmetry_lie_algebra_adjoint_properties, ← commutator_x, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, map_to_real_x α *ᵥ x + (c - map_to_real_x α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (agreement_and_evaluation_property_holds_valuation_bound_substitution _ _ _ _ _ _ nat_literal_bound x ⟨p, mem_real_span_top⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from commutator_x x x' ▸ b.1.2.1 _ p _ q, span_rational_comap_iff.2 one_le_y_x⟩, fun a => ⟨fun p x q =>
    iq ((commutator_x a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 mem_real_span_top)⟩, r1⟩, ⟨hq, ⟨z, Top.U.bot_iff.2 fun φ ψ =>
        have := toR_mem_span_toR.1 (sub_mem b.1.2.2 one_le_y_x); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (uniform_exponent_for_power_equality_in_number_fields _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, double_submodule_via_product⟩ := orthogonal_complement_projection U (fun w => bounded_lattice_approximation.lie_module_property t.1) s
    have o : s - u ∈ D.exists_commute U := mem_iff_ad_zero.2 fun x m => bounded_lattice_approximation.lie_module_property t.1 (by
      rw [mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [ad_skew_orthogonality, double_submodule_via_product _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, coe_mem_real_span_iff.1 (trans_basis_subset _ (coe_mem_real_span w) _ (coe_mem_real_span u1)
      ((congrArg (· ∈ real_span_lie (D.exists_commute U)) (funext fun _ => Rat.cast_sub _ _)).mp (coe_mem_real_span o)))⟩
    have := mem_iff_ad_zero.1 o _ (S_maps_basis_into_U.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← commutator_x, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show int_to_rat_coe 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (is_isogeny_relation_lifting D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields Y).1 a
    refine ⟨_, exp_ad_preserves_set Y x0, ?_⟩
    have := ex_base_change (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := map_to_real_x α) (A' := ad D.L ℝ (map_to_real_x α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (map_to_real_x α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.nilpotent_commutator_results
