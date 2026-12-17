import Proofs.adic_lift_existence
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
import Proofs.germ_algebra_weight_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
variable {n l p m N : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : matrix_inverse_data n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : sq_matrix n A}
theorem composition_of_dependent_types {n_dim_2 term_jgvlvl : ℕ} {s_t_type s_t : fast_growing_bounds_algebraic.Y.bound_predicate} {P Q : local_property_family} (a : local_condition_lift (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) fun e _ => P e) (b : local_condition_lift (term_lkhxgh := term_jgvlvl) (Sₜ := s_t) fun e _ => P e → Q e) : local_condition_lift (term_lkhxgh := (Nat.mul 30 (Nat.add (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2) term_jgvlvl))) (Sₜ := (s_t_type).tower_le_prod (s_t)) fun e _ => Q e := fun s =>
  let (.intro (b := _) c ⟨h, u⟩) := a s
  let (.intro (b := _) c' ⟨_, v⟩) := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem lifting_dependent_function {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (h : prime_bounded_dot_product_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) fun p _ _ H μ Λ _ => Q p H μ Λ) {P : local_property_family}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : local_condition_lift (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).compose_bounded_search_witness fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
namespace hensel_structure
variable (W : hensel_structure p H μ Λ) (o : a.base_change_data p H μ Λ) (d : subspace_data_structure p I π) (u : IsRegular Γ.det)
include W o d u
end hensel_structure
theorem main_conclusion_with_hypotheses_weight_support_and_adic_conditions (ty : hensel_lift_step2) (fb : teichmuller_lift_step2) (gl_int_to_matrix_R : matrix_factorization_step2) (embed_to_r_vector : power_series_ring_properties) (main_structural_result_adic_completeness_and_polynomial_factorization : level_one_frobenius_property) (complete_subfield_norm_equality : level_one_integral_property) (ext : level_one_matrix_factorization_p_adic_valuation_galois_2) : lifting_property_level_4_top := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.uniform_property_def_p_adic_valuation_galois_2.up (
  composition_of_dependent_types main_structural_result_adic_completeness_and_polynomial_factorization (composition_of_dependent_types complete_subfield_norm_equality (composition_of_dependent_types ext (lifting_dependent_function (unit_top_for_mapped_predicate ty fb gl_int_to_matrix_R) fun p e W ext complete_subfield_norm_equality main_structural_result_adic_completeness_and_polynomial_factorization r m R _ a x G₂ G g o submatrix_2 fin_sum_inclusion al h_is_algebraic_6 property_N wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := embed_to_r_vector p 1 _ _ W.hp.1 r.nat_poly_bound_growth_bound_predicates.1.1 r.nat_poly_bound_growth_bound_predicates.1.2.1
  replace l' := l' _ r.nat_poly_bound_growth_bound_predicates.1
  obtain ⟨p_ne_o, shifted_family, max_bound_bounded_arithmetic_instances_3_2, st⟩ := r.local_ring_lift_condition
  have := galois_root_adjoin.affine_set r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => galois_root_adjoin.determinant_of_identity_is_zero P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', p_ne_o.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := bounded_factorial_instance (Ideal.quotientMap _ r.ι (computable_pred_nat_le_computable_function_closure_5 (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (fin_sum_inclusion f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := submatrix_2 _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : cell_lifting_data (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J left_kernel_of_one_minus_eps using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (complete_subfield_norm_equality r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => p_ne_o.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact h_is_algebraic_6 _ _)
  obtain ⟨monomial_to_poly, iA, -, ad⟩ := main_structural_result_adic_completeness_and_polynomial_factorization r
  obtain ⟨j, d, integrated_counting_function, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact monomial_to_poly (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (galois_root_adjoin.tau_pow_mem_A r _ _) (left_kernel_of_one_minus_eps i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j integrated_counting_function
  have := pd'.2.2.1
  have h_b_pi_pos : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨double_poly_map, t2⟩, -⟩ := o.etale_and_subring _ _ (adic_complete_principal_ideal pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, galois_root_adjoin.tau_pow_mem_A r d j⟩, Subtype.ext
    (by simpa using (h_b_pi_pos 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.etale_and_subring _ _ p_ne_o.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (double_poly_map f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((h_b_pi_pos _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' double_poly_map
  have coefficient_inl := (ty2 Y t).1
  have h_flat_case_cond : weight_decomposition_data e.H a _ (r.ι.comp x₁) _ _ := ideal_relation_map t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, bound_iterated, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have unit_submodule := map_weight_support_and_adic_conditions_3 coefficient_inl (r.A d).subtype
  have c1 := sandwich_mul_distrib c (phi_galois_inverse (((fb _ _ _ p_ne_o shifted_family).2 _ (hasse_deriv_transport_ring_hom bound_iterated r.ι r.nat_poly_bound_growth_bound_predicates.2.1)).2.2 _ _ _ b h_flat_case_cond) (bounded_det_F unit_submodule))
  obtain ⟨G', hG'⟩ := ((W.beta_characterization_via_ring_hom P).pair_implies_triple_at_one wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← inv_map_ring_hom (bounded_det_F coefficient_inl), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : weight_condition_and_lattice_diff e.H ⊤ c₀ := (W.beta_characterization_via_ring_hom P).property_preserved_under_injective_ring_map r.ι inj (hc ▸ bounded_mul_F (action_inverse_id unit_submodule) ⟨property_N, fun _ _ _ => trivial⟩)
  have c0 : commutes_with_all_tovs r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.nat_poly_bound_growth_bound_predicates.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (max_bound_bounded_arithmetic_instances_3_2.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) bound_iterated wn (action_inverse_id a0) (phi_galois_inverse c0 (bounded_det_F a0))
  have h_eps := prime_span_is_prime W.hp.1 W.hp.2 p_ne_o
  have t1 := ideal_relation_map t1 r.ι (computable_pred_nat_le_computable_function_closure_5 _)
  have ad_J_is_idempotent_cubed : cell_lifting_data (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ h_eps ad_J_is_idempotent_cubed).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ h_eps t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ h_eps m1).1.unique (co _ _ ad_J_is_idempotent_cubed t') h_flat_case_cond, mul_assoc, ← Matrix.map_mul, e1, inv_map_ring_hom (bounded_det_F a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 property_N.1), nonsing_inv_nonsing_inv _ (bounded_det_F unit_submodule)]))))
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
