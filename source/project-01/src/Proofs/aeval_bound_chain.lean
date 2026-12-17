import Proofs.height_bound_nullstellensatz
import Proofs.bounded_elimination_multilinear
import Proofs.bounded_elimination_height
import Proofs.poly_norm_ideal_bound
set_option autoImplicit false

namespace parametrization_bound_main_framework.bounded_elimination_multilinear
end parametrization_bound_main_framework.bounded_elimination_multilinear
namespace effective_nullstellensatz_2.bounded_elimination_multilinear
open parametrization_bound_main_framework parametrization_bound_main_framework.bounded_elimination_multilinear
variable [height_bound_class]
open MvPolynomial Matrix reduction_valuation_roth E291425 transcendence_bounded_freeness transcendence_bounded_freeness.weighted_family hilbert_function_degree_bounds Submodule
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
theorem aeval_comp_C_eq_algebraMap {ι κ Q L : Type} [Field Q] [Field L] [Algebra Q L] (w : ι → L) (y : κ → Q) :
    (aeval w : MvPolynomial ι Q →ₐ[Q] L) ∘ C ∘ y = algebraMap Q L ∘ y := _root_.funext fun _ => aeval_C _ _

theorem bound_sum_involving_T6 {e δ t j : ℕ} (he : e ≤ j) (hd : δ ≤ j) (ht : t ≤ T 6 j) : e + 1 + (0 : Fin 2) + (e + 1 + (1 : Fin 2)) +
    δ * (e + 1 + (1 : Fin 2)) + (t + δ) * (e + 1 + (1 : Fin 2)) ≤ T 10 j := by
  have r : ∀ i a, a ≤ j + 2 → Le i (T 6 j) a := fun i a h => .le_of_le_R (h.trans ((Nat.add_le_add_left (by omega) j).trans (iterate_ge_self_approximation_growth_bounds 6 _)))
  rw [Fin.val_zero, Fin.val_one]
  have a := r 0 (e + 1 + 1) (by omega)
  have b := r 0 δ (by omega)
  exact T_inequality_via_sum_indices 3 6 ((((r 0 (e + 1 + 0) (by omega)).add a).add (b.mul a)).add (((Le.le_of_le_R (j := 0) ht).add b).mul (a.mono (k := 1))))
theorem bound_card_product_function_space {ι : Type} [Fintype ι] [DecidableEq ι] {t j : ℕ} (n1 : card ι ≤ T 14 j) (ht : t ≤ T 14 j) :
    card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * T 20 (T 14 j) + 2 ≤ T 40 j := by
  have r : Le 3 (T 14 j) (card (ι × (Fin t → ι))) := .Le_antitone (Fintype.card_prod _ _).le ((Le.le_of_le_R n1).mul
    (.Le_antitone (card_fin_func_bound n1 ht (lt_of_lt_of_le (by norm_num) (shifted_iterate_satisfies_predicate 14 j))) ((Le.le_of_le_R (j := 0) le_rfl).pow (.le_of_le_R le_rfl))))
  exact T_inequality_via_sum_indices 24 14 (Le.add (r.mono.add ((Le.Le_antitone (Fintype.card_prod _ _).le ((Le.le_of_le_R n1).mul r)).mono.mul ((Le.le_of_le_R (j := 0) le_rfl).T 20))) Le.le_of_le_default)

set_option maxHeartbeats 800000 in
theorem to_end (integral_dependence_property_proof : integral_dependence_property_height_bound_dynamical_systems) : emptiness_of_extension := fun M κ δ D k G ok j ε mul_decompose_succ h_mul_decompose max_valuation ⟨A, B, Y, le, discriminant_coeff, d_a_param, eval_composed_with_w_nonzero, hY⟩ => by
  have e1 := height_bound_class.one.trans h_mul_decompose
  obtain ⟨t, ht, G', hG⟩ := integral_dependence_property_proof M κ δ D k G ok
  have two := D.two
  have anticommuting_kernel_product := ok.le
  obtain ⟨L, _, _, x, φ, hx, top, hφ⟩ := pair_set_from_generators D.prime (F := D.F) fun P =>
    ⟨weighted_family.affine_set D.prime D.hom D.map_field_element (by omega) D.maps D.nd, D.maps P⟩
  obtain ⟨τ, t0, hτ⟩ : ∃ τ : (tangent_space_structure M dual_algebraic_closure_Q ⧸ D.I) →ₗ[dual_algebraic_closure_Q] L, LinearMap.ker τ = ⊥ ∧ ∀ P, τ (Ideal.Quotient.mk D.I P) = aeval x P :=
    ⟨(Ideal.Quotient.liftₐ D.I (aeval x) fun P => (hx P).2).toLinearMap, LinearMap.ker_eq_bot'.2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hx P).1 z), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ a, Fin (A.r a) → tangent_space_structure M dual_algebraic_closure_Q, ∀ a i, Ψ a i = linear_combination_polynomials (B a i) (A.P a) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a i, (Ψ a i).IsHomogeneous (A.e + 1 + a) := fun a i => hΨ a i ▸ linear_combination_preserves_homogeneity _ (A.hom a)
  have c : ∀ a, LinearIndependent dual_algebraic_closure_Q (aeval x ∘ Ψ a) ∧
      span dual_algebraic_closure_Q (Set.range (aeval x ∘ Ψ a)) = span dual_algebraic_closure_Q (Set.range fun i => aeval x (A.P a i)) := fun a => by
    have := (A.ind a).map' τ t0
    simp only [Function.comp_def, hτ, hΨ, aeval_linear_combination_norm_and_integral_dependence] at this ⊢
    exact non_degeneracy_transfer_matrix_transcendence (d_a_param a) this
  have hm : span dual_algebraic_closure_Q (Set.range (aeval x ∘ Ψ 1)) = probability_x dual_algebraic_closure_Q x (aeval x ∘ Ψ 0) := by
    have := congrArg (Submodule.map τ) A.mul
    simp only [map_span, ← Set.range_comp, Function.comp_def, hτ] at this
    simp only [map_mul, aeval_X] at this
    rw [indicator_eq_sum, (c 0).2, (c 1).2, ← indicator_eq_sum, this]
  have h0 := (c 0).1.ne_zero ⟨0, A.ne⟩
  have index_reindexing_map : LinearIndependent dual_algebraic_closure_Q x := Fintype.linearIndependent_iff.2 fun v z i => by
    have := congrArg (eval (Pi.single i 1)) (max_valuation.1 (linear_combination_polynomials v X) ((hx _).1 (by simpa only [aeval_linear_combination_norm_and_integral_dependence, aeval_X] using z))
      (linear_combination_preserves_homogeneity _ (isHomogeneous_X dual_algebraic_closure_Q)))
    simpa [eval_commutes_with_dual_map] using this
  have one_point_to_k : ∀ i, φ (x i) = aeval x (D.F i) := fun i => by simpa using hφ (X i)
  choose f hf using fun i => homogeneous_aeval_via (D.map_field_element i) x
  choose g' hg' using fun i l => homogeneous_aeval_via ((hG i).2 l) x
  simp only [← one_point_to_k] at hf
  have fixed_point_transfer : ∀ (y : good_data_structure_galois_lattice_torsion (Fin (M + 1)) (Fin (A.r 0)) (Fin (A.r 1)) δ t → dual_algebraic_closure_Q) k,
      E ⟨0, A.ne⟩ (algebraMap dual_algebraic_closure_Q L ∘ y) (aeval x ∘ Ψ 0) (aeval x ∘ Ψ 1) (φ ∘ aeval x ∘ Ψ 1) k = 0 ↔ ∀ z : Y,
        E ⟨0, A.ne⟩ y (aeval z.1 ∘ Ψ 0) (aeval z.1 ∘ Ψ 1) (aeval (primrec_fst_of_tuple D.F z.1) ∘ Ψ 1) k = 0 := fun y k => by
    obtain ⟨e, l, h⟩ := E_homogeneous_degree_bound ⟨0, A.ne⟩ y (hom 0) (hom 1) (q' := bind₁ D.F ∘ Ψ 1) (fun i => (hom 1 i).aeval _ D.map_field_element) k
    have a : ∀ z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, E ⟨0, A.ne⟩ y (aeval z ∘ Ψ 0) (aeval z ∘ Ψ 1) (aeval (primrec_fst_of_tuple D.F z) ∘ Ψ 1) k =
        aeval z (E ⟨0, A.ne⟩ (C ∘ y) (Ψ 0) (Ψ 1) (bind₁ D.F ∘ Ψ 1) k) := fun z => by
      rw [constraint_E_commutes_with_ring_map, aeval_comp_C_eq_algebraMap]
      congr 1
      exact _root_.funext fun i => (aeval_bind₁ _ _ _).symm
    rw [show φ ∘ aeval x ∘ Ψ 1 = aeval x ∘ bind₁ D.F ∘ Ψ 1 from _root_.funext fun i => hφ _, ← aeval_comp_C_eq_algebraMap x, ← constraint_E_commutes_with_ring_map, hx]
    refine ⟨fun m z => (a z).trans ((hY z z.2).1 m), fun m => by_contra fun n => ?_⟩
    obtain ⟨z, term_one_x, total_scale⟩ := eval_composed_with_w_nonzero _ ⟨n, e, l.trans (bound_sum_involving_T6 (by omega) (by omega) (T_monotone_in_both_args ht)), h⟩
    exact total_scale ((a z).symm.trans (m ⟨z, term_one_x⟩))
  obtain ⟨y₀, a0, a1⟩ := ex φ h0 (c 1).1 index_reindexing_map hm hf (G := g') fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, hg', one_point_to_k] using (hx _).2 (hG i).1
  have hh : ∀ (z : Y) a, ∀ w ∈ ({z.1, primrec_fst_of_tuple D.F z.1} : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower M)), weighted_sum_sieve_parameters_and_approximation (aeval w ∘ Ψ a) ≤ ε := fun z a w m =>
    (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext fun i => (congrArg (eval w) (hΨ a i)).trans (eval_linear_combination_norm_and_integral_dependence _ _ _))).trans_le ((hY z z.2).2 a w m)
  have n0 : 0 < T 14 j := lt_of_lt_of_le (by norm_num) (shifted_iterate_satisfies_predicate 14 j)
  have n1 : card (Fin (M + 1)) ≤ T 14 j := (Fintype.card_fin _).trans_le (T_lower_bound_via_x 14)
  obtain ⟨y, index_three, box_power, box_scalar_multiple⟩ := bounded_cover_monotone (σ := Y) ⟨0, A.ne⟩ n1 ((Fintype.card_fin _).trans_le (T_lower_bound_via_x 14)) ((Fintype.card_fin _).trans_le (T_lower_bound_via_x 14))
    (T_lower_bound_via_x 14) (T_monotone_in_both_args ht) ((Fintype.card_coe Y).trans_le discriminant_coeff) n0 e1 (fun z => hh z 0 _ (.inl rfl)) (fun z => hh z 1 _ (.inl rfl))
    (fun z => hh z 1 _ (.inr rfl)) a0 fun z k => (fixed_point_transfer y₀ k).1 (a1 k) z
  obtain ⟨g, s, u, g_at_base, s0, hu⟩ := index_type_constructor φ h0 (c 1).1 hm hf (fun V => max_valuation.2 L x φ V (Ideal.ext hx) top (_root_.funext one_point_to_k)) index_three
    fun k => (fixed_point_transfer y k).2 fun z => box_power z k
  have U : aeval x ∘ (fun i => linear_combination_polynomials (g i) X) = u := _root_.funext fun i => by
    simpa only [Function.comp_apply, aeval_linear_combination_norm_and_integral_dependence, aeval_X] using (hu i).1
  have U' : ∀ z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, aeval z ∘ (fun i => linear_combination_polynomials (g i) X) = g *ᵥ z := fun z => _root_.funext fun i => eval_commutes_with_dual_map _ _
  have key : ∀ z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, D.I ≤ witt_ideal dual_algebraic_closure_Q z → δ * weighted_sum_sieve_parameters_and_approximation (g *ᵥ z) + 2 * height_bound_class.ω ≤ (T 40 j : ℕ) * ε + weighted_sum_sieve_parameters_and_approximation (g *ᵥ primrec_fst_of_tuple D.F z) := fun z hz => by
    have tr : ∀ P P' : tangent_space_structure M dual_algebraic_closure_Q, aeval x P = aeval x P' → aeval z P = aeval z P' := fun P P' h =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz ((hx _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h)))))
    have nat_index_eq : g *ᵥ primrec_fst_of_tuple D.F z = s • d_dx2 y (g *ᵥ z) := _root_.funext fun i => by
      have := tr (bind₁ D.F (linear_combination_polynomials (g i) X)) (C s * d_dx2 (C ∘ y) (fun i => linear_combination_polynomials (g i) X) i) (by
        rw [← hφ, map_mul, quadratic_form_commutes_with_ring_map, aeval_comp_C_eq_algebraMap, U, aeval_C, ← (hu i).2.1, ← U]; rfl)
      rw [aeval_bind₁, map_mul, quadratic_form_commutes_with_ring_map, aeval_comp_C_eq_algebraMap, U', aeval_C] at this
      exact (congrFun (U' _) i).symm.trans this
    have pair_two_eq_add := hensel_derivative_val_one_factorization box_scalar_multiple (u := g *ᵥ z) (v := d_dx2 y (g *ᵥ z)) fun i => by
      have := tr (linear_combination_polynomials (g i) X ^ (t + δ)) (∑ l, degree_sequence (C ∘ y) (fun i => linear_combination_polynomials (g i) X) i l * d_dx2 (C ∘ y) (fun i => linear_combination_polynomials (g i) X) l) (by
        simp only [map_pow, map_sum, map_mul, quadratic_form_commutes_with_ring_map, bilinear_form_commutes_with_ring_map_bounded_elimination_multilinear, aeval_comp_C_eq_algebraMap, U]
        exact (congrArg (· ^ (t + δ)) (congrFun U i)).trans (hu i).2.2)
      simp only [map_pow, map_sum, map_mul, quadratic_form_commutes_with_ring_map, bilinear_form_commutes_with_ring_map_bounded_elimination_multilinear, aeval_comp_C_eq_algebraMap, U'] at this
      exact (congrArg (· ^ (t + δ)) (congrFun (U' z) i)).symm.trans this
    have pair_three_eq_mul := bound_card_product_function_space n1 (T_monotone_in_both_args ht)
    have pair_four_eq_neg := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 pair_three_eq_mul) (zero_le_one.trans e1)
    have bounded_isotropic_set_cardinality := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (card (Fin (M + 1) × (Fin t → Fin (M + 1))))) e1
    rw [nat_index_eq, height_smul_invariant_reduction_valuation_roth _ s0]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc, Nat.cast_ofNat] at pair_four_eq_neg
    linarith
  obtain ⟨C, hC⟩ := parametrization_bound_main_framework.G.homogeneous_poly_norm_bound_variety_ideal_tools (fun i => linear_combination_polynomials (g i) X) fun i => linear_combination_preserves_homogeneity _ (isHomogeneous_X dual_algebraic_closure_Q)
  refine ⟨g, g_at_base, fun z ⟨_, hz, _, sl⟩ => ?_⟩
  obtain ⟨n, h | h⟩ := sl.orbit_action two (fun v => weighted_sum_sieve_parameters_and_approximation (g *ᵥ v)) fun v => (congrArg weighted_sum_sieve_parameters_and_approximation (U' v)).ge.trans (hC v)
  · exact h.trans (mul_le_mul (Nat.ofNat_le_cast.2 (le_trans (by norm_num) (shifted_iterate_satisfies_predicate 40 j))) h_mul_decompose (zero_le_one.trans height_bound_class.one) (Nat.cast_nonneg _))
  refine le_of_add_le_add_right (h.trans (key _ ?_))
  clear h
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun P h => (aeval_bind₁ _ _ _).symm.trans (ih (D.maps P h))

end effective_nullstellensatz_2.bounded_elimination_multilinear
