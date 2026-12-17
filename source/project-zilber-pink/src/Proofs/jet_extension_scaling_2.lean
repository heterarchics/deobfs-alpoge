import Proofs.galois_fiber_p_adic_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic IsLocalRing
open Ideal (mem_span_singleton)
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {k : ℕ} {J J' : level_k_data e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : sq_matrix D.n ℚ} {E E₀ : symplectic_change_of_basis e} {g g' s ε : arithmetic_galois_representation_data e} {𝔥 : good_element_structure_graded_factorization_step}
def paired_relation_structure (J : level_k_data e k) (z : J.U.S →+* e.W) (ε : arithmetic_galois_representation_data e) : Prop := is_good_transform e.H.L ε ∧ strict_weight_vanishing e.H e.μ ε ∧ ∃ G,
  is_eisenstein_conjugate p e.H (e.prod_pow_units J.a J.φ) e.sigma_on_W (z.comp J.I.x) G ∧ commutes_with_all_tovs e.sigma_on_W G (weight_condition_commute_frobenius p e.H e.μ e.W) ε ∧ commutes_with_all_tovs e.sigma_on_W G (J.I.c.G.map z) (J.I.e.map z)
theorem from_automorphic_torus_weight {T} (h : matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 T α) : matroid_structure_entropy_decomposition_determinant_4 D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.eq_on_X_from_aeq.2.2.1)).symm).pow_left j, h⟩

namespace hensel_lift_structure
variable (κ : hensel_lift_structure e 𝔥)
include κ
theorem jet_extension_exists (J : level_k_data e k) : ∃ (V : p_ring e) (I : iterated_lift_data J.a V J.φ k), ∃ π, universal_lifting_property I π J.I.x ∧ sc_reaches_class J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.countable_mv_polynomial _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.p_lifts_to_ring (unit_preservation_under_map κ.p_in_weight_set.1 J.U.pad κ.p_ne_two_jet_integral_uniqueness (κ.integral_at_top J) b
    (unit_under_regular_and_weight_conditions (dot_product_bounded_by_one e.toapprox_condition_A) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.integral_at_top J) _).2 G b)
      (relation_transfer_via_unit J.I.fr.1.1.1 J.I.fr.2.1 (level_k_implies_integrality J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.block_embed i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.pair_element v).trans j)⟩
variable (r : triangular_group_structure e E₀)
include r
theorem scaling_factor_existence (b : matroid_structure_entropy_decomposition_determinant_4 D p β) (on : J.is_pull_family z (transpose_2 β D.y₀) E) : ∃ ε, matrix_to_complex e ε * E * le_pow_base_bound β = E₀ ∧ paired_relation_structure J z ε := by
  obtain ⟨x, ε, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := r.2 _ J.countable_mv_polynomial _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => inclusion_map_injective_pade_approximation_main e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.p_in_weight_set.2.1 κ.p_lifts_to_ring (κ.integral_at_top J) (z.comp J.I.x)).1
  have c := bounded_height_and_index_main_implication G ⟨_, J.p_lifts_to_ring, f⟩
  exact ⟨ε, eventually_property_c_at_top, e2, g_inverse_lipschitz, G, f, c, κ.mapped_G_satisfies_condition κ.p_in_weight_set.2.1 κ.p_lifts_to_ring f e2.1 g_inverse_lipschitz diagonal_at_level_k c⟩
theorem iterate_R_ge_two (b : matroid_structure_entropy_decomposition_determinant_4 D p β) (on : J.is_pull_family z (transpose_2 β D.y₀) E) (u : matrix_to_complex e ε * E * le_pow_base_bound β = E₀) : paired_relation_structure J z ε := by
  obtain ⟨ε', v, t⟩ := κ.scaling_factor_existence r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : symplectic_change_of_basis e => x * le_pow_base_bound β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation b, Matrix.mul_one] at this
  exact matrix_map_injective (matrix_congruence_left_cancellation on this) ▸ t
theorem membership_transfer_between_jets (o : z ∈ specialization_set_with_period J.I E₀ g) (o' : z' ∈ specialization_set_with_period J'.I E₀ g') : bounded_valuation_data J.U (specialization_set_with_period J.I E₀ (g * s)) z → bounded_valuation_data J'.U (specialization_set_with_period J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', h_valid_index, u', c'⟩ := o'
  have i := is_unit_det_of_is_unit (κ.iterate_R_ge_two r b on u).1.1
  have i' := is_unit_det_of_is_unit (κ.iterate_R_ge_two r b' h_valid_index u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (product_preserves_p_adic_condition b' (inverse_preserves_p_adic_condition b)) on (by
    rwa [← hom_composition_action, mul_assoc, left_inv_2 hb, mul_one]) ?_ (equiv_trans_divisibility_relation_filtration (equiv_mul_right_x _ c') (equiv_refl_divisibility_relation_filtration ?_))
    (equiv_trans_divisibility_relation_filtration (equiv_refl_divisibility_relation_filtration ?_) (equiv_trans_divisibility_relation_filtration (equiv_mul_left_x (g' * ε * (J.I.e.map z)⁻¹) (equiv_mul_right_x (ε⁻¹ * s) (equiv_symm_divisibility_relation_filtration c))) (equiv_refl_divisibility_relation_filtration ?_)))
  · rw [← Matrix.one_mul E', ← det_one_automorphic_torus_weight, ← nonsing_inv_mul _ i', transform_mul_action, transform_mul_action, mul_integral_extension_automorphism_4, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.pair_well_formed z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.pair_well_formed z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem jet_universe_contains_special_set (J : level_k_data e k) : J.U.is_clearable_by_scaling {z | ∃ α E, matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 ⊤ α ∧ J.is_pull_family z (transpose_2 α D.y₀) E} := fun f v =>
  (𝔥.twisted_eval_hom p _ _ J.U κ.p_in_weight_set).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.leaf_2.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, h_valid_index, u⟩ := ((n _ J.countable_mv_polynomial _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from on), L.mem_real_span_top⟩ E f on
      (is_unit_of_not_dvd_maximal κ.p_in_weight_set.2.1 κ.p_in_weight_set.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.countable_mv_polynomial _ J.ha α _ E' (from_automorphic_torus_weight al) h_valid_index
    obtain ⟨z₁, s₁, rfl⟩ := factor_through_distinguished 𝔥.el 𝔥.eps P κ.p_in_weight_set 𝔥.twisted_eval_hom (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.valuation_power_set_bound _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (map_dvd_2 e.ι (v z₁ s₁ ⟨α, E', al, h_valid_index⟩))) u
theorem self (o : z ∈ specialization_set_with_period J.I E₀ g) : bounded_valuation_data J.U (specialization_set_with_period J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.p_in_weight_set.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.p_in_weight_set 𝔥.twisted_eval_hom (𝒪 := fun x : sq_matrix _ (ZMod (p ^ k)) => specialization_set_with_period J.I E₀ (matrix_int_cast _ x)) ((κ.jet_universe_contains_special_set r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.scaling_factor_existence r (from_automorphic_torus_weight al) on
    (κ.t_is_divisible_by_p κ.p_in_weight_set.2.1 κ.p_lifts_to_ring b a.1 f diagonal_at_level_k c κ.p_in_weight_set.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, from_automorphic_torus_weight al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.definable_x κ.p_in_weight_set).meet_ladder L
  simpa only [mul_one] using κ.membership_transfer_between_jets r (s := 1) o' o (by rwa [mul_one])
theorem closure_implies_universe_membership (c : compatible_subring_structure J.U (specialization_set_with_period J.I E₀ g) z) : bounded_valuation_data J.U (specialization_set_with_period J.I E₀ g) z := c.closure_implies_universe_membership κ.p_in_weight_set 𝔥.twisted_eval_hom fun _ _ => κ.self r
theorem iterated_power_tower_bounded_height_finiteness (m : g ∈ galois_fixed_set e.H e.μ e.sigma_on_W) (o : z ∈ specialization_set_with_period J.I E₀ g') : ∃ (J₁ : level_k_data e k) (y : _), y ∈ specialization_set_with_period J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.iterate_R_ge_two r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.jet_extension_exists J
  have a := g_satisfies_condition_H κ.h_mu_property m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.p_in_weight_set.2.1 κ.p_lifts_to_ring f (degree_preservation_mul (g_satisfies_property_H κ.h_mu_property m) (ring_hom_image_preserves J.I.fr.1 z)) (relation_mul_limit_integral_valuation (filtration_implies_integrality a) (quotient_ker_map_first J.I.fr.2.1 z))
    (level_k_conjugation a (level_k_map_ring_hom z J.I.ok.2.2)) (isometry_composition d (by rw [commutes_with_all_tovs, m.2, nonsing_inv_mul_cancel_right _ _ (bounded_det_F a)]))
  exact ⟨⟨_, J.countable_mv_polynomial, _, J.ha, V, _, I, J.p_lifts_to_ring, n⟩, y, (t.hm.1.pair_element y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    equiv_trans_divisibility_relation_filtration h (equiv_trans_divisibility_relation_filtration (equiv_mul_left_x g c) (equiv_refl_divisibility_relation_filtration (mul_assoc _ _ _).symm))⟩
theorem mem_open_map_mul (m : g ∈ galois_fixed_set e.H e.μ e.sigma_on_W) (m' : g' ∈ lattice_reindexing_linear_maps e k E₀) (o : z ∈ specialization_set_with_period J.I E₀ (g * g')) : compatible_subring_structure J.U (specialization_set_with_period J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.iterated_power_tower_bounded_height_finiteness r (inverse_g_in_set κ.h_mu_property m) o
  have i := bounded_det_F (g_satisfies_condition_H κ.h_mu_property m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (bounded_det_F (g_satisfies_condition_H κ.h_mu_property m))] at q
  have := κ.membership_transfer_between_jets r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.closure_implies_universe_membership r ((isunit_equiv_across_lifts.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.definable_x κ.p_in_weight_set
end hensel_lift_structure

theorem e0_closure_and_membership_under_global_hypotheses (leaf_2 : loc_global_hypotheses) (twisted_eval_hom : p_henselian_ring_conditions) (shift_odd_indexed_linear_map : p_henselian_extension_completeness) (el : formal_etale_algebraic_uniqueness) (eps : etale_standard_property) (typeclass_composition : lift_uniqueness_condition) (existence_lift_and_compatibility_witt_vector_factorization : main_inductive_statement_pade_approximation_main) (nb : m_def_7) (span : hypothesis_pairwise) (opaque_relation_index_33 : F_divisibility_and_fixed_point_condition) : E0_closure_and_membership_condition :=
  Q_from_P_via_transfer opaque_relation_index_33 <| Q_from_P_via_transfer (main_structure_holds ⟨leaf_2, twisted_eval_hom, shift_odd_indexed_linear_map, el, eps, typeclass_composition, existence_lift_and_compatibility_witt_vector_factorization, nb, span⟩) <| Q_holds_for_large_primes fun D _ p _ e _ _ _ κ _ opaque_relation_index_33 k E₀ r => by
  refine ⟨fun g m g' m' => isunit_equiv_across_lifts.2 ⟨map_mul_int_to_complex m.1 m'.1, fun J z o f v => κ.mem_open_map_mul r m.1 m' o f fun y _ u => (isunit_equiv_across_lifts.1 m).2 J y u f v⟩,
    fun g m h => isunit_equiv_across_lifts.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M countable_mv_polynomial a ha U φ I p_lifts_to_ring n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, equiv_trans_divisibility_relation_filtration c (equiv_mul_right_x ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (opaque_relation_index_33 F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, product_preserves_p_adic_condition b (inverse_preserves_p_adic_condition b'), by rwa [← q, ← hom_composition_action, mul_assoc, left_inv_2 hb, mul_one], ?_,
      equiv_trans_divisibility_relation_filtration c (equiv_trans_divisibility_relation_filtration (equiv_mul_right_x ε (equiv_symm_divisibility_relation_filtration h)) (equiv_refl_divisibility_relation_filtration (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := torsion_element_is_diagonal ht
    obtain ⟨t', rfl⟩ := torsion_element_is_diagonal ht'.1
    have cm : matrix_to_complex e (diagonal t') * diagonal t = diagonal t * matrix_to_complex e (diagonal t') := by
      rw [show matrix_to_complex e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [transform_mul_action, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (le_pow_base_bound β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (matrix_to_complex e F), ← transform_mul_action, ← w]
    simp only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one]
  let J : level_k_data e k := ⟨M, countable_mv_polynomial, a, ha, U, φ, I, p_lifts_to_ring, n⟩
  obtain ⟨s, o⟩ := (membership_characterization_divisibility_relation_filtration (J := J)).1 o
  have i := bounded_det_F (g_satisfies_condition_H κ.h_mu_property m)
  obtain ⟨x, -, q, L⟩ := o.meet_ladder (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (equiv_trans_divisibility_relation_filtration (equiv_refl_divisibility_relation_filtration (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (equiv_mul_left_x g⁻¹ h)) (equiv_refl_divisibility_relation_filtration (by rw [mul_one, one_mul])) (κ.closure_implies_universe_membership r o))
  exact isunit_equiv_across_lifts.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.membership_transfer_between_jets r q o' L).definable_x κ.p_in_weight_set⟩

end almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
