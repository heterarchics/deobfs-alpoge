import Proofs.pade_approx_presentation
import Proofs.congruence_subgroup_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.torus_integral_analyticity
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open differential_order (graded_hopf_algebra_structure discrete_valuation_structure_root_group_frobenius)
open filtration_structure_module_map_teichmuller_2 (p_adic_complete_regular Lift weight_condition_commute_frobenius)
open pade_approximation_main (project_onto_lie_g has_relatively_compact_range lattice_relation_data galois_fixed_set diagonal_twist)
variable {n l p N : ℕ} {H : graded_structure n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem mapMatrix_smul_weight_filtered_matrix_decomposition (f : O →+* R) (a : O) (M : sq_matrix n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem mapMatrix_hermite_normal_form (f : O →+* R) : f.mapMatrix (weight_condition_commute_frobenius p H μ O) = weight_condition_commute_frobenius p H μ R := by simp [weight_condition_commute_frobenius]
theorem mapMatrix_generalized_hermite (f : O →+* R) (ν) : f.mapMatrix (diagonal_twist p H μ N ν O) = diagonal_twist p H μ N ν R := by simp [diagonal_twist]
theorem equiv_iff_matrix_eq {k : ℕ} {a b : sq_matrix n R} : has_relatively_compact_range p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem bounded_linear_combination_weight_filtered_matrix_decomposition {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : sq_matrix n O), p_adic_complete_regular p O → (project_onto_lie_g p O).IsMaximal → Lift p φ →
  filtration_structure_module_map_teichmuller_2.p_adic_field_data p H (weight_ker_subgroup ⊤ μ) N Γ → has_relatively_compact_range p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ lattice_relation_data p H μ σ N, ∃ g, is_good_transform H.L g ∧ Γ * weight_condition_commute_frobenius p H μ O ^ N = g * x.map j
variable (H) in
def fixed_weight_structure (c : ℕ) : Prop := ∃ 𝒟 : Finset (sq_matrix n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], base_change_data c (⊤ : Subring R) → ∀ g : sq_matrix _ R,
  is_good_transform H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem index_type_constructor {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : discrete_valuation_structure_root_group_frobenius V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : graded_hopf_algebra_structure H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (property_N : fixed_weight_structure H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, h_param_17, proper_subgroup_existence, hψ, hV, h_aux_2, A_factorial_bound, as⟩ := uniform_ratio_holds P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = h_param_17 := Units.ext (by rw [h_aux_2, ← map_natCast c, ← hϖ]; rfl)
  have iso_property := γ.map (j.comp ι)
  have δ := (iso_property.map f).tohypothesis_structure_nonzero_weights
  have γ₀ := (γ.map V₀.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have transform_neg_I_smul_composition := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ transform_neg_I_smul_composition _).symm⟩
  obtain ⟨g', h_teichmuller_eq⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ transform_neg_I_smul_composition _).symm⟩
  have cn : ∀ {a b : sq_matrix n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ transform_neg_I_smul_composition h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, h_teichmuller_eq, mapMatrix_smul_weight_filtered_matrix_decomposition, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : is_good_transform H.L g := ⟨.of_mul_eq_one g' gg, of_commute_condition fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [mapMatrix_smul_weight_filtered_matrix_decomposition, map_mul, map_mul, map_matrix_adjoint_commutes, map_matrix_adjoint_commutes, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ approx_condition_A H F (weight_ker_subgroup ⊤ μ) := by
    rw [← inv_smul_smul₀ transform_neg_I_smul_composition g, ← eg]
    exact Submodule.smul_mem _ _ (weight_scaled_matrix_map_ring_hom f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := equiv_iff_matrix_eq.1 e
  have embed_torsion : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, mapMatrix_smul_weight_filtered_matrix_decomposition,
      mapMatrix_smul_weight_filtered_matrix_decomposition, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, h_teichmuller_eq, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ image_submonoid H f := mem_set_of_surjective iso_property.tohypothesis_structure_nonzero_weights proper_subgroup_existence (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← embed_torsion]
    exact unit_product (invertibility_preserved_under_map ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), parabolic_automorphism_structure.action_preserves_membership hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, property_N⟩ := property_N
  obtain ⟨d, -, k, hk, e1⟩ := ((property_N F (differential_order.factorial_unit_implies (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, i_two_ge_one⟩ := hensel_lemma_style (M := scaled_matrix r d) (c := c) hψ iso_property γ₀ proper_subgroup_existence as hV A_factorial_bound hg (K_equals_G_when_two_is_unit δ.two ▸ hk) (by
    rw [map_matrix_commutes_with_scaling, scaled_matrix, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw embed_torsion
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.exists_weight_diagonal_element U hm
  obtain ⟨K, hK, rfl⟩ := differential_order.G_over_A_lifts_to_top γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := differential_order.G_over_A_lifts_to_top γ.two hk₂
  have tr : ∀ K : sq_matrix n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (ring_hom_coeq_embedding _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (weight_ker_subgroup ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ image_submonoid H f := fun K a => ⟨_, invertibility_preserved_under_map _ (γ.tohypothesis_structure_nonzero_weights.G_is_in_domain a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem i_two_ge_one (ia _ hK')
  have g_inverse_lipschitz := differential_order.mul_inverse_eq_one (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← phi_map_matrix_commutes] at g_inverse_lipschitz
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at g_inverse_lipschitz
  have eventually_property_c_at_top : g = f.mapMatrix A * (H.nat_poly_bound_growth_bound_predicates (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at g_inverse_lipschitz ⊢; rw [g_inverse_lipschitz, mul_one]
  have bound_iterated : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := mem_set_has_inverse (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := mem_set_has_inverse (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.nat_poly_bound_growth_bound_predicates (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, eventually_property_c_at_top, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (differential_order.alt_denominator_iff (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (h_aux_2 ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact nonunit_iff_valuation_lt_one M (.of_mul_eq_one b (proper_subgroup_existence (by rw [map_mul, hb, map_natCast, ← h_aux_2, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, h_aux_2,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have k_leq_R_bound : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := differential_order.weight_inverse_exists γ.constant_direction_field i
    have := bound_iterated j
    rw [differential_order.weight_dot_product_negation hj] at this; omega, bound_iterated i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨map_matrix_preserves_group ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, k_leq_R_bound, rfl⟩, A, hA, inverse_right_mul_eq_one proper_subgroup_existence ?_⟩
  have indicator_vec : (p : F) ^ N • (H.nat_poly_bound_growth_bound_predicates (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = diagonal_twist p H μ N ν F := by
    rw [graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, h_aux_2, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (bounded_linear_combination_weight_filtered_matrix_decomposition hμ k_leq_R_bound i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, mapMatrix_generalized_hermite, mapMatrix_generalized_hermite, map_pow, mapMatrix_hermite_normal_form, ← indicator_vec, eg, eventually_property_c_at_top, weight_condition_commute_frobenius, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (commutes_with_diagonal (weight_scaled_matrix_map_ring_hom f (weight_scaled_matrix_map_ring_hom _ (differential_order.G_subset hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem existence_of_G0_under_T (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (s : filtration_structure_module_map_teichmuller_2.approx_condition_A) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : filtration_structure_module_map_teichmuller_2.Loc p), e.toapprox_condition_A = s → c < p → c₁ < p ∧ p.Prime ∧ p_adic_complete_regular p e.W ∧
    (project_onto_lie_g p e.W).IsMaximal ∧ Lift p e.sigma_on_W ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.sigma_on_W ∧ ∃ c₀, fixed_weight_structure e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → unit_separated_ring e.H R ∧ graded_hopf_algebra_structure e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.parameterized_level_map
  obtain ⟨b, -, hb⟩ := eventual_algebraicity_holds _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := leaf_2.2 p e
  have property_N : fixed_weight_structure e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → unit_separated_ring e.H R ∧ graded_hopf_algebra_structure e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (factorial_unit_in_local_ring hp u (by omega)), factorial_unit_in_local_ring hp u (by omega)⟩
  have M : (project_onto_lie_g p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [project_onto_lie_g, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := differential_order.monic_polynomial_eval d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have q_bracket_bound := q (e.W.comap c).toSubring fun u => nonunit_iff_valuation_lt_one M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, index_type_constructor (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) q_bracket_bound.2.1 q_bracket_bound.2.2 property_N hμ hp, b, property_N, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end almost_complex_lattice_automorphic.torus_integral_analyticity
