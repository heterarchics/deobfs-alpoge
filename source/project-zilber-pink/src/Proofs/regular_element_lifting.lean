import Proofs.etale_lifting_quotient
import Proofs.property_transfer_ring_hom
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic MvPowerSeries
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : graded_structure n l} {μ ν : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {g u x : sq_matrix n A}
theorem right_cancel_invertible_matrix (r : IsRegular (p : A)) (h : p_adic_field_data p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  regular_scalar_cancellation (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem regular_element_power_surjectivity (r : IsRegular (p : A)) (h : p_adic_field_data p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  regular_scalar_cancellation (regular_det_of_regular_p r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem regular_element_membership (r : IsRegular (p : A)) (h : p_adic_field_data p H Λ N x) (k : p_adic_field_data p H Λ N (g * x)) : L.parabolic_automorphism_structure H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine regular_scalar_cancellation (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc] using right_cancel_invertible_matrix r h this
theorem conj (P : p_adic_complete_regular p A) (h : p_adic_field_data p H ⊤ (2 * N) x) (a : is_good_transform H.L u) (c : has_relatively_compact_range p (4 * N + 1) u 1) : ∃ g, is_good_transform H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := regular_element_power_surjectivity P.1 h
  choose v boolean_component_weight using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext boolean_component_weight)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_isUnit_mod_p_pow P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), regular_element_membership P.1 h (k ▸ additive_weight_support_and_adic_conditions h (zero_case_weight_support_and_adic_conditions (property_z_monotone_in_R a)))⟩, k⟩
theorem update_differentiable (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : p_adic_field_data p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine diag_weight_shift (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem combined_weight_relation (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : p_adic_field_data p H ⊤ (2 * N) (diagonal_twist p H μ N ν A) :=
  update_differentiable (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem group_membership_implies_property (h : g ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) ⊤) : strict_weight_vanishing H μ g :=
  (sup_le (c := (⟨⟨{g | strict_weight_vanishing H μ g}, relation_mul_limit_integral_valuation⟩, modulus_exponent_shifted.one_satisfies_congruence⟩ : Submonoid (sq_matrix n A))) (fun _ t => (torsion_element_is_diagonal t).elim fun d e => e ▸ diagonal_satisfies_relation d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : strict_weight_vanishing H μ (ad H.L A (Pi.single i 1)) := iff_nonneg.2 (vector_weight_support.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [algebraic_group_decomposition.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, relation_mul_limit_integral_valuation f f j k q, modulus_exponent_shifted.one_satisfies_congruence j k q, smul_zero, add_zero]))) h
end
def composite_property_definition : Prop := universal_property_over_primes fun {p} e _ => (∀ g ∈ algebraic_group_decomposition.G e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) (⊤ : Subring e.W), is_good_transform e.H.L g) ∧
  (∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, ∃ g' ∈ galois_fixed_set e.H e.μ e.sigma_on_W, g * g' = 1) ∧ ∀ N, ∀ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, p_adic_field_data p e.H ⊤ (2 * N) x ∧ strict_weight_vanishing e.H e.μ x
theorem composite_property_holds_etale_adic_lifting (w : loc_global_hypotheses) (rel : algebraic_group_decomposition.definable_lattice_transfer) : composite_property_definition := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (isUnit_of_isUnit_mod_p_pow (option_degree_weight w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨additive_weight_support_and_adic_conditions (combined_weight_relation (dot_product_bounded_by_one e.toapprox_condition_A) q) (zero_case_weight_support_and_adic_conditions (property_z_monotone_in_R (r g m.1).1)), relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (group_membership_implies_property m.1)⟩⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {α β : sq_matrix D.n ℚ} {d k M N : ℕ}
theorem rat_matrix_integer_lift {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : primes_neq_p p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, dvd_map⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (hasDerivAt_product_scaled (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine norm_le_one_denominator_coprime (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ dvd_map
  · exact dvd_map.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (nat_le_pow_T _ _) (norm_nonneg _) (u _)
theorem coprime_power_reduction (c : d.Coprime p) (h : multiplier_structure D D (d * k) α) (u : semiconj_map p α ∈ unit_approximation_set D p M) : multiplier_structure D D k α := by
  have v := integral_iff_unit_everywhere.1 u.2.2
  rw [det_inv_eq_inv_det h] at v
  obtain ⟨a, b, c1, c2, abs_le_one_cases, main_result_step_three⟩ := iff_integral_extension_automorphism.1 h
  exact iff_integral_extension_automorphism.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, den_one_iff_int_mul.1 fun i j => rat_matrix_integer_lift c (den_one_iff_int_mul.2 abs_le_one_cases i j) fun q => modular_set_implies_condition u i j,
    den_one_iff_int_mul.1 fun i j => rat_matrix_integer_lift c (den_one_iff_int_mul.2 main_result_step_three i j) fun q => v q i j⟩
theorem zmod_char_group_homomorphism (D : data_bundle_almost_complex_lattice_automorphic) (L j : ℕ) : ∃ κ : sq_matrix D.n (ZMod L) → sq_matrix D.n (contraction_like_map p), (∀ i, κ i ∈ unit_approximation_set D p 3) ∧
    ∀ α, multiplier_structure D D (p ^ j) α → semiconj_map p α ∈ unit_approximation_set D p 3 → ∃ i, p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) (κ i) := by
  have : ∀ i : sq_matrix D.n (ZMod L), ∃ κ ∈ unit_approximation_set D p 3, ∀ α B, frobenius_lift_framework.map_int_to_rat B = ((p ^ j : ℕ) : ℚ) • α → semiconj_map p α ∈ unit_approximation_set D p 3 → B.map Int.cast = i →
      p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) κ := fun i => by
    by_cases h : ∃ α B, frobenius_lift_framework.map_int_to_rat B = ((p ^ j : ℕ) : ℚ) • α ∧ semiconj_map p α ∈ unit_approximation_set D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h
      refine ⟨_, k_leq_R_bound, fun α B a1 _ a3 => equiv_of_eqv hasDerivAt_product_scaled ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (card_le_two_pow_T.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← bound_iterated]
      exact Matrix.ext fun r s => by simpa [frobenius_lift_framework.map_int_to_rat] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, one_in_modular_set, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (iff_integral_extension_automorphism.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def lifting_condition_etale_adic_lifting {L : ℕ} {a : partition_data e L} (N : ℕ) (a' : partition_data e L) (κ : sq_matrix D.n (contraction_like_map p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : arithmetic_galois_representation_data e) : Prop :=
  ∃ α y, weight_lattice_closure e N α y ∧ principal_element_conditions e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def h_main_conjunction : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {L _ U _} I => U.data_structure_height_bounds_and_theta_series_approximation → ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ unit_approximation_set D p 3, U.is_clearable_by_scaling {z | ∃ x' g, is_good_transform e.H.L g ∧ lifting_condition_etale_adic_lifting N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem submatrix_is_type_A (w : loc_global_hypotheses) (lifting_with_ring_hom : composite_property_definition) (scaling_factor_existence : group_assignment_family) (pair_relation_preserves_integrality : surjectivity_condition_on_U) (to_onnf_abbrev : ring_structure_axiom) : h_main_conjunction := Q_from_P_via_transfer (toE lifting_with_ring_hom) <| Q_from_P_via_transfer scaling_factor_existence <| Q_from_P_via_transfer pair_relation_preserves_integrality <| Q_from_P_via_transfer to_onnf_abbrev <|
    Q_holds_for_large_primes fun D C p _ e _ h3 _ to_onnf_abbrev _ pair_relation_preserves_integrality _ ⟨E₀, scaling_factor_existence⟩ _ lifting_with_ring_hom N M c a m U φ I l nb good_dim _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := lifting_with_ring_hom.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, l_fixes_vector_c⟩ := e.full_system_cond.fin M c
  obtain ⟨κ, matrix_right_inverse, matrix_left_inverse⟩ := zmod_char_group_homomorphism (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (adic_cover_finite_subcover good_dim (pair_relation_preserves_integrality _ E₀ scaling_factor_existence M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × sq_matrix D.n (ZMod (3 * M)) => {z | ∃ x' g, is_good_transform e.H.L g ∧
    lifting_condition_etale_adic_lifting N i.1.1 (κ i.2) (z.comp I.x) x' (g * (diagonal_twist p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, matrix_right_inverse i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, eventually_property_c_at_top, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := scaling_factor_existence
  obtain ⟨τ, s, hs, ⟨h, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩, v⟩ := f.ty2 N ν hν
  have k := mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 one_le_two_pow_nat (power_preserves_relation f.del.1 f.del.2 N).1) (inv_integral_extension_automorphism hb)
  obtain ⟨d', β', h_cont_diff_4, hb', preserves_mem⟩ := (to_onnf_abbrev.2.2.1 _ (alpha_construction_in_target_set k)).2
  rw [det_inv_eq_inv_det hb', ← map_preserves_multiplication_p_adic_valuation_galois_2] at preserves_mem
  replace hb' := inv_integral_extension_automorphism hb'
  generalize β'⁻¹ = β' at hb' preserves_mem
  have n0_mul_pow_three_le_no : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, left_inv_2 hb, mul_one]
  have ha : multiplier_structure D D (p ^ (2 * N)) _ := coprime_power_reduction (h_cont_diff_4.mul_left cd) (by convert mul_integral_extension_automorphism_3 hb' k using 1; ring) preserves_mem
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at n0_mul_pow_three_le_no ha preserves_mem
  obtain ⟨a', m', index_map_2, E', u'⟩ := l_fixes_vector_c _ (e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ ha (convergence_from u))
  obtain ⟨i, hi⟩ := matrix_left_inverse α ha preserves_mem
  obtain ⟨x, ε₀, -, e2, -, g_inverse_lipschitz, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (inclusion_map_injective_pade_approximation_main e.toLoc)) (matrix_congruence_left_cancellation u (show matrix_to_complex e ε₀ * E = matrix_to_complex e ε * E by
    simpa only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one] using congrArg (fun x : symplectic_change_of_basis e => x * le_pow_base_bound β⁻¹) (g_inverse_lipschitz.trans eventually_property_c_at_top.symm)))
  obtain ⟨x', ε', rfl, f2, -, bracket_mul_vec_commute_phi, -⟩ := r M c a' (f1 m') β' index_map_2 E' ⟨d', h_cont_diff_4, hb'⟩ (invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no ▸ u')
  have b := bounded_mul_F (property_z_monotone_in_R (lifting_with_ring_hom.1 _ m₀.1)) (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R I.fr.1.1) z)
  obtain ⟨g, g2, eta2_over_eta3_cubed⟩ := conj (option_degree_weight w _).2.1 (combined_weight_relation (dot_product_bounded_by_one e.toapprox_condition_A) hν) (bounded_mul_F (property_z_monotone_in_R e2) (action_inverse_id b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (bounded_det_F b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact p_adic_quotient_completion.matrix_mul_subring (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (bounded_mul_F (action_inverse_id (property_z_monotone_in_R f2)) (bounded_mul_F (property_z_monotone_in_R (lifting_with_ring_hom.1 s (Submonoid.mem_sup_left hs.1))) (property_z_monotone_in_R g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_cont_diff_4, mul_one β ▸ mul_integral_extension_automorphism_3 hb (norm_one_is_unit hb'.1), one_mul β' ▸ mul_integral_extension_automorphism_3 (norm_one_is_unit hb.1) hb', rfl, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (diagonal_twist p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * diagonal_twist p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (bounded_det_F b), mul_assoc s, ← mul_assoc (diagonal_twist _ _ _ _ _ _), ← eta2_over_eta3_cubed]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := torsion_element_is_diagonal ht
  obtain ⟨s, rfl⟩ := torsion_element_is_diagonal hs.1
  have cm : diagonal t * matrix_to_complex e (diagonal s * diagonal_twist p e.H e.μ N ν e.W) = matrix_to_complex e (diagonal s * diagonal_twist p e.H e.μ N ν e.W) * diagonal t := by
    rw [diagonal_twist, diagonal_mul_diagonal, show matrix_to_complex e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : matrix_to_complex e ε'⁻¹ * matrix_to_complex e ε' = 1 := by
    rw [← transform_mul_action, nonsing_inv_mul _ (is_unit_det_of_is_unit f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = matrix_to_complex e _ * E
  rw [← mul_one α, ← right_inv_2 hb, ← mul_assoc, n0_mul_pow_three_le_no, ← Matrix.one_mul E', ← i, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), bracket_mul_vec_commute_phi, Matrix.mul_assoc _ (matrix_to_complex e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, transform_mul_action _ F, ← Matrix.mul_assoc _ _ (matrix_to_complex e F), cm, Matrix.mul_assoc _ _ (matrix_to_complex e F), ← eventually_property_c_at_top, transform_mul_action ε'⁻¹, transform_mul_action _ ε₀]
  simp only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one]

end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
