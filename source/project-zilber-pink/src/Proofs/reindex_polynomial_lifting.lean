import Proofs.adic_etale_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.N
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A
open data_bundle_almost_complex_lattice_automorphic hiding mk
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : presentation_data_pade_approximation_main p W m} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {g g' G G' : sq_matrix n A}
theorem finite_cover_nonvanishing {ι : Type} [Fintype ι] (d : U.data_structure_height_bounds_and_theta_series_approximation) {𝒪 : ι → Set (U.S →+* W)} (h : U.is_clearable_by_scaling {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.is_clearable_by_scaling (𝒪 i) := by
  by_contra! k
  simp only [presentation_data_pade_approximation_main.is_clearable_by_scaling, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def replace_form (U : presentation_data_pade_approximation_main p W m) {τ : Fin m → U.S} (h : induces_etale_map_mod_p p (eval₂Hom U.j τ)) : presentation_data_pade_approximation_main p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem has_sum_mul_pair (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : restricted_submatrix_determinant H μ (g * g') = restricted_submatrix_determinant H μ g * restricted_submatrix_determinant H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem isunit_equiv_across_lifts (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : index_type_third_coproduct p H μ ⊤ G) (f : strict_weight_vanishing H μ g) (u : IsUnit g.det) (f' : strict_weight_vanishing H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (restricted_submatrix_determinant H μ G) ↔ IsUnit (restricted_submatrix_determinant H μ G') := by
  have k : ∀ {g g' : sq_matrix _ A}, strict_weight_vanishing H μ g' → restricted_submatrix_determinant H μ (g * g') = _ := fun f =>
    has_sum_mul_pair fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : sq_matrix _ A}, strict_weight_vanishing H μ g → IsUnit g.det → IsUnit (restricted_submatrix_determinant H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, restricted_submatrix_determinant, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (has_sum_mul_pair fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [weight_condition_commute_frobenius, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : partition_data e L} {b b' : partition_data e L'} {c : partition_data e L''}
  {α α' β β' : sq_matrix D.n ℚ} {U : p_ring e} {A : Type} [CommRing A] {y y' y'' : vec_2 D.n ℝ} {k k' : sq_matrix D.n (contraction_like_map p)} {E E' : symplectic_change_of_basis e}
  {ξ : a.R →+* e.w.V} {index_map_2 : a'.R →+* e.w.V} {Γ : sq_matrix e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} 
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem trans_compatibility_relation {x : a.R →+* A} {x' x'' s t} (h : filtration_structure_filtration_weight_decomposition a b x x' s) (k : filtration_structure_filtration_weight_decomposition b c x' x'' t) : filtration_structure_filtration_weight_decomposition a c x x'' (t * s) :=
  fun φ φ' d => almost_complex_lattice_automorphic.weight_decomposition_data.flat_mul_right (h φ (.id _) d) (k _ φ' d)
theorem symm_compatibility_relation {x : a.R →+* A} {x'} (h : filtration_structure_filtration_weight_decomposition a b x x' (g.1.map x)) : filtration_structure_filtration_weight_decomposition b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.unit_mul_inv_left (g := g) x) ▸ hensel_lift_symmetry (.of_mul_eq_one _ (X.unit_mul_inv_right x)) (h φ' φ d)
theorem hint (h : multiplier_structure D D (p ^ j) α) (q) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α) := (det_is_unit_in_completion h).mono (by rw [Nat.cast_pow, norm_pow, p_is_nonunit hasDerivAt_product_scaled, one_pow, inv_one])
variable (D j) in
theorem zmod_char_group_homomorphism [NeZero L] : ∃ k : sq_matrix D.n (ZMod L) → sq_matrix D.n (contraction_like_map p), ∀ α, multiplier_structure D D (p ^ j) α → ∃ s, p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) (k s) :=
  ⟨fun s => semiconj_map p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, equiv_of_eqv hasDerivAt_product_scaled ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [frobenius_lift_framework.map_int_to_rat, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem conjugate_solution_transfer (c : d.Coprime p) (h : multiplier_structure D D d β) (h' : multiplier_structure D D d β') : weight_lattice_closure e N α y → weight_lattice_closure e N (β' * α * β⁻¹) (transpose_2 β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent, h_aux_result_5⟩ => ⟨_, _, _, τ, w, c.mul_left r1, mul_integral_extension_automorphism_3 h r2, mul_integral_extension_automorphism_3 h' minimum_exponential_sum_implies_zero_derivative,
    by rw [fin24_to_fin4_integer_table, hom_composition_action], etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent, by rw [mul_assoc, ← mul_assoc β⁻¹, left_inv_2 h, one_mul, mul_assoc, h_aux_result_5, mul_assoc]⟩
theorem exists_beta_compatibility (t : principal_element_conditions e N a a' k α y ξ index_map_2 Γ) (u : a.is_pull_family ξ y' E) (u' : a'.is_pull_family index_map_2 y'' E') :
    ∃ β, y'' = transpose_2 β y' ∧ principal_element_conditions e N a a' k β y' ξ index_map_2 Γ ∧ (weight_lattice_closure e N α y → weight_lattice_closure e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.equiv_under_restriction v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.equiv_under_restriction v').1 u'
  have s : transpose_2 (int_vec_to_rat γ') (transpose_2 α y) = transpose_2 (int_vec_to_rat γ' * α * (int_vec_to_rat γ)⁻¹) (transpose_2 (int_vec_to_rat γ) y) := by rw [hom_composition_action, X.inv_apply_apply_eq_id (unit_for m), hom_composition_action]
  refine ⟨_, s, ⟨by simpa using mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 (unit_for m') h) (inv_integral_extension_automorphism (unit_for m)), relation_M_transitive ?_ cg, E, E', u, s ▸ u', ?_⟩,
    conjugate_solution_transfer (Nat.coprime_one_left p) (unit_for m) (unit_for m')⟩
  · have := rel_mul_right (fun q => (hint (p := p) h q).hasDeriv_mul_eventuallyEq (base_element_satisfies_condition γ⁻¹)) (embed_det_is_unit m' hasDerivAt_product_scaled)
    rw [one_mul] at this
    have := relation_M_transitive this (rel_mul_left (hint h) (embed_det_is_unit (inv_mem m) hasDerivAt_product_scaled))
    rwa [mul_one, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← is_unit_inverse, ← mul_assoc] at this
  · refine X.right_cancel_mul_unit (unit_for m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, mul_assoc,
      left_inv_2 (unit_for m), mul_one]
variable (κ : X.hensel_lift_structure e) (m_divisible_by_three : 3 ∣ L)
include κ m_divisible_by_three
theorem alpha_injectivity (implies_E : almost_complex_lattice_automorphic.E.is_constructible_curve D) (t : principal_element_conditions e N a a' k α y ξ index_map_2 Γ) (t' : principal_element_conditions e N a a' k' α' y ξ index_map_2 Γ) (s : transpose_2 α y = transpose_2 α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.uniqueness_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three u v
  obtain rfl := X.uniqueness_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (hasDerivAt_product_scaled (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (implies_E (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (unit_conjugate (int_to_rat_coe fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, unit_conjugate, int_to_rat_coe, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.map_ad_map Complex.ofRealHom y ▸ congrFun this i))
theorem compose_over_data (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.is_pull_family ξ y E) (u' : a'.is_pull_family index_map_2 (transpose_2 α y) E')
    (t : principal_element_conditions e N b b' k α y (ξ.comp η) (index_map_2.comp η') Γ) (cg : p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map index_map_2 * (Γ * g.1.map ξ)) :
    principal_element_conditions e N a a' k' α y ξ index_map_2 Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.uniqueness_sieve_and_relation_foundation κ.p_gt_three l (X.over_trivial_alpha κ.p_gt_three m_divisible_by_three o u) v
  obtain rfl := X.uniqueness_sieve_and_relation_foundation κ.p_gt_three l (X.over_trivial_alpha κ.p_gt_three m_divisible_by_three o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.unit_mul_inv_left, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem transfer_over_coprime (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : multiplier_structure D D d β) (h' : multiplier_structure D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : multiplier_structure D D (p ^ j) α) (r' : multiplier_structure D D (p ^ j) (β' * α * β⁻¹)) (u : principal_element_conditions e N a a' k α' y ξ index_map_2 Γ) (cg : p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) k) {Γ'}
    (s : Γ' = g'.1.map index_map_2 * (Γ * g⁻¹.1.map ξ)) :
    principal_element_conditions e N b b' (semiconj_map p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (transpose_2 β y) (ξ.comp η) (index_map_2.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.pullback_existence_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three o w
  obtain ⟨F', z', s'⟩ := X.pullback_existence_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three o' w'
  have cg := relation_M_transitive cg' (relation_M_symmetric cg)
  have inv_apply_2 : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (right_inv_2 h), mul_assoc]
  have c1 := X.divisor_index_coprime_equiv l h h' cg
  have c2 := X.divisor_index_coprime_equiv l h' h (equiv_iff_valuation.2 fun q => difference_of_units_is_unit (equiv_iff_valuation.1 cg q) (norm_nonneg _) (inv_det_mul_det_eq_one k) (det_mul_inv_eq_one r)
    (hint (inv_integral_extension_automorphism k) q) (hint (inv_integral_extension_automorphism r) q))
  simp only [← map_preserves_multiplication_p_adic_valuation_galois_2] at c1
  simp only [← map_preserves_multiplication_p_adic_valuation_galois_2, inv_apply_2] at c2
  refine ⟨X.p_power_coprime_condition (mul_right_comm d _ d ▸ mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 h' k) (inv_integral_extension_automorphism h)) (c.mul_left c) (fun q => (equiv_iff_valuation.1 c1 q).integral_of_close_and_integral (nat_le_pow_T q _)
    (hint r' q)) fun q => (equiv_iff_valuation.1 c2 q).integral_of_close_and_integral (nat_le_pow_T q _) (hint (inv_integral_extension_automorphism r') q), c1, F, F', z, ?_, X.right_cancel_mul_unit h ?_⟩
  · rwa [hom_composition_action, X.inv_apply_apply_eq_id h, hom_composition_action]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map index_map_2), mul_assoc Γ, X.unit_mul_inv_left, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, mul_assoc, left_inv_2 h, mul_one]
omit m_divisible_by_three
variable (ha : a ∈ e.𝒜 L)
include ha
theorem factor_through_extension (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (g_inverse_lipschitz : p_henselian_dual_basis) (good_dim : U.data_structure_height_bounds_and_theta_series_approximation) {x : a.R →+* U.S} {w} (s : w ∈ U.poly_degree_bound_structure) (o : a.is_pull_family ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.is_pull_family (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := ring_hom_agreement_on_vanishing_elements (option_degree_weight κ.leaf_2 _) e1 e2 g_inverse_lipschitz U
  obtain ⟨i, (u : ε i = 1)⟩ := one_point_case_split_teichmuller_lift_aggregation h.1 (prime_adic_hausdorff_no_idempotents U.pad.2.toIsHausdorff good_dim) (.id _)
  exact transfer_of_approximation_property ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (main_result s).symm) o
theorem map_commutes_phi (P : p_adic_complete_regular p A) {ψ φ x G} (l : Lift p ψ) (l' : matrix_degree_bounded.Lift a φ) (h : lift_compatibility_condition e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.implies_group_congruence_and_maximal_ideal_2 ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : sq_matrix _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (computable_pred_nat_le_computable_function_closure_5 z (I := ⊥) o ((κ.implies_conditions ha (κ.prime_span_is_prime P) t.1 (X.good_matrix_ideal_congruence t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem unit_equivalence_across_eta (c : d.Coprime p) (h : multiplier_structure D D d β) (x : a.R →+* U.S) {φ φ'} (l : matrix_degree_bounded.Lift a φ) (l' : matrix_degree_bounded.Lift b φ') :
    IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : p_adic_complete_regular p a.R := ⟨a.list_to_fin_function, a.exists_compl_x⟩
  have k : ∀ G : sq_matrix _ U.S, IsUnit (restricted_submatrix_determinant e.H e.μ G) ↔ IsUnit (restricted_submatrix_determinant e.H e.μ (G.map (mk (project_onto_lie_g p U.S)))) := fun G => by
    rw [map_commutes_with_special_element]; exact ⟨(·.map _), is_unit_mod_p_adic (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.exists_for_ring_hom ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.exists_for_ring_hom hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (project_onto_lie_g p U.S)).comp x)) (κ.via_composition ha P l hb c h o u u')
  simp only [Matrix.map_mul, map_commutes_phi κ ha P l l u zeta_eval_pair, map_commutes_phi κ hb P l l' u' zeta_eval_pair] at t
  obtain ⟨s, as, v⟩ := (modulus_exponent_shifted.lift_trivial_congruence e ha l).wn
  rw [k, k]
  exact isunit_equiv_across_lifts (dot_product_bounded_by_one e.toapprox_condition_A) zeta_eval_pair ⟨_, map_weight_support_and_adic_conditions_3 as ((mk _).comp x), (congrArg (·.map ((mk (project_onto_lie_g p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [map_weight_support_and_adic_conditions_4]))⟩ (quotient_ker_map_first (X.over_implies_mu_bound o) ((mk _).comp x)) (bounded_det_F (map_weight_support_and_adic_conditions_3 (X.over_implies_top_bound o) _))
    (quotient_ker_map_first (X.over_implies_mu_bound o) (((mk _).comp x).comp φ)) (bounded_det_F (map_weight_support_and_adic_conditions_3 (X.over_implies_top_bound o) _)) t
theorem ext (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : p_ring e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), parabolic_automorphism_structure U T π ∧ T.data_structure_height_bounds_and_theta_series_approximation ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := option_degree_weight κ.leaf_2 e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := quarter_min p _ _ U.S η w.1 ⟨a.list_to_fin_function, a.exists_compl_x⟩ (prime_eta_induces_etale_map κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, good_dim, rfl⟩ := swap_sum_components (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, good_dim, congrArg π.comp k, rfl, rfl⟩
theorem canonical_compatibility (x : a.R →+* U.S) : filtration_structure_filtration_weight_decomposition a b x (x.comp η) (g.1.map x) :=
  (modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha).elim fun _ l => under_ring_homomorphism (modulus_exponent_shifted.lift_trivial_congruence e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (g_inverse_lipschitz : p_henselian_dual_basis) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : sq_matrix e.s.N U.S}
omit κ ha hb in
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds (z : U.S →+* A) (s : sq_matrix _ a'.R) (u : sq_matrix e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' g_inverse_lipschitz m_divisible_by_three
theorem main_lifting_existence_adic_topology_tale_lifting [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (good_dim : U.data_structure_height_bounds_and_theta_series_approximation) (fa : pair_nb_condition b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.is_pull_family (z.comp x) y E) ∧ ∃ y E, a'.is_pull_family (z.comp x') y E) :
    ∃ τ, ∃ h : induces_etale_map_mod_p p (eval₂Hom U.j τ), ∃ k', pair_nb_condition a N a' k' (replace_form U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := zmod_char_group_homomorphism (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e hb
  obtain ⟨i, bounded_of_succ⟩ := finite_cover_nonvanishing good_dim (𝒪 := fun i => {z | ∃ α y, weight_lattice_closure e N α y ∧ principal_element_conditions e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.bounded_of_succ.mono fun z s ⟨α, y, galois_span, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (main_result s)
    obtain ⟨α, rfl, t, good_tuple_def⟩ := exists_beta_compatibility t (X.over_trivial_alpha κ.p_gt_three m_divisible_by_three o u) (X.over_trivial_alpha κ.p_gt_three m_divisible_by_three o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, good_tuple_def galois_span, compose_over_data κ m_divisible_by_three o o' l u u' t cg (factorial_power_bound_inductive_growth_and_conjugacy_bounds _ _ _)⟩)
  exact ⟨_, eval2_hom_prime_property κ ha ha X.over_refl_id g_inverse_lipschitz fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (unit_equivalence_across_eta κ ha hb o (Nat.coprime_one_left p) positive_d x l lb).2 (fa.nb.2 ψ lb)⟩, bounded_of_succ,
    trans_compatibility_relation (trans_compatibility_relation (canonical_compatibility κ ha hb o x) fa.fl) (symm_compatibility_relation (canonical_compatibility κ ha' hb' o' x'))⟩
theorem existence_of_lifted_over_data_with_compatibility (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : multiplier_structure D D d β) (h' : multiplier_structure D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : multiplier_structure D D (p ^ j) α) (r' : multiplier_structure D D (p ^ j) (β' * α * β⁻¹)) (fa : pair_nb_condition a N a' k U x x' G) (cg : p_adic_approximation_p_adic_valuation_galois_2 L (semiconj_map p α) k) :
    ∃ τ, ∃ h : induces_etale_map_mod_p p (eval₂Hom U.j τ), pair_nb_condition b N b' (semiconj_map p (β' * α * β⁻¹)) (replace_form U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e ha
  refine ⟨_, eval2_hom_prime_property κ ha hb o g_inverse_lipschitz fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (unit_equivalence_across_eta κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.bounded_of_succ.mono fun z _ ⟨_, _, galois_span, u⟩ => ⟨_, _, conjugate_solution_transfer c h h' galois_span, transfer_over_coprime κ m_divisible_by_three c l h h' o o' r r' u cg (factorial_power_bound_inductive_growth_and_conjugacy_bounds _ _ _)⟩,
    trans_compatibility_relation (trans_compatibility_relation (symm_compatibility_relation (canonical_compatibility κ ha hb o x)) fa.fl) (canonical_compatibility κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.pullback_existence_sieve_and_relation_foundation κ.p_gt_three m_divisible_by_three o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' g_inverse_lipschitz m_divisible_by_three

theorem trace_divisibility_bound (leaf_2 : loc_global_hypotheses) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (g_inverse_lipschitz : p_henselian_dual_basis) (approximation_main_estimate : auxiliary_field_reduction) (adic_lifting_extension_main_conclusion : adic_lifting_and_extension_condition) : step_two_vanishing_transfer :=
  (((main_structure_holds leaf_2).tower_le_prod (Q := fun {D _ _ _} _ => almost_complex_lattice_automorphic.E.is_constructible_curve D) (Q_holds_for_large_primes fun D _ _ _ e s _ => (approximation_main_estimate D _ s e.tower_one_lower_bound).1)).tower_le_prod adic_lifting_extension_main_conclusion).mono
    fun {D _ p _} e ⟨⟨κ, implies_E⟩, adic_lifting_extension_main_conclusion⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_cont_diff_4, h'⟩ r r'
      M countable_mv_polynomial a ha a' ha' ξ index_map_2 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ multiplier_structure D D d β ∧ multiplier_structure D D d β' :=
    ⟨_, cd.mul_left h_cont_diff_4, X.relation_multiplicative_in_degree h h'.1, mul_comm d' d ▸ X.relation_multiplicative_in_degree h' h.1⟩
  obtain ⟨L, supported_by_K_only, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (countable_mv_polynomial.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← hom_composition_action, r, hom_composition_action] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, right_inv_2 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := block_to_move_alt κ (ξ := z.comp x) hb ha countable_mv_polynomial cd h supported_by_K_only l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := block_to_move_alt κ (ξ := z.comp x') hb' ha' countable_mv_polynomial cd h' supported_by_K_only l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, good_dim, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : p_ring e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      parabolic_automorphism_structure U T π ∧ T.data_structure_height_bounds_and_theta_series_approximation ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, matrix_right_inverse, rfl, rfl⟩ := ext κ m hb o quarter_min e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, good_dim, matrix_left_inverse, rfl, rfl⟩ := ext κ m' hb' o' quarter_min e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, good_dim, congrArg π.comp matrix_right_inverse.symm, matrix_left_inverse.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.poly_degree_bound_structure := (hm.pair_element w).symm.trans s
  have fa := (adic_lifting_extension_main_conclusion M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change principal_element_conditions e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have m_divisible_by_three := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.coprime_implies_positive_sieve_and_relation_foundation supported_by_K_only))
  obtain ⟨_, etale_and_subring, k, fa⟩ := main_lifting_existence_adic_topology_tale_lifting κ m_divisible_by_three m hb m' hb' g_inverse_lipschitz (dvd_mul_right _ _) o o' good_dim fa fun z j =>
    ⟨factor_through_extension κ m e1 e2 g_inverse_lipschitz good_dim s v z j, factor_through_extension κ m' e1 e2 g_inverse_lipschitz good_dim s v' z j⟩
  have t := compose_over_data κ m_divisible_by_three o o' (dvd_mul_right _ _) v v' t congruent_mod_N_refl (factorial_power_bound_inductive_growth_and_conjugacy_bounds (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (adic_lifting_extension_main_conclusion L supported_by_K_only c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (main_result s)
  obtain ⟨_, e', t', -⟩ := exists_beta_compatibility t' v v'
  obtain rfl := alpha_injectivity κ m_divisible_by_three implies_E t t' e'
  obtain ⟨_, _, fa⟩ := existence_of_lifted_over_data_with_compatibility κ m_divisible_by_three m ha m' ha' g_inverse_lipschitz cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, transfer_over_coprime κ m_divisible_by_three cd l' h h' q q' r r' t congruent_mod_N_refl (factorial_power_bound_inductive_growth_and_conjugacy_bounds (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end almost_complex_lattice_automorphic.pade_approximation_main.N
