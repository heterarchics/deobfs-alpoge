import Proofs.frobenius_lift_compatible
import Proofs.bounded_field_degree_2
import Proofs.level_three_lifting_property
import Proofs.weight_four_frobenius
import Proofs.inductive_relation_sieve
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : sq_matrix n A}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N : ℕ} {κ : sq_matrix D.n (contraction_like_map p)} {A B : Type} [CommRing A] [CommRing B]
variable (e) in
structure extended_lift_structure : Prop extends extended_solution_structure e where
  W : hensel_structure p e.H e.μ ⊤
  exists_compl_x : p_adic_completion_uniqueness
  hensel_lemma_holds : prop_at_level_sieve_and_relation_foundation (rfl : level_5_frobenius_lift_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e
  h_divisibility_9 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : sq_matrix _ B), p_adic_complete_regular p B → Lift p φ → prime_power_divisibility_property p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (restricted_submatrix_determinant e.H e.μ G) → IsUnit (restricted_submatrix_determinant e.H e.μ G') → ∃ Z, main_arithmetic_geometry_results e.H e.μ ⊤ Z ∧ strict_weight_vanishing e.H e.μ (ex e.H ((p : B) • Z) * exponent_q_P φ G Γ N)
  perturbed_matrix : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W) G₁ galois_group_eq Γ, frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ →
    is_good_embedding_p_adic_galois_framework p e.H e.μ ⊤ ψ G G' γ G₁ galois_group_eq Γ → Pair p e.H e.μ ⊤ ψ N G₁ galois_group_eq Γ
theorem construct_extended_lift_at_11 (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) extended_solution_structure) (W : weight_four_condition) (embed_to_r_vector : power_series_ring_properties) (cp : p_adic_completion_uniqueness) : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 11)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) extended_lift_structure := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (k.tower_le_prod (W.tower_le_prod (sieve_level_predicate.tower_le_prod (weight_four_implies_result W embed_to_r_vector) ((sieve_bound lifting_property_level_3).tower_le_prod (sieve_bound (opaque_theorem_12 embed_to_r_vector)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.w_is a).2.2 m ψ _ _ _ w b).1⟩)
namespace extended_lift_structure
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.good_prong_structure
variable (J : extended_lift_structure e)
include J
theorem good_prong_G_unique {b h G G'} (w : e.unit_congruence_pair ⊤ b h G) (w' : e.unit_congruence_pair ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.unit_inverse_in_group w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem relation_transfer_via_frobenius_lift (ok : main_inductive_structure_p_adic_valuation_galois_2 e) (c : L.Coprime p) {a a' : matrix_degree_bounded.refined_local_solution_data e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ unit_approximation_set D p 3) {j : e.W →+* A} {φ : A →+* A} (t : maximal_ideal_lift_condition e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : p_adic_complete_regular p B) (l : Lift p ψ) (s : truncation_cone_approximation p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (l_fixes_vector_c : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (restricted_submatrix_determinant e.H e.μ G)) (u' : IsUnit (restricted_submatrix_determinant e.H e.μ G')) (F : lift_approximation_property a ψ G x k)
    (F' : lift_approximation_property a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : frame_ring_homomorphism_structure a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * exponent_q_P ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    frame_ring_homomorphism_structure a a' N κ i x x' (k'⁻¹ * exponent_q_P ψ G Γ N * k) := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, G₁, b, c₁⟩ := characterization_of_G_property.1 F
  obtain ⟨k1', action_intertwines_real, galois_group_eq, b', c₁'⟩ := characterization_of_G_property.1 F'
  have E := J.h_mu_property P
  have q := E.pair_doubling_exponent pr
  obtain ⟨Z, z, f⟩ := J.h_divisibility_9 B ψ N G G' Γ P l (fun v d => s v (maximal_ideal_implies_frobenius_lift t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * exponent_q_P ψ G Γ N * k) P.1 (twisted_discriminant P) k1' action_intertwines_real z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det_F k1'), ← mul_assoc]; exact relation_mul_limit_integral_valuation f matrix_left_inverse)
  exact J.hensel_lemma_holds ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ galois_group_eq _ Y P l s bi f1 f2 l_fixes_vector_c b b'
    (is_unit_transfer_under_evaluation E.w P c₁ (J.implies_group_congruence_and_maximal_ideal_3 ha P l b) (bounded_det_F matrix_right_inverse) matrix_left_inverse u) ⟨⟨J.implies_group_congruence_and_maximal_ideal_3 ha P l b, J.implies_group_congruence_and_maximal_ideal_3 ha' P l b'⟩, conjugation_weight_support_and_adic_conditions (action_inverse_id k1') q.up matrix_right_inverse,
      sandwich_mul_distrib c₁ (sandwich_mul_distrib q.mapped_G_satisfies_condition (phi_galois_inverse c₁' (bounded_det_F k1')))⟩ y g h
theorem lift_solution_along_restriction {a : matrix_degree_bounded.refined_local_solution_data e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : PerfectoidData e.toLoc) {φ₂ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W} (w : frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W φ₂)
    {embed_single_coord : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W} (h1 : r.φ₁.comp embed_single_coord = embed_single_coord.comp φ₂) (h2 : constantCoeff.comp embed_single_coord = constantCoeff) {G f k}
    (wn : index_type_third_coproduct p e.H e.μ ⊤ G) (F : lift_approximation_property a r.φ₁ (G.map embed_single_coord) f k) : ∃ f₂ k₂, lift_approximation_property a φ₂ G f₂ k₂ ∧ embed_single_coord.comp f₂ = f ∧ k₂.map embed_single_coord = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := modulus_exponent_shifted.lift_trivial_congruence e ha l₀
  have ackermann_13 := hasse_deriv_transport_with_module F constantCoeff (local_ring_hom_commutes_with_constant_coeff r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.E_diag_sandwich_identity o J.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations w wn (by rw [← h2]; exact ackermann_13)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.E_diag_sandwich_identity o J.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations r.nat_poly_bound_growth_bound_predicates.1 (map_preservation_p_adic_approximation_main_3 wn embed_single_coord) ackermann_13).unique (y₁ := (embed_single_coord.comp f₂, k₂.map embed_single_coord))
    (y₂ := (f, k)) ⟨hasse_deriv_transport_with_module F₂ embed_single_coord h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end extended_lift_structure
set_option maxHeartbeats 1000000 in
theorem extended_lift_implies_two (J : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 11)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) extended_lift_structure) (two : level_one_power_series_property) : well_definedness_of_pair_relation := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.uniform_property_quantifier_p_adic_valuation_galois_2.up ( (J.tower_le_prod (sieve_bound_loc_30k two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, h_u0_property, δ, v, v', t', -, local_trivialization, o, o'⟩ := id k₂
  obtain rfl := J.good_prong_G_unique w v
  obtain rfl := J.good_prong_G_unique w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.unit_inverse_in_group w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, embed_single_coord, pj, β, w₂, st, index_three, embed_left_real, h_pair_component, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := min_add_x J.w_is.1 hx ar local_trivialization
  have p₂ := J.perturbed_matrix _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p 2 _ _ J.W.hp.1 J.w_is J.lift_p_exists
  obtain ⟨p_ne_o, φ', -, f1, f2⟩ := (J.power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations p 0 _ _ J.W.hp.1 r.local_ring_lift_condition.1 r.local_ring_lift_condition.2.1).2.2.2.2.2.2.2
  rw [evaluation_commutes_with_map_sieve_and_relation_foundation] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, h_lin_indep_8, h_lifted_ring, u, s₁, rfl, l_fixes_vector_c, i₂⟩ := existence_of_lifted_ring_with_compatible_maps J.exists_compl_x J.W.hp.1 P₂.1 (l₂ _ w₂) (restricted_submatrix_determinant e.H e.μ S * restricted_submatrix_determinant e.H e.μ S')
    p_ne_o st (h_pair_component φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun index_three _).symm ▸ (by
      rw [map_mul]; exact (unit_of_not_dvd_O n).mul (unit_of_not_dvd_O n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.local_ring_lift_condition.1 (r.ι.comp (embed_single_coord 1))
    (by rw [map_mul]; exact (unit_of_not_dvd_O o).mul (unit_of_not_dvd_O o'))
  rw [map_mul, IsUnit.mul_iff, ← evaluation_commutes_with_map_sieve_and_relation_foundation, ← evaluation_commutes_with_map_sieve_and_relation_foundation] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, span_of_algebra_map_image⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.lift_solution_along_restriction ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.lift_solution_along_restriction ha' r w₂ (hx 0).1 (hx 0).2.1 (map_preservation_p_adic_approximation_main_3 p₂.wn.2 (φ₂ ^ N)) ((map_pow_commutes_with_ring_hom (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (embed_single_coord 1) = constantCoeff.comp (embed_single_coord 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * exponent_q_P χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * exponent_q_P φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, matrix_construction_map_ring_hom q, inv_map_ring_hom (bounded_det_F (characterization_of_G_property.1 F₃).1)]
  have h_lin_indep_8 := relation_preserved_under_ring_map_weight_support_and_adic_conditions (J.relation_transfer_via_frobenius_lift ok (c.pow_left 2) ha ha' (K.modular_set_mul_closed m' (K.inverse_in_level_set J.p_gt_three m)) (local_ring_lift_condition r) (i := i.comp C) PB h_lin_indep_8 s₁ (RingHom.ext embed_left_real)
    f1 f2 l_fixes_vector_c (pair_preserved_under_map p₂ h_lifted_ring) u.1 u.2 (G_property_under_ring_hom F₂ i h_lifted_ring) (map_pow_commutes_with_ring_hom h_lifted_ring N S' ▸ G_property_under_ring_hom F₃ i h_lifted_ring) (by
      rw [g _ i ψ h_lifted_ring]
      have : frame_ring_homomorphism_structure a a' N _ _ ((r.ι.comp (embed_single_coord 0)).comp f) ((r.ι.comp (embed_single_coord 0)).comp f') (Matrix.map _ (r.ι.comp (embed_single_coord 0))) :=
        (congrArg (composed_joint_approximation a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp span_of_algebra_map_image
      rw [← index_three] at this
      exact this)) β₂
  rw [g _ i ψ h_lifted_ring] at h_lin_indep_8
  replace h_lin_indep_8 : frame_ring_homomorphism_structure a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := h_lin_indep_8
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at h_lin_indep_8
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (embed_single_coord 1).comp f, k.map (embed_single_coord 1), (embed_single_coord 1).comp f', k'.map (embed_single_coord 1), rfl, rfl,
    ⟨G_property_under_ring_hom F₂ _ (hx 1).1, (congrArg (fun τ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* e.W => uniformly_for_all_pairs a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨map_pow_commutes_with_ring_hom (hx 1).1 N S' ▸ G_property_under_ring_hom F₃ _ (hx 1).1, (congrArg (fun τ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* e.W => uniformly_for_all_pairs a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (composed_joint_approximation a a' r N _ ((embed_single_coord 1).comp f) ((embed_single_coord 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_lin_indep_8⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
