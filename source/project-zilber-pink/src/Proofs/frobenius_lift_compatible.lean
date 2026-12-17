import Proofs.unit_preservation_adic_conditions
import Proofs.power_series_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : sq_matrix n A}
theorem map_pow_commutes_with_ring_hom (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : sq_matrix n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← matrix_map_phi_iterate_succ, ← matrix_map_phi_iterate_succ, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem matrix_construction_map_ring_hom (e : ψ.comp τ = τ.comp φ) : (exponent_q_P φ G Γ N).map τ = exponent_q_P ψ (G.map τ) (Γ.map τ) N := by
  rw [exponent_q_P, exponent_q_P, Matrix.map_mul, map_pow_commutes_with_ring_hom e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [phi_galois_succ_decomposition, phi_galois_succ_decomposition, Matrix.map_mul, map_pow_commutes_with_ring_hom e, ih]
theorem pair_preserved_under_map (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨map_preservation_p_adic_approximation_main_3 a.wn.1 τ, map_preservation_p_adic_approximation_main_3 a.wn.2 τ⟩, matrix_condition_map_ring_hom a.up τ, phi_galois_ring_map_compat a.mapped_G_satisfies_condition τ e⟩
theorem construction_scales_with_coset (a : commutes_with_all_tovs φ G₁ G c) : exponent_q_P φ G₁ (Γ * c) N = exponent_q_P φ G Γ N * c := by
  rw [exponent_q_P, exponent_q_P, Matrix.map_mul, mul_assoc, mul_assoc, phi_galois_cocycle_identity a]
theorem maximal_ideal_implies_frobenius_lift (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : prime_power_divisibility_property p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem existence_of_lifted_ring_with_compatible_maps (cp : p_adic_completion_uniqueness) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : p_adic_complete_regular p B) (s : truncation_cone_approximation p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : p_adic_complete_regular p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), p_adic_complete_regular p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ truncation_cone_approximation p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, reduction_coordinate_height_dichotomy⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := reduction_coordinate_height_dichotomy B τ P.2 u
  obtain ⟨β', h7, -⟩ := reduction_coordinate_height_dichotomy R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (reduction_coordinate_height_dichotomy B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem min_add_x (r : IsRegular (p : A)) {φ₁ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A} {φ₂ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 A} {embed_single_coord : Fin 2 → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A}
    {pr : Fin 2 → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 A} (h : ∀ i, φ₁.comp (embed_single_coord i) = (embed_single_coord i).comp φ₂ ∧ constantCoeff.comp (embed_single_coord i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (embed_single_coord i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ v_prime V₁ : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A)} (a : is_good_embedding_p_adic_galois_framework p H μ Λ φ₁ G G' Γ U U' V) (b : is_good_embedding_p_adic_galois_framework p H μ Λ φ₁ G G' Γ U₁ v_prime V₁) :
    ∃ S S' T, is_good_embedding_p_adic_galois_framework p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (embed_single_coord 0) = U ∧ S'.map (embed_single_coord 0) = U' ∧ T.map (embed_single_coord 0) = V) ∧
      S.map (embed_single_coord 1) = U₁ ∧ S'.map (embed_single_coord 1) = v_prime ∧ T.map (embed_single_coord 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, bound_iterated, k_leq_R_bound, rfl, card_le_two_pow_T, rfl⟩ := b
  obtain rfl := regular_element_cancellation_weight_support_and_adic_conditions r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have weierstrass_rhs_toK : ∀ i (M : sq_matrix n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A)), (M.map (pr j)).map (embed_single_coord i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have embed_right_real : ∀ i (M : sq_matrix n A), (M.map C).map (embed_single_coord i) = M.map C := fun i M => by rw [← weierstrass_rhs_toK i M, ap, ite_eq_left rfl]
  have k : ∀ u v : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A), weight_condition_and_lattice_diff H Λ u ∧ u.map constantCoeff = 1 → weight_condition_and_lattice_diff H Λ v ∧ v.map constantCoeff = 1 →
      (weight_condition_and_lattice_diff H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (embed_single_coord 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (embed_single_coord 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (embed_single_coord 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨bounded_mul_F (map_weight_support_and_adic_conditions_3 a.1 _) (map_weight_support_and_adic_conditions_3 b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 A)) (z : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨abs_le_one_cases, d3, l_fixes_vector_c⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨main_result_step_three, D4_vec_mul_injective, bracket_mul_vec_commute_phi⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (weierstrass_rhs_toK · Γ) a1 bound_iterated
  have e2 := q _ _ _ _ _ (Γ.map C * weight_condition_commute_frobenius p H μ _) (fun i => by rw [Matrix.map_mul, weierstrass_rhs_toK, map_weight_support_and_adic_conditions_4]) a2 k_leq_R_bound
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (embed_single_coord i) = (y.map (embed_single_coord i)).map φ₁ := fun i => (congrArg (fun f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, abs_le_one_cases, main_result_step_three], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (bounded_det_F main_result_step_three.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, map_weight_support_and_adic_conditions_4, inv_map_ring_hom (bounded_det_F main_result_step_three.1), inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 abs_le_one_cases.1 φ₂)), t, embed_right_real, d1, d2, d3, D4_vec_mul_injective, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (bounded_det_F a.2.2.2.1)], by rw [← card_le_two_pow_T, mul_nonsing_inv_cancel_right _ _ (bounded_det_F b.2.2.2.1)]⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N : ℕ} {κ : sq_matrix D.n (contraction_like_map p)} {A B : Type} [CommRing A] [CommRing B]
theorem relation_preserved_under_ring_map_weight_support_and_adic_conditions {a a' : matrix_degree_bounded.refined_local_solution_data e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : frame_ring_homomorphism_structure a a' N κ j x x' Γ) (τ : A →+* B) :
    frame_ring_homomorphism_structure a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, relation_monotone_in_ideal t τ (computable_pred_nat_le_computable_function_closure_5 τ), by rw [← Matrix.map_mul]; exact strong_valuation_condition_preserved_under_ring_hom τ s⟩
variable (e) in
structure good_prong_structure : Prop extends extended_solution_structure e where
  W : hensel_structure p e.H e.μ ⊤
  exists_compl_x : p_adic_completion_uniqueness
  hensel_lemma_holds : def_sieve_and_relation_foundation (rfl : transfer_principle_theta_series_lie_algebra = set_indicator_representation _) e
  h_divisibility_9 : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : sq_matrix _ B), p_adic_complete_regular p B → Lift p φ → prime_power_divisibility_property p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (restricted_submatrix_determinant e.H e.μ G) → IsUnit (restricted_submatrix_determinant e.H e.μ G') → ∃ Z, main_arithmetic_geometry_results e.H e.μ ⊤ Z ∧ strict_weight_vanishing e.H e.μ (ex e.H ((p : B) • Z) * exponent_q_P φ G Γ N)
  perturbed_matrix : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W) G₁ galois_group_eq Γ, frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ →
    is_good_embedding_p_adic_galois_framework p e.H e.μ ⊤ ψ G G' γ G₁ galois_group_eq Γ → Pair p e.H e.μ ⊤ ψ N G₁ galois_group_eq Γ
theorem mul_decompose_succ (k : set_indicator_representation extended_solution_structure) (W : unit_top_condition) (embed_to_r_vector : power_series_ring_properties) (cp : p_adic_completion_uniqueness) : set_indicator_representation good_prong_structure := (k.tower_le_prod (W.tower_le_prod (set_indicator_representation.tower_le_prod (hensel_lemma_holds W embed_to_r_vector) ((ev_as_linear_map prime_exponent_existence).tower_le_prod (ev_as_linear_map (trivial_implication_to embed_to_r_vector)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.w_is a).2.2 m ψ _ _ _ w b).1⟩
namespace good_prong_structure
variable (J : good_prong_structure e)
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
end good_prong_structure

set_option maxHeartbeats 1000000 in
theorem good_prong_implies_main_result (J : set_indicator_representation good_prong_structure) (two : polynomial_step_bound) : solution_independence_property := (J.tower_le_prod (eval_mod_p two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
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
    (congrArg (composed_joint_approximation a a' r N _ ((embed_single_coord 1).comp f) ((embed_single_coord 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_lin_indep_8⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
