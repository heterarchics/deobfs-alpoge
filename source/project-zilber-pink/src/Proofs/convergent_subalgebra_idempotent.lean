import Proofs.topological_monoid_normality
import Proofs.special_submodule_idempotent
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.convergent_subalgebra_idempotent
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L adjoin_generator_algebraic_structure
variable {D : data_bundle_almost_complex_lattice_automorphic} {e : sq_matrix D.n ℝ}

theorem e_is (term_soudpy : central_idempotent_axioms) (h : idempotent_projection D e) : is_idempotent_adjoint_compatible e := ⟨(term_soudpy D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((term_soudpy D e h).2.1 (unit_conjugate v)).1
    rw [← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), special_submodule_idempotent.ad_mul_vec_smul_eq_smul_mul_vec term_soudpy h⟩
theorem relation_image_theta_series_lie_algebra (field_descent_valuation_3 : F.field_descent_valuation) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ V, D.stewart_theorem_identity V D.y₀ ∧ D.shifted_set V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (field_descent_valuation_3 D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, mem_real_span_top⟩⟩)⟩
theorem t_is_divisible_by_p (el : group_action_closure_axioms) (h : idempotent_projection D e) {V} (t : D.stewart_theorem_identity V D.y₀) (s : D.shifted_set V D.y₀ = D.X) (x) : e *ᵥ x ∈ real_span_lie V :=
  Submodule.span_le.2 (fun y hy => real_span_mono.2 ((el D).2.2.2.2 V t s y hy).1 (projection_satisfies_relation hy).2.2) (h.2 x).1
theorem val_adjugate (h : idempotent_projection D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem beta_characterization_via_ring_hom (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (h : idempotent_projection D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : degree_bound_transfer D g) :
    map_int_poly_to_rat K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * map_int_poly_to_rat K g := by
  obtain ⟨e', i, -, b, -⟩ := term_soudpy D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← special_submodule_idempotent.idempotent_unique central_idempotent_axioms_conclusion h i, show map_to_real_x g = map_int_poly_to_rat ℝ g from rfl, map_matrix_algebra_compat] at this

theorem existence_of_compatible_unit (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (fx : unique_fixed_point_nearby) (iterated_power_tower_bounded_height_finiteness : idempotent_commutation_property_galois_descent_framework) (field_descent_valuation_3 : F.field_descent_valuation) (he : idempotent_projection D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.matrix_entrywise_bounded_analytic c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : vec_2 D.n ℝ → sq_matrix D.n K)
    (h1 : ∀ q ∈ U, N.is_good_transform D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, degree_bound_transfer D g → ∀ q ∈ U, map_to_real_x g *ᵥ q ∈ U → map_to_real_x g *ᵥ c ∈ U →
      η (map_to_real_x g *ᵥ q) * map_int_poly_to_rat K g * (η q)⁻¹ * p = η (map_to_real_x g *ᵥ c) * map_int_poly_to_rat K g * (η c)⁻¹ * p) :
    ∃ u, N.is_good_transform D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, degree_bound_transfer D g → U ∈ 𝓝[D.X] (map_to_real_x g *ᵥ c) → η (map_to_real_x g *ᵥ c) * map_int_poly_to_rat K g * (η c)⁻¹ * u * p = u * map_int_poly_to_rat K g * p := by
  obtain ⟨V, t, s⟩ := relation_image_theta_series_lie_algebra field_descent_valuation_3 D
  have param_bound : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have nat_matrix_to_real := e_is central_idempotent_axioms_conclusion he
  have large_bound_formula : is_idempotent_adjoint_compatible p := hp ▸ nat_matrix_to_real.map (algebraMap ℝ K)
  have G : ∀ g, degree_bound_transfer D g → map_int_poly_to_rat K g * p = p * map_int_poly_to_rat K g := fun g a => hp ▸ beta_characterization_via_ring_hom term_soudpy central_idempotent_axioms_conclusion el he K a
  have C : ∀ g, degree_bound_transfer D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * map_int_poly_to_rat K g * (η q)⁻¹ * p = p * (η q' * map_int_poly_to_rat K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, inversion_preserves_space (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine commutator_map_identity el iterated_power_tower_bounded_height_finiteness fx t s nat_matrix_to_real (t_is_divisible_by_p el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (map_to_real_x g *ᵥ c) * map_int_poly_to_rat K g * (η c)⁻¹) fun g a m =>
    ⟨map_mul_distrib (map_mul_distrib (h1 _ m).1 (a_commutes_with_map (algebraMap ℚ K) (rational_normality_lift el a))) (inverse_preserves_normality (h1 c param_bound).1), C g a c param_bound _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := term_soudpy D
    rw [← special_submodule_idempotent.idempotent_unique central_idempotent_axioms_conclusion he i, ← val_adjugate he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, nat_matrix_to_real.mapped_G_satisfies_condition (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [rat_det_mul, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c param_bound _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c param_bound _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, compatible_subring_structure.conj large_bound_formula (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c param_bound _ m]) ?_ (compatible_subring_structure.self large_bound_formula (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← map_matrix_algebra_compat (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c param_bound _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def transfer_structure_embedding_tower_proportionality : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def nilpotent_triple : Ideal (transfer_structure_embedding_tower_proportionality 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def evaluation_at_index (i : ι) : transfer_structure_embedding_tower_proportionality 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (transfer_structure_embedding_tower_proportionality 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (nilpotent_triple 𝓕)
variable {𝓕} {n : ℕ}
theorem box_eqv (A B : sq_matrix n (transfer_structure_embedding_tower_proportionality 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (evaluation_at_index 𝓕 i).mapMatrix A = (evaluation_at_index 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → sq_matrix n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : sq_matrix n (transfer_structure_embedding_tower_proportionality 𝓕), ∀ i, (evaluation_at_index 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem ultralimit (A : sq_matrix n (transfer_structure_embedding_tower_proportionality 𝓕)) : ∃ a, Tendsto (fun i => (evaluation_at_index 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem surjectivity_alpha (a : sq_matrix n (transfer_structure_embedding_tower_proportionality 𝓕 ⧸ nilpotent_triple 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem admissibility_via_column_maps {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : sq_matrix D.n R) : parabolic_automorphism_structure D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, map_ad_map, ← ring_hom_map_matVec_mul, pi_single_map_eq_comp]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem integrality_descends (A : sq_matrix D.n (transfer_structure_embedding_tower_proportionality 𝓕)) : parabolic_automorphism_structure D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, parabolic_automorphism_structure D.L ((evaluation_at_index 𝓕 i).mapMatrix A) := by
  simp only [admissibility_via_column_maps, box_eqv, eventually_all]
theorem rational_matrix_map_compat {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : sq_matrix n ℚ) :
    f.mapMatrix (map_int_poly_to_rat R g) = map_int_poly_to_rat S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem inverse_tendsto_to_one {M : ι → sq_matrix n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : sq_matrix n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (fx : unique_fixed_point_nearby) (iterated_power_tower_bounded_height_finiteness : idempotent_commutation_property_galois_descent_framework) (field_descent_valuation_3 : F.field_descent_valuation) : cocycle_correction_existence := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have param_bound : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' h_apply_11 using fun q m => lift (inverse_tendsto_to_one (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : sq_matrix D.n (transfer_structure_embedding_tower_proportionality 𝓕), (∀ i, (evaluation_at_index 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have q_bracket_bound : ∀ g, map_int_poly_to_rat ℂ g = le_pow_base_bound D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have i_two_ge_one : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, box_eqv]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, h_apply_11 q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := existence_of_compatible_unit term_soudpy central_idempotent_axioms_conclusion el fx iterated_power_tower_bounded_height_finiteness field_descent_valuation_3 he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (i_two_ge_one q m), (integrality_descends _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, box_eqv]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (i_two_ge_one q m), inv_eq_right_inv (i_two_ge_one c param_bound), ← rational_matrix_map_compat (mk 𝓕)]
      simp only [← map_mul, box_eqv]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', h_apply_11 q m, h_apply_11 c param_bound, e1, rational_matrix_map_compat, q_bracket_bound, k]
  obtain ⟨v, boolean_component_weight⟩ := surjectivity_alpha u⁻¹
  obtain ⟨u, rfl⟩ := surjectivity_alpha u
  obtain ⟨a, ha⟩ := ultralimit u
  obtain ⟨b, hb⟩ := ultralimit v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← boolean_component_weight, ← map_mul, ← map_one (mk 𝓕).mapMatrix, box_eqv] at v0
  rw [← map_mul, ← map_mul, box_eqv] at double_submodule_via_product
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, box_eqv] at triple_product_of_t_minus_one_is_zero
  have v1 := (integrality_descends _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 double_submodule_via_product triple_product_of_t_minus_one_is_zero
  have bound_g_by_beta_J : ∀ g, degree_bound_transfer D g → U ∈ 𝓝[D.X] (map_to_real_x g *ᵥ c) → ∀ᶠ i in 𝓕, h (map_to_real_x g *ᵥ c) i * le_pow_base_bound D g * (h c i)⁻¹ * (evaluation_at_index 𝓕 i).mapMatrix u *
      e.map ofReal = (evaluation_at_index 𝓕 i).mapMatrix u * le_pow_base_bound D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (i_two_ge_one c param_bound), ← rational_matrix_map_compat (mk 𝓕)] at this
    simp only [← map_mul, box_eqv] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), h_apply_11 c param_bound, e1, rational_matrix_map_compat, q_bracket_bound] using this
  refine ⟨_, ?_, (v0.and (v1.and double_submodule_via_product)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, bound_g_by_beta_J⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) double_submodule_via_product
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds triple_product_of_t_minus_one_is_zero
  obtain ⟨V, t, s⟩ := relation_image_theta_series_lie_algebra field_descent_valuation_3 D
  have nat_matrix_to_real := e_is central_idempotent_axioms_conclusion he
  have a_le_t_minus_invR_times_J_with_Q : a * e.map ofReal = e.map ofReal := (iterated_power_tower_bounded_height_finiteness D V ℝ ℂ e t s nat_matrix_to_real.id (fun x => ⟨nat_matrix_to_real.l x, nat_matrix_to_real.r x, t_is_divisible_by_p el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (inverse_tendsto_to_one (h1 c param_bound).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (bound_g_by_beta_J α k.1 (o x1))
      have g : map_int_poly_to_rat ℂ α * e.map ofReal = e.map ofReal * map_int_poly_to_rat ℂ α := beta_characterization_via_ring_hom term_soudpy central_idempotent_axioms_conclusion el he ℂ k.1
      show a * (e.map ofReal * map_int_poly_to_rat ℂ α) = e.map ofReal * map_int_poly_to_rat ℂ α * a
      rw [← g, mul_assoc, ← a2, q_bracket_bound, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, a_le_t_minus_invR_times_J_with_Q] at a3; exact sub_left_injective a3] at ha

end almost_complex_lattice_automorphic.galois_descent_framework.convergent_subalgebra_idempotent
