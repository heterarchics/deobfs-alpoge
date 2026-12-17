import Proofs.approximation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism IsLocalRing
open Subring (inclusion)
open evaluation_subspace (matroid_isomorphism differential_matrix_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {p : ℕ} [hp : Fact p.Prime] {v : transcendental_witness p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.quaternion_structure v M R} {δ' : W.quaternion_structure v M' R'} {a : refined_local_solution_data v C s M} {b : refined_local_solution_data v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem space_nonempty (exists_compl_x : p_adic_completion_uniqueness) (P : W.valuation_subring_properties N v) (h : compatibility_condition_extension_data_boundedness a δ ι) : ∃ x y E, a.is_pull_family x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on exists_compl_x P h t; ⟨x, y, E, u⟩
theorem field_extension_factorization (A : W.main_axioms_valuation_subring_equivalence H N) (h : compatibility_condition_extension_data_boundedness a δ ι) {x} (t : a.is_pull_family x y E) : ∃ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (triplet_structure.lift_zmod_equidistribution_approximation u δ.left_right_mul.le)).2.1 _ (evaluation_subspace.preserved_under_ring_hom_composition_frame_derivation_lift_3 δ.iso (orbit_embedding v (x.comp ι)))).2
theorem teichmuller_downward (A : W.main_axioms_valuation_subring_equivalence H N) (P : W.valuation_subring_properties N v) (perfect_closure_implies_specialized_data_property : specialized_data_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) (extend_by_default : uniqueness_compatibility_property) (h : compatibility_condition_extension_data_boundedness a δ ι) : ∃ c ∈ W.is_compatible_with_data v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.quaternion_structure v M' R) b ι' (e : a.R →+* refined_local_solution_data.R b), compatibility_condition_extension_data_boundedness b δ' ι' → δ'.theta_function_properties_trace_identities_and_valuation_bounds δ (.id R) → e.comp ι = ι' → bool_eq b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (perfect_closure_implies_specialized_data_property _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := is_adic_complete_of_two_conditions _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, lift_zero_mem h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine joint_condition_transfer A P extend_by_default h' h₃ (h_complexity_nn := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.set_indicator_representation y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem main_result_step_two (exists_compl_x : p_adic_completion_uniqueness) (main_result_wrapper_etale_ring_hom : valuation_extension_algebraic_uniqueness) (pt : embedding_existence_property) (commute_conjugate_swap : galois_action_on_lattices) (perfect_closure_implies_specialized_data_property : specialized_data_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) (extend_by_default : uniqueness_compatibility_property) : zero_sum_existence := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := perfect_closure_implies_specialized_data_property _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => approximation_lift_existence h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.to_onnf_abbrev.2.2
    exact ⟨(RingEquiv.ofBijective _ ((exists_compl_x p _ R _ hp.out δ.to_onnf_abbrev).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, space_nonempty exists_compl_x P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := teichmuller_downward A P perfect_closure_implies_specialized_data_property is_adic_complete_of_two_conditions extend_by_default h
    exact ⟨δ.left_right_mul.cocycle_ray_open.1.2.imp fun M' e => ⟨e, δ.distance_bound_for_approximants_probabilistic_independence_bounds.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ a_unit_element u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', submatrix_2, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (col_dot_symm f e) m₀
    obtain ⟨b, j', h'⟩ := is_adic_complete_of_two_conditions _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := teichmuller_downward A P perfect_closure_implies_specialized_data_property is_adic_complete_of_two_conditions extend_by_default h'
    exact ⟨b, lift_zero_mem h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h submatrix_2 (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => approximation_lift_existence h'
        (k' _ _ y y' u (relation_forward_direction h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := field_extension_factorization A h t
    obtain ⟨k', m', rfl⟩ := field_extension_factorization A h' t'
    obtain ⟨g, u, e⟩ := inverse_in_group m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ span_of_algebra_map_image r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : sq_matrix s.N T) (z : T →+* v.V), g.map (orbit_embedding v (σ'.comp z)) = (g.map (orbit_embedding v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (commute_conjugate_swap _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (span_implies A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (col_dot_symm f e)) hk m m₁ span_of_algebra_map_image).2.2.2 _ _ k
      (δ.left_right_mul.le.trans (relation_forward_direction h t).le) (δ'.left_right_mul.le.trans (relation_forward_direction h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have matrix_compatibility_under_map : ∀ x y, (∃ E, c.is_pull_family x y E) → δ.shift_le_x ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact relation_forward_direction h (hom_identity_action y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := space_nonempty exists_compl_x P h'
    obtain ⟨σ, col_dot_symm, e⟩ := (main_result_wrapper_etale_ring_hom p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.to_onnf_abbrev (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : algebraic_closure_Q_in_C), b.1 = algebraMap _ _ q → W.triplet_structure y₀ ((orbit_embedding v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (algebraic_element_ring_hom hb μ)).trans (congrArg σ ((u b).is_lift_unique (hb ▸ A.equiv_algebraMap u.lift_zero_mem q)))
    have t := relation_forward_direction h t
    obtain ⟨y₁, tensor_compat_var, u, mk, cg⟩ := (δ.left_right_mul.lift_commute_and_matrix_identity σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (matrix_compatibility_under_map _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).is_lift_unique (A.equiv_algebraMap t.lift_zero_mem q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((orbit_embedding v (x.comp ι')).comp δ'.lam) δ'.left_right_mul).1 fun b q hb =>
      have := (δ'.left_right_mul.lift_commute_and_matrix_identity σ).2 (.inr col_dot_symm) _ b.2 _ _ _ q mk cg (hb ▸ A.equiv_algebraMap (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (relation_forward_direction h' t₀)).trans (this.is_lift_unique (hb ▸ A.equiv_algebraMap this.1 q))
    exact approximation_lift_existence h' (((pt _ _ _ δ'.left_right_mul).2 _ _ t').2 (((pt _ _ _ δ.left_right_mul).2 _ _ (matrix_compatibility_under_map x y' (approximation_lift_existence h' t'))).1 t))

end almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
