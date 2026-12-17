import Proofs.matrix_factorization_valuation_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.J
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace
open K (sc_reaches_class sc_from_ack_two sc_from_growth count_in_set)
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)
open matrix_degree_bounded (le_pow_base_bound)
open M (variable_radius_two galois_analytic_division_framework field_data multiplicative_submultiplicative bounded_moment_condition)
variable {F : ℕ → ℕ} (H : good_element_structure_graded_factorization_step F) {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {K : galois_descent_framework.matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {ψ : T.F →+* μ.M} (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ)
  {n N R : ℕ} {a : local_chart_structure_nonvanishing_interpolation m n} {c : evaluation_subspace.derivation_basis_structure μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.coprime_polynomial_existence (o.mat g) π') (h_psi_compat : ∀ f, ψ (π f) = π' (ψ f))
  {κ : boolean_formula n → boolean_formula n → T.F} {j : Matrix (boolean_formula n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : separating_model_data (boolean_formula n) n N}
variable (I w b) in
def index_data_spec : Prop := (I.iterate_99 = fun i u u' => log_ratio_expr u' = i :: log_ratio_expr u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, log_ratio_expr (I.β k) = w k ∧ (I.β k).2 = b k
theorem exists_index_data (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, index_data_spec w b I := by
  choose β h1 h2 using fun k => short_list_embedding (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose u_2 h3 h4 using fun l k => short_list_embedding (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, u_2, fun l k => show log_ratio_expr (u_2 l k) = l :: log_ratio_expr (β k) ∧ (u_2 l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc h_psi_compat in
theorem lift_compat_map_eq {Γ e} : matrix_system_scalar I (fun o => (j.map (operator_selector π a.d o)).map ψ) (ψ ∘ scalar_coefficient_map a.d κ (π ∘ a.t)) Γ e ↔
    matrix_system_scalar I (fun o => (j.map ψ).map (operator_selector π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (scalar_coefficient_map (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (matrix_system_scalar I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, h_psi_compat _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((h_psi_compat _).trans (congrArg π' (hc p).1)))]
include hc pl h_psi_compat in
theorem exists_from_matrix_factorization (wi : index_data_spec w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (alg_hom_rename : j.map ψ * V = of fun u => c.row (log_ratio_expr u) u.2) (valuation_power_set_bound : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (log_ratio_expr u) u.2) ᵥ*
      (le_pow_base_bound (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (log_ratio_expr v) v.2) :
    ∃ Γ e, matrix_system_scalar I (fun o => (j.map (operator_selector π a.d o)).map ψ) (ψ ∘ scalar_coefficient_map a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (log_ratio_expr u) u.2) ᵥ* (le_pow_base_bound (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : boolean_formula n => c.row (log_ratio_expr u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : boolean_formula n => c.row (log_ratio_expr u) u.2)).symm
  have proj_second_component := fun u => (k u).symm.trans (P.pull_row_formula c (P.group_element_matrix_unit_determinant g) pl (log_ratio_expr u) u.2).symm
  simp only [lift_compat_map_eq hc h_psi_compat]
  refine existence_from_constraints (g := (le_pow_base_bound (o.mat g)).map (algebraMap ℂ μ.M)) alg_hom_rename valuation_power_set_bound (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (log_ratio_expr u) u.2 = c.row (log_ratio_expr u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [proj_second_component, wi.2.1]
    exact P.row_expansion_formula (c := c) (c' := P.pull c (P.group_element_matrix_unit_determinant g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (proj_second_component (I.β r))).trans ((P.delta_composition_expansion (c := P.pull c (P.group_element_matrix_unit_determinant g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [proj_second_component, h.1, h.2]
    rfl
include span_of_algebra_map_image hc pl h_psi_compat in
theorem decode_triple_to_pair (zmod_multiplication_identity : lie_bound_existence) (wi : index_data_spec w b I) (iso : D.matroid_isomorphism D (o.mat g)) (fiber_norm_scaling : approx_pair_polynomial_approximation_bounds_2 D (o.mat g) (o.pr x)) (t_is_divisible_by_p : c.structure_morphism (o.pr x)) (hx : a.monotone_predicate_le x)
    (inv_apply_2 : ∀ f z, Val m.Γ x f z → invariant_under_symmetry (ψ f)) (h_surj_val_kappa : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (boolean_formula n) (Fin N) ℂ}
    (boolean_component_weight : ∀ u i, Val m.Γ x (j u i) (v u i)) (matrix_map_subtype : centralizing_element I v) (q : Qq I (fun o => (j.map (operator_selector π a.d o)).map ε, ε ∘ scalar_coefficient_map a.d κ (π ∘ a.t))) :
    ∃ Z : sq_matrix N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (log_ratio_expr u) u.2 := by
  have h_step_2 : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [span_of_algebra_map_image.val] at h ⊢
    have k := (pl (ψ f)).2 _ t_is_divisible_by_p.1
    rw [fiber_norm_scaling.1] at k
    rw [h_psi_compat]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have first_component_pair : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (span_of_algebra_map_image.val _ _ _).2 ⟨(hc i).2 f ▸ (t_is_divisible_by_p.2 i).2 _ ((span_of_algebra_map_image.val _ _ _).1 h).1, rfl⟩⟩
  choose dvd_map hd using fun i u k => derivation_preserves_valuation_frame_derivation_lift m a x hx i _ _ (boolean_component_weight u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (scalar_coefficient_map a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [h_surj_val_kappa u v, first_component_pair l _ (h_surj_val_kappa u v), first_component_pair l _ ⟨_, h_step_2 _ _ (P.val_monotone_subgroup (valuation_of_t_element a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := hensel_lemma_style (I := I) ε (w := fun o => j.map (operator_selector π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (dvd_map i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.val_monotone_subgroup (boolean_component_weight u i), h_step_2 _ _ (P.val_monotone_subgroup (boolean_component_weight u i)), P.val_monotone_subgroup (hd l u i)]) hk (fun _ => matrix_map_subtype.1) q
  have E' := (lift_compat_map_eq hc h_psi_compat).1 (E.map ψ)
  have monomial_to_poly : ∀ f : val_subring T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((span_of_algebra_map_image.val _ _ _).1 (val_ring_hom_spec f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : subspace_data_structure μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have cons_vector_def := derivation_orbit_set Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have symplectic_block_from_XZ : (of fun i => Q.cons_vector (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.cons_vector (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (cons_vector_def _)
  obtain ⟨X, hX⟩ := matrix_map_subtype.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := zmod_multiplication_identity D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso fiber_norm_scaling pl t_is_divisible_by_p
    (fun i => ⟨rfl, (hc i).1 ▸ inv_apply_2 _ _ (valuation_of_t_element a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((span_of_algebra_map_image.val _ _ _).1 (P.val_monotone_subgroup (boolean_component_weight _ _))).1, inv_apply_2 _ _ (boolean_component_weight _ _)⟩, fun k => ⟨monomial_to_poly _, fun γ h σ s => ?_, monomial_to_poly _, monomial_to_poly _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [symplectic_block_from_XZ]; exact z')
    (P.right_inverse_implies_full_rank ((congrArg (· * X) (Matrix.ext fun p k => ((span_of_algebra_map_image.val _ _ _).1 (P.val_monotone_subgroup (boolean_component_weight (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.delta_basis_expansion (P.pull c (P.group_element_matrix_unit_determinant g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.conjugate_derivation_eval _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (log_ratio_expr u) u.2
  · rw [cons_vector_def] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (theta_fixed_points_exist σ.toRingHom z' (Matrix.ext fun _ _ => inv_apply_2 _ _ (boolean_component_weight _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).indicator_nnreal_module_map_teichmuller i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (inv_apply_2 _ _ (boolean_component_weight _ _) γ h σ s) (inv_apply_2 _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (theta_fixed_points_exist σ.toRingHom z' (Matrix.ext fun _ _ => inv_apply_2 _ _ (boolean_component_weight _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H span_of_algebra_map_image hc pl h_psi_compat in
theorem small (zmod_multiplication_identity : lie_bound_existence) (h0 : galois_analytic_division_framework m R) (lam_eq : N ≤ R) (gp : height_growth_structure ξ ε) (iso : D.matroid_isomorphism D (o.mat g)) (fiber_norm_scaling : approx_pair_polynomial_approximation_bounds_2 D (o.mat g) (o.pr x))
    (t_is_divisible_by_p : c.structure_morphism (o.pr x)) (hx : a.monotone_predicate_le x) (inv_apply_2 : ∀ f z, Val m.Γ x f z → invariant_under_symmetry (ψ f)) (pb : rho_structure g π)
    (predicate_from_base_condition : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : hermitian_complex_structure ℂ R p) (h_j_is_prime : ∀ x, T.ev x (m.J a.I) = p (variable_radius_two m x))
    (sum_x_coords : coordinate_integrality ℂ R (variable_radius_two m x)) (r1 : triangular_group_structure ℂ R (variable_radius_two m ξ) (variable_radius_two m ξ)) (r2 : triangular_group_structure ℂ R (variable_radius_two m ξ) (variable_radius_two m (g • ξ)))
    {Q : subspace_data_structure (val_subring T m.Γ x) N n} (ok : Q.base_change_data) (re : evaluation_subspace.Real c Q (ψ.comp (val_subring T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.cons_vector (w i) (b i) = Pi.single i 1) {Y : sq_matrix N (val_subring T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (transpose_relation D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (val_subring T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = inner_product_of_Z_up c (log_ratio_expr u) u.2 (w k) (b k) ∧ morphism_compatibility_structure R m a (fun _ => True) (j u k))
    (h_triangular_struct : triangular_group_structure ℂ R (variable_radius_two m ξ) fun u v => ε (κ u v)) (h_surj_val_kappa : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (log_ratio_expr u) u.2) ᵥ*
      (le_pow_base_bound (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (log_ratio_expr v) v.2) :
    triangular_group_structure ℂ ((sc_from_growth H.g h0.1).tower_10_pow_100 28) (variable_radius_two m ξ) (of fun (u : boolean_formula n) k => ε (Q.cons_vector (log_ratio_expr u) u.2 k)) := by
  obtain ⟨I, wi⟩ := exists_index_data (fun i => (hw i).1) b
  have u0 := fun i => (sc_from_growth H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.alternating_form.sc_from_ack_two ((sc_from_growth H.g h0.1).f_preserves_bound i)
  have := d_scaler_nonzero H h0.1 h0.2.1
  have := d_scaler_nonzero H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := d_scaler_nonzero H h0.1 lam_eq
  have base_u_squared := fun i => sum_cubic_bound H h0.1 (Fintype.card (boolean_formula n)) i
  have analytic_closure : a.monotone_predicate_le ξ := one_smul T.G ξ ▸ membership_transfer_jacobson_ring_boundedness a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : boolean_formula n => Q.cons_vector (log_ratio_expr u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (val_subring T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (log_ratio_expr u) u.2 :=
    hr ▸ funext fun u => P.ring_hom_row_dot_product_identity re _ _
  have e2 : j.map ψ = (of fun u : boolean_formula n => c.row (log_ratio_expr u) u.2) * ((transpose_relation D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => exists_from_matrix_factorization (j := j) (V := V) (W := W) (κ := κ) hc pl h_psi_compat wi
  have place_log_bound := fun j v => decode_triple_to_pair (j := j) (v := v) (ε := ε) span_of_algebra_map_image hc pl h_psi_compat zmod_multiplication_identity wi iso fiber_norm_scaling t_is_divisible_by_p hx inv_apply_2 h_surj_val_kappa
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have g_inverse_lipschitz : j.map ψ * Y.map (ψ.comp (val_subring T m.Γ x).subtype) = r.map (ψ.comp (val_subring T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have eventually_property_c_at_top : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans g_inverse_lipschitz)
  replace tr := tr (Y.map (ψ.comp (val_subring T m.Γ x).subtype) * 𝓔) ((transpose_relation D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, g_inverse_lipschitz, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (boolean_formula n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → centralizing_element I v := fun v boolean_component_weight => by
    have := (val_ring_hom T m.Γ x).charZero
    obtain ⟨X, hX⟩ := lex_surjective ok
    have e : v * Y.map (val_ring_hom T m.Γ x) = r.map (val_ring_hom T m.Γ x) := Matrix.ext fun u k => valuation_value_unique_frame_derivation_lift_2
      (val_phi_finset_sum _ fun i => valuation_multiplicative_frame_derivation_lift (boolean_component_weight u i) (P.val_monotone_subgroup (val_ring_hom_spec (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ eventually_property_c_at_top u k)).mpr (P.val_monotone_subgroup (val_ring_hom_spec (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (val_ring_hom T m.Γ x).map_zero (val_ring_hom T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.cons_vector (log_ratio_expr (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have matrix_int_to_zmod : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (val_ring_hom T m.Γ x)) rβ).trans one))).ne_zero, Y.map (val_ring_hom T m.Γ x) * X.map (val_ring_hom T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (val_ring_hom T m.Γ x) = Q.l.map (val_ring_hom T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (val_ring_hom T m.Γ x)) matrix_int_to_zmod), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have scaling_factor_existence := definable_x H h0.1 0 (ratio_polynomial_degree_bound _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (function_space_dimension_bound h0.2.1) r2
  rw [← funext fun b => valuation_value_unique_frame_derivation_lift_2 (gp.2 _) ((predicate_from_base_condition _ _ _).2 (P.val_monotone_subgroup (valuation_of_t_element a (membership_transfer_jacobson_ring_boundedness a gp.1 hx g) b)))] at scaling_factor_existence
  have gamma_existence_2 := fun i => H.gamma_existence_2 T m _ (monotone_in_ring_extension h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, boolean_component_weight, matrix_map_subtype⟩, q, rj⟩ := spec H a (monotone_in_ring_extension h0 (u0 6)) gp hx pb predicate_from_base_condition (fun j => (hp j).imp fun _ h => ⟨tower_exp_and_integral_bounds.mv_poly_height_bound_mono h.1 (u0 _), h.2⟩)
    h_j_is_prime (fun j => tower_exp_and_integral_bounds.denominator_monotone (sum_x_coords j) (u0 _)) (boundedness_monotone_in_radius r1 (u0 _)) (boundedness_monotone_in_radius r2 (u0 _)) (base_u_squared 5).le ((Fintype.card_fin N).trans_le (lam_eq.trans (u0 _)))
    (sum_cubic_bound H h0.1 (Fintype.card (coefficient_sum_type (boolean_formula n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := scalar_coefficient_map a.d κ (π ∘ a.t)) (sparse_quadratic_pointwise_iff.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [boundedness_monotone_in_radius (sparse_quadratic_pointwise_iff.1 (sparse_quadratic_pointwise_iff.1 h_triangular_struct u) v) (u0 _), boundedness_monotone_in_radius (gamma_existence_2 5 l _ analytic_closure (boundedness_monotone_in_radius (sparse_quadratic_pointwise_iff.1 (sparse_quadratic_pointwise_iff.1 h_triangular_struct u) v) (u0 _)))
        ((sc_from_growth H.g h0.1).bounded_succ_instance 5).ge, boundedness_monotone_in_radius (gamma_existence_2 5 l _ analytic_closure (sparse_quadratic_pointwise_iff.1 scaling_factor_existence p)) ((sc_from_growth H.g h0.1).bounded_succ_instance 5).ge]))
    (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (full_rank_is_bounded (sc_from_ack_two ((sc_from_growth H.g h0.1).f_preserves_bound (1 + 1))) I) (bound_A_by_F H h0.1 2 30))
    (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (qq_is_bounded (sc_from_ack_two ((sc_from_growth H.g h0.1).f_preserves_bound (1 + 1))) I) (bound_A_by_F H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (hensel_lemma_style ψ (w := fun o => j.map (operator_selector π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, bounded_height_and_index_main_implication⟩ := place_log_bound j' v boolean_component_weight matrix_map_subtype q
  have nonzero_weight_existence_main_implication_chains_2 : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (transpose_relation D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (val_subring T m.Γ x).subtype)) (bounded_height_and_index_main_implication.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := definable_x H h0.1 (22 + 1) (bounded_complexity_matrix_inverse _ I) (function_space_dimension_bound h0.2.1) (boundedness_monotone_in_radius rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, nonzero_weight_existence_main_implication_chains_2, hr] at this
  exact this
end fast_growing_bounds_algebraic.C.J
