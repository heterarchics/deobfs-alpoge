import Proofs.bounded_degree_polynomial_factorization
import Proofs.bounded_monic_evaluation
import Proofs.affine_vanishing_domain
import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.field_extension_existence
open Polynomial fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open almost_complex_lattice_automorphic.galois_analytic_division_framework.B (ev_homogeneous_scaling)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def predicate_from_base_condition : A[X] := ∑ i, monomial (e i) (v i)
theorem graded_poly_map_scales (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (predicate_from_base_condition e v).map φ = C s * predicate_from_base_condition e u := by
  simp only [predicate_from_base_condition, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem graded_poly_coeff_at_exponent (i : κ) : (predicate_from_base_condition e v).coeff (e i) = v i := by classical simp [predicate_from_base_condition, coeff_monomial, k.eq_iff]
theorem graded_poly_nonzero_valuation_subring_factorization {v : κ → A} (h : ∃ i, v i ≠ 0) : predicate_from_base_condition e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← graded_poly_coeff_at_exponent v k i, z, coeff_zero])
end
variable {T T' : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (m' : T'.main_structure_graded_algebra_evaluation_complex) (L : lifting_condition_integrality_embedding_bounded T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem eigenvalue_scaling_implies_weight_j (g : field_data ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.cyclic_vector_property_cartan_subalgebra_spectral j f := by
  have : T'.indicator_nnreal_module_map_teichmuller f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((graded_map_eval_spec f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := graded_map_coeff_is_graded f j
  rwa [this, coeff_monomial_same] at k
theorem index_map_apply (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * variable_radius_two m (L.l x) i := ((L.ev.2 a 1 _ (m.integer_matrix_one i)).2 x).trans (by rw [pow_one]; rfl)
theorem log_ratio_expr (a i) : T'.cyclic_vector_property_cartan_subalgebra_spectral L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.integer_matrix_one i)).1
def root_set_union : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = variable_radius_two m' x ∧ (predicate_from_base_condition e (variable_radius_two m (L.l x))).eval (v (.inr ())) = 0}
def int_vec_to_rat : MvPolynomial (m'.κ ⊕ Unit) algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem map_aeval_eq_eval (g x) : (int_vec_to_rat m' g).map (T'.ev x : T'.R →+* ℂ) = beta_characterization_via_ring_hom (variable_radius_two m' x) (g.map (algebraMap algebraic_closure_Q_in_C ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem am_maps_to_integer_ring {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (root_set_union m m' L e) ↔ ∀ x t, (predicate_from_base_condition e (variable_radius_two m (L.l x))).eval t = 0 → (beta_characterization_via_ring_hom (variable_radius_two m' x) g).eval t = 0 :=
  ⟨fun h x t q => (aeval_eval_commutes_valuation_subring_factorization _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [aeval_eval_commutes_valuation_subring_factorization, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem coeff_in_image_implies_surjective {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.span_implies m'.Γ) : ∃ f, int_vec_to_rat m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, int_vec_to_rat, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := algebraic_closure_Q_in_C)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem le_exp_sub_one (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (root_set_union m m' L e), beta_characterization_via_ring_hom (variable_radius_two m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = predicate_from_base_condition Fin.val (L.s · x) * predicate_from_base_condition e (variable_radius_two m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * predicate_from_base_condition e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, predicate_from_base_condition, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, graded_poly_map_scales _ _ (T'.ev x : T'.R →+* ℂ) (index_map_apply m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := coeff_in_image_implies_surjective m' fx
  replace z : ∀ x, beta_characterization_via_ring_hom (variable_radius_two m' x) (f.map (algebraMap algebraic_closure_Q_in_C ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← map_aeval_eq_eval, z, Polynomial.map_prod]
  refine ⟨_, (am_maps_to_integer_ring m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (rho_ev_commute (γ j).1 y), q]
    exact mul_ne_zero (graded_poly_nonzero_valuation_subring_factorization Fin.val_injective (L.block_to_move_alt _)) (graded_poly_nonzero_valuation_subring_factorization k (m.zeta_one_nonzero _))
theorem block_to_move_alt (g : field_data ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : nat_poly_bound_growth_bound_predicates^[8] (nat_poly_bound_growth_bound_predicates^[8] (nat_poly_bound_growth_bound_predicates^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (root_set_union m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (root_set_union m m' L e) | analytic_path_structure R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.cyclic_vector_property_cartan_subalgebra_spectral ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * variable_radius_two m (L.l ξ) i ∧
      eigenframe_def D (variable_radius_two m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, l_fixes_vector_c⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (root_set_union m m' L e) | analytic_path_structure R f}, beta_characterization_via_ring_hom (variable_radius_two m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := le_exp_sub_one m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (beta_characterization_via_ring_hom (variable_radius_two m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := index_var f2 l_fixes_vector_c
  obtain ⟨⟨j, ring_int_embedding⟩, a, a0⟩ := And.intro (m'.zeta_one_nonzero y) (L.block_to_move_alt ξ)
  have span_inclusion : ∀ (s : ℂˣ) x, variable_radius_two m' (s • x) = s.1 • variable_radius_two m' x := fun s x => funext (ev_smul_eq_mul_valuation_integral_closure_galois s x)
  have pm := fun a x => graded_poly_map_scales e _ (T'.ev x : T'.R →+* ℂ) (index_map_apply m L a · x)
  have embed_to_r_vector := fun a (s : ℂˣ) => (graded_poly_map_scales e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => ev_homogeneous_scaling (log_ratio_expr m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (graded_poly_map_scales e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (graded_poly_nonzero_valuation_subring_factorization k (m.zeta_one_nonzero _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have h_main_conjunction := mv_poly_height_bound_mono (mv_poly_height_bound_pow ((c'.trans (R_le_iterated_F 8 _)).trans (R_le_iterated_F 8 _)) (mv_poly_height_bound_mul (c'.trans (R_le_iterated_F 8 _)) (mv_poly_height_bound_pow c' (variable_satisfies (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (mv_poly_height_bound_mono p1 ((Nat.le_add_right R 2).trans (R_le_iterated_F 8 _))) ((Nat.le_add_left 2 R).trans (R_le_iterated_F 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (R_le_iterated_F 8 _)).trans (R_le_iterated_F 8 _))) d
  obtain ⟨G, gb_result⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap algebraic_closure_Q_in_C ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := h_main_conjunction.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have gl_int_to_matrix_R : ∀ x, (int_vec_to_rat m' G).map (T'.ev x : T'.R →+* ℂ) = (C (variable_radius_two m' x j) ^ (R + 1 - δ) * beta_characterization_via_ring_hom (variable_radius_two m' x) f) ^ n := fun x => by
    rw [map_aeval_eq_eval, gb_result]; simp [beta_characterization_via_ring_hom]
  rw [← gb_result] at h_main_conjunction
  have dvd_map := root_multiplicity_power_divisibility P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (variable_radius_two m' ξ j) ^ (R + 1 - δ) * beta_characterization_via_ring_hom (variable_radius_two m' ξ) f) fun t z => by
      rw [eval_mul, pow_four_le_two_pow _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, index_three⟩ := L.block_to_move_alt (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (embed_to_r_vector b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left index_three] at this
      exact (congrArg (fun u => (beta_characterization_via_ring_hom u _).eval t) (span_inclusion (.mk0 s s0) ξ)).symm.trans ((am_maps_to_integer_ring m m' L e).1 f1 _ t this)
  rw [← gl_int_to_matrix_R] at dvd_map
  choose H d_n_times_sum_squared_plus_one using fun i => kron_id T'.Ω g dvd_map (e i)
  simp only [graded_poly_coeff_at_exponent _ k] at d_n_times_sum_squared_plus_one
  obtain ⟨h, dvd_map⟩ := dvd_map
  have mem_H_iff_fixed := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (d_n_times_sum_squared_plus_one i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((mem_H_iff_fixed i ξ).trans ((congrArg _ dvd_map).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have conjunction_prop_special_vectors_and_weights := (gl_int_to_matrix_R y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 ring_int_embedding)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show int_vec_to_rat m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := predicate_from_base_condition e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← d_n_times_sum_squared_plus_one]
      simp only [predicate_from_base_condition, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at conjunction_prop_special_vectors_and_weights
    exact conjunction_prop_special_vectors_and_weights (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨eigenvalue_scaling_implies_weight_j g fun s => ?_, by rw [hx, index_map_apply]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((embed_to_r_vector a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [mem_H_iff_fixed, embed_to_r_vector, mul_mul_mul_comm, mem_H_iff_fixed, gl_int_to_matrix_R, gl_int_to_matrix_R, span_inclusion, two_pow_le_ack_three, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, ev_homogeneous_scaling (log_ratio_expr m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := coeff_product_vanishing_valuation_subring_factorization h_main_conjunction ((map_aeval_eq_eval m' G ξ).symm.trans_ne (dvd_map.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (dvd_map.symm.trans (map_aeval_eq_eval m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (R_le_iterated_F 8 _)).trans (R_le_iterated_F 8 _)).trans (R_le_iterated_F 8 _)).trans d)) h0
    rwa [coeff_map, graded_poly_coeff_at_exponent _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : field_data ξ) {N b : ℕ} (index_three : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.cyclic_vector_property_cartan_subalgebra_spectral b (W a i) ∧ T'.ev ξ (W a i) = s * variable_radius_two m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : lifting_condition_integrality_embedding_bounded T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.zeta_one_nonzero (L.l y)
  choose α a0 using L.block_to_move_alt
  let Λ (a) : T.R →ₐ[algebraic_closure_Q_in_C] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.indicator_nnreal_module_map_teichmuller
  have ev : ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (graded_map_of_graded_component d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have int_weight_to_lie : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.integer_matrix_one i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, index_map_apply, (h a i).2, (L.ev.2 u j f d).2]; ring
  have w_is_grade_zero : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, index_map_apply]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have h_homogeneous_psi : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.infl_bound_via_A (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (int_weight_to_lie a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.to_onnf_abbrev f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.all_elements_integral (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_homogeneous_psi ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := dc_condition.monic_scaled_root_divisibility (.id _) p (fun z => w_is_grade_zero ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (w_is_grade_zero ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[algebraic_closure_Q_in_C] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => h_homogeneous_psi _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have eval_mv_poly_map : ∀ a j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / variable_radius_two m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (w_is_grade_zero y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, index_map_apply, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := variable_radius_two m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have scalar_mul_preserves_valuation := fun a i => g ((el a _).trans (int_weight_to_lie a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨index_three, fun a j f d => ⟨eigenvalue_scaling_implies_weight_j g fun t => mul_left_cancel₀ ((ev_homogeneous_scaling (trace_power_mul_index (log_ratio_expr m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (w_is_grade_zero ξ j))) ?_, eval_mv_poly_map a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (scalar_mul_preserves_valuation a i).symm⟩⟩
  · rw [id a j f d, ev_homogeneous_scaling (mul_reverses_order (trace_power_mul_index (h a _).1 j) (L.ev.2 _ j f d).1), ev_homogeneous_scaling (trace_power_mul_index (log_ratio_expr m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← scalar_mul_preserves_valuation, eval_mv_poly_map a 1 _ (m.integer_matrix_one i), z, pow_one, zero_mul]
end fast_growing_bounds_algebraic.M.field_extension_existence
