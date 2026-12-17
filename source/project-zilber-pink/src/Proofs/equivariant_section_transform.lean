import Proofs.derivation_wronskian_galois
import Proofs.lattice_inverse_pair
import Proofs.valuation_ring_lift

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dc_condition
open Polynomial almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.galois_analytic_division_framework almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open matrix_degree_bounded (transpose_2 le_pow_base_bound map_int_to_rat)
open G (theta_submodule mk block_embed action_membership extend_by_zero_on_subtype)

variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) {F F' : T.X → ℂ} {j : ℕ} {y : vec_2 D.n ℝ}

theorem grow_function {f : ℕ → vec_2 D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.tempered_analytic_functions) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y))

theorem proj_mem_domain (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem c_vertex_element (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1

theorem extend_from_agreement_on_sections (a : parabolic_automorphism_structure j F) (b : parabolic_automorphism_structure j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := c_vertex_element o x
  rw [k, a, b, e _ (proj_mem_domain o x)]

theorem equiv_class_closed_under_group_action (a : parabolic_automorphism_structure j F) (g : T.G) : parabolic_automorphism_structure j fun x => F (g • x) := fun s x => by
  simp only [T.mapped_G_satisfies_condition]; exact a s _

theorem mat_is_domain_homomorphism (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem measure_m_equals_opaque_constant (a : parabolic_automorphism_structure j F) (g : T.G) (h : y ∈ D.X) : D.twisted_determinant (le_pow_base_bound (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (transpose_2 (o.mat g) y)) = D.twisted_determinant (le_pow_base_bound (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem lw_from_8 {γ : gl_int D.n} {g : T.G} (e : o.mat g = map_int_to_rat γ.1) : le_pow_base_bound (o.mat g) = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ ∧ ∀ y, transpose_2 (o.mat g) y = multiplicative_action_instance γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ)⟩

def eval_at_point_derivation_wronskian_galois_invariance (x : T.X) : (theta_submodule D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, proj_mem_domain o x⟩) (c_vertex_element o x).choose.1
include m

theorem eval_at_scalar_section (s : ℂˣ) (h : y ∈ D.X) (P : (theta_submodule D)[X]) : eval_at_point_derivation_wronskian_galois_invariance o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : theta_submodule D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.derivative_injectivity (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((c_vertex_element o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : theta_submodule D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.integer_matrix_one (I 0) _ (o.sec y), pow_one] using k.symm))

theorem eval_monomial_derivation_wronskian_galois_invariance (a : theta_submodule D) : parabolic_automorphism_structure j (eval_at_point_derivation_wronskian_galois_invariance o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), eval_at_point_derivation_wronskian_galois_invariance o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := c_vertex_element o x
    rw [k, smul_smul]
    simp only [eval_at_scalar_section o m _ (proj_mem_domain o x), eval₂_monomial, Units.val_mul]
    ring
  · have := eval_at_scalar_section o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : parabolic_automorphism_structure j F) (b : (fun y => F (o.sec y)) ∈ D.tempered_analytic_functions) : ∃ P, ∀ x, eval_at_point_derivation_wronskian_galois_invariance o x P = F x :=
  ⟨_, extend_from_agreement_on_sections o (eval_monomial_derivation_wronskian_galois_invariance o m (mk b)).1 a (eval_monomial_derivation_wronskian_galois_invariance o m (mk b)).2⟩

theorem polynomial_section_restriction_in_class (P : (theta_submodule D)[X]) : (fun y => eval_at_point_derivation_wronskian_galois_invariance o (o.sec y) P) ∈ D.tempered_analytic_functions :=
  membership_preserved_on_X (action_membership (P.eval 1)) fun y h => by
    have := eval_at_scalar_section o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (extend_by_zero_on_subtype _ h).symm

theorem eval_injective_derivation_wronskian_galois_invariance (P Q : (theta_submodule D)[X]) (e : ∀ x, eval_at_point_derivation_wronskian_galois_invariance o x P = eval_at_point_derivation_wronskian_galois_invariance o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : theta_submodule D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((eval_at_scalar_section o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (eval_at_scalar_section o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem core_morphism_map (f : T.R) : ∃ P, ∀ x, eval_at_point_derivation_wronskian_galois_invariance o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
  choose P e using fun j => (T.cocycle_ray_open (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.theta_specialization M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.good_element_structure_graded_factorization_step) {C : D.galois_descent_data_approximation_admissibility} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem co_exp_ad_eq_xi (g : T.G) (P : (theta_submodule D)[X]) : ∃ Q, ∀ x, eval_at_point_derivation_wronskian_galois_invariance o x Q = eval_at_point_derivation_wronskian_galois_invariance o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.matrix_entry_bound_conjTranspose D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (equiv_class_closed_under_group_action (eval_monomial_derivation_wronskian_galois_invariance o m a).1 g⁻¹) (membership_preserved_on_X (G.pullback_preserves_function_class_galois_transfer_and_transition_matrices c c Y.hc Y.ce (mat_is_domain_homomorphism o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := symplectic_family_condition D) (pow_mem (evaluation_map_well_defined Y.cn (le_pow_base_bound (o.mat g))) (T.k * j)) (polynomial_section_restriction_in_class o m (monomial j a)))) fun y h => ?_)
    have := (measure_m_equals_opaque_constant o (equiv_class_closed_under_group_action (eval_monomial_derivation_wronskian_galois_invariance o m (j := j) a).1 g⁻¹) g (y := transpose_2 (o.mat g⁻¹) y) ((mat_is_domain_homomorphism o g⁻¹).2 y h)).2
    rw [← G.hom_composition_action, ← map_mul, mul_inv_cancel, map_one, G.hom_identity_action] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem mem_gamma_iff_matrix_is_char_series (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.tag_of g

include p in
theorem int_valuation (a : parabolic_automorphism_structure j F) (b : (fun y => F (o.sec y)) ∈ D.tempered_analytic_functions) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.theta_specialization M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (map_int_to_rat γ.1)).2 (G.matrix_inverse_pair.mul_preservation (β := map_int_to_rat γ⁻¹.1) ⟨(G.group_element_gives_hom u).2.2, (G.group_element_gives_hom (inv_mem u)).2.2,
      by rw [← G.mul_integral_extension_automorphism_2, inv_mul_cancel]; exact L.gl_int_to_matrix_R_one, by rw [← G.mul_integral_extension_automorphism_2, mul_inv_cancel]; exact L.gl_int_to_matrix_R_one⟩)
    have := (measure_m_equals_opaque_constant o a g h).2
    rwa [(lw_from_8 o e).1, (lw_from_8 o e).2, k g ((mem_gamma_iff_matrix_is_char_series o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, extend_from_agreement_on_sections o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem embed_to_r_vector {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, eval_at_point_derivation_wronskian_galois_invariance o (a • y) P = eval_at_point_derivation_wronskian_galois_invariance o y P) ∧ eval_at_point_derivation_wronskian_galois_invariance o (g • x) P ≠ eval_at_point_derivation_wronskian_galois_invariance o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (gl_int D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.tag_of M ∧ ∃ a ∈ A, o.mat a = map_int_to_rat γ.1 :=
    ⟨D.tag_of M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.embed_to_r_vector D Λ fun γ h => transfer_structure_congruence.set_antitone_in_M (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, f_i_nonzero⟩ := s _ (proj_mem_domain o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (proj_mem_domain o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((lw_from_8 o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.mapped_G_satisfies_condition, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := eval_monomial_derivation_wronskian_galois_invariance o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, eval_at_point_derivation_wronskian_galois_invariance o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, eval_at_point_derivation_wronskian_galois_invariance o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := c_vertex_element o x
    rw [show eval_at_point_derivation_wronskian_galois_invariance o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (eval_at_point_derivation_wronskian_galois_invariance o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (proj_mem_domain o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => extend_from_agreement_on_sections o (equiv_class_closed_under_group_action e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (f_i_nonzero _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (mem_gamma_iff_matrix_is_char_series o m i a).1 (l h)
  obtain ⟨z, k⟩ := measure_m_equals_opaque_constant o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (transpose_2 (o.mat a) y) ((mat_is_domain_homomorphism o a).2 y t), e2 y t, (lw_from_8 o e).1, (lw_from_8 o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def baker_campbell_householder (reflection_fixes_v : analytic_division_lemma) : evaluation_structure_derivation_wronskian_galois_invariance m where
  H := (theta_submodule D)[X]
  dom := have := G.affine_set Y (D := D); inferInstance
  p_adic_norm_formula := have := G.affine_set Y (D := D); have := G.p_adic_norm_formula (Y.matrix_entry_bound_conjTranspose D).choose Y reflection_fixes_v; inferInstance
  ev := eval_at_point_derivation_wronskian_galois_invariance o
  inj := eval_injective_derivation_wronskian_galois_invariance o m
  to_onnf_abbrev P := ⟨_, _, fun j => (eval_monomial_derivation_wronskian_galois_invariance o m (P.coeff j)).1, P.as_sum_range⟩
  inc := core_morphism_map o m
  co_exp_ad_eq_xi := co_exp_ad_eq_xi o m Y
  full _ P a := int_valuation o m p i a (polynomial_section_restriction_in_class o m P)
  embed_to_r_vector _ l x _ := embed_to_r_vector o m Y i l x

omit o m p i in
theorem algebraic_structure_exists (Y : G.good_element_structure_graded_factorization_step) (reflection_fixes_v : analytic_division_lemma) : existence_of_extension_with_monic_polynomial_valuation_frobenius_approximation := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : evaluation_structure_derivation_wronskian_galois_invariance m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.tempered_analytic_functions) ∧
      ∀ j F, parabolic_automorphism_structure j F → (fun y => F (o.sec y)) ∈ D.tempered_analytic_functions → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨baker_campbell_householder o m Y p i reflection_fixes_v, polynomial_section_restriction_in_class o m, fun _ _ => mono o m⟩
  refine ⟨h.iterated_power_tower_bounded_height_finiteness, h.product_height, h.ext, h.lift_factorization_existence o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(membership_preserved_on_X (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := grow_function (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.factorization_exponent_stability_result (p1.map (h.iterated_power_tower_bounded_height_finiteness.ev (o.sec y) : h.iterated_power_tower_bounded_height_finiteness.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.lie_algebra_data) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.lie_algebra_data) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dc_condition
