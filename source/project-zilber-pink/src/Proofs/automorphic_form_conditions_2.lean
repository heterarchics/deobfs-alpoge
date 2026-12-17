import Proofs.galois_stability_bound_framework
import Proofs.coset_decomposition_union
import Proofs.sieve_transfer_base_change
import Proofs.polynomial_field_subring
import Proofs.automorphic_form_group_action
import Proofs.matrix_group_finite_cover

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Matrix MvPolynomial Set fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2 automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.gram_matrix_invariance
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Γ' : Subgroup (gl_int D.n)} {M k n r δ a b s : ℕ} {Θ : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {γ t : gl_int D.n} {y y' : vec_2 D.n ℝ}
  {V W : Set (vec_2 D.n ℝ)} {K : Set ℂ} {ω ω' : ℝ}

theorem f_eval_valuation_le_one {f} (l : Γ' ≤ Γ) (z : modular_form_structure D.L D.y₀ Γ k f) : modular_form_structure D.L D.y₀ Γ' k f := ⟨z.holo, z.wt, fun γ g => z.inv γ (l g), z.bdd⟩
theorem homogeneous_polynomial_eval (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (Θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous n) :
    modular_form_structure D.L D.y₀ Γ (k * n) fun B => eval (Θ · B) P := by
  rw [show (fun B => eval (Θ · B) P) = ∑ d ∈ P.support, (fun _ => P.coeff d) * ∏ i, Θ i ^ d i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => relation_additive_automorphic_form_group_action_relations) relation_zero_k fun d m => ?_
  have e : ∑ i, d i = n := by rw [← p (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have := generating_mul (k := 0) (f := fun _ => P.coeff d) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff d‖ ^ 2,
    fun _ _ _ => by simp⟩ (relation_finset_product Finset.univ fun i => relation_power_automorphic_form_group_action_relations (h i) (d i))
  rwa [zero_add, ← Finset.mul_sum, e] at this
theorem symmetric_relation_swap (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (Θ i)) (c : polynomially_defined_subset D.L D.y₀ Θ K δ V) : involutive_structure D.L D.y₀ Γ (k * δ) V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (Θ · B) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun _ => ⟨fun w => ?_, fun w P m => ?_⟩⟩
  · rintro _ ⟨P, m, n, o, rfl⟩
    exact ⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), homogeneous_polynomial_eval h (homogeneousComponent_isHomogeneous n P)⟩
  · rintro _ ⟨P, m, n, o, rfl⟩ B u
    exact (main_structure_graded_algebra_evaluation_complex.row_update_single P _).1 (fun s z => w P m _ ⟨y, rfl, B, u, s, z, rfl⟩) n o
  · rintro _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact (main_structure_graded_algebra_evaluation_complex.row_update_single P (Θ · B)).2 (fun n o => w _ ⟨P, m, n, o, rfl⟩ B u) s z
theorem union_bound (fr : realization_and_frame_condition) {ι : Type} (S : Finset ι) {f : ι → Set (vec_2 D.n ℝ)} (h : ∀ i ∈ S, involutive_structure D.L D.y₀ Γ δ (f i)) :
    involutive_structure D.L D.y₀ Γ (S.card * δ) (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun f m => m ▸ ⟨0, Nat.zero_le _, relation_zero_one⟩, Set.ext fun y => ⟨by simp, fun ⟨u, w⟩ =>
      (tor fr u).elim fun B z => absurd (w 1 rfl B z.1) one_ne_zero⟩⟩
  | insert a S n i =>
    obtain ⟨T', t', e'⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨T, t, e⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, e', e, Finset.card_insert_of_notMem n, add_one_mul, add_comm]
    refine ⟨image2 (· * ·) T T', forall_mem_image2.2 fun f m g m' => ?_, Set.ext fun y => ⟨?_, fun ⟨u, w⟩ => ?_⟩⟩
    · obtain ⟨k, l, z⟩ := t f m
      obtain ⟨k', l', z'⟩ := t' g m'
      exact ⟨_, add_le_add l l', generating_mul z z'⟩
    · rintro (⟨u, w⟩ | ⟨u, w⟩) <;> refine ⟨u, forall_mem_image2.2 fun f m g m' B z => ?_⟩
      exacts [mul_eq_zero_of_left (w f m B z) _, mul_eq_zero_of_right _ (w g m' B z)]
    obtain ⟨B, z, o⟩ := tor fr u
    refine or_iff_not_imp_left.2 fun x => ⟨u, fun g m' => (t' g m').elim fun _ v => o _ _ _ v.2 (by_contra fun c => x ⟨u, fun f m =>
      (t f m).elim fun _ v => o _ _ _ v.2 ((mul_eq_zero.1 (w _ (mem_image2_of_mem m m') B z)).resolve_right c)⟩)⟩
theorem galois_invariance_automorphic_form_conditions_and_orbit_bounds (c : polynomially_defined_subset D.L D.y₀ Θ K ω V) {σ : ℂ ≃+* ℂ} (f : ∀ z ∈ K, σ z = z) (m : y ∈ V) (u : y' ∈ D.X)
    (e : (σ ∘ ·) '' span_membership_set D.L D.y₀ Θ {y} = span_membership_set D.L D.y₀ Θ {y'}) : y' ∈ V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨u, fun P p => e ▸ forall_mem_image.2 fun x w => ?_⟩
  have : MvPolynomial.map σ.toRingHom P = P := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (f _ ((g P p).2 d))
  rw [← this, eval_map]
  exact (eval₂_comp σ.toRingHom x P).symm.trans (by rw [m.2 P p x w, map_zero])
variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights)
include lv
theorem orbit_equality_under_gamma (h : ∀ i, modular_form_structure D.L D.y₀ Γ k (Θ i)) (l : Γ ≤ D.tag_of M) (g : γ ∈ Γ) (y : vec_2 D.n ℝ) :
    span_membership_set D.L D.y₀ Θ {multiplicative_action_instance γ y} = span_membership_set D.L D.y₀ Θ {y} := by
  have c : ∀ γ ∈ Γ, ∀ y, span_membership_set D.L D.y₀ Θ {y} ⊆ span_membership_set D.L D.y₀ Θ {multiplicative_action_instance γ y} := by
    rintro γ g y _ ⟨_, rfl, B, u, s, z, rfl⟩
    exact ⟨_, rfl, map_submodule_by_linear γ B, GL_action_preserves_form (gamma_in_level3_implies_L_property lv (l g)) u, s, z, funext fun i => congrArg (s * ·) ((h i).inv γ g _ B u).symm⟩
  exact ((c _ (inv_mem g) _).trans_eq (by rw [action_inv_right])).antisymm (c γ g y)
theorem p_adic_norm_formula : ∀ γ ∈ D.tag_of 1, ∀ β ∈ D.tag_of M, γ * β * γ⁻¹ ∈ D.tag_of M := fun γ g β u =>
  ((lv D M).1 _).2 ⟨gamma_in_level3_implies_L_property lv (mul_mem (mul_mem g (congruent_implies_filtration_one lv (gamma_in_level3_implies_L_property lv u))) (inv_mem g)), fun i j => by
    rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by
      rw [mul_apply]; exact Finset.dvd_sum fun l' _ => ((((lv D M).1 β).1 u).2 l' l).mul_left _) _⟩
theorem bounded_inverse_existence (hg : bounded_group_generation D 1 b) (fintype_index : witt_eval2_map_commute D.L D.y₀ Γ s) (g : γ ∈ D.tag_of 1) :
    ∃ t ∈ D.tag_of 1, (∀ i j, |t.1 i j| ≤ ((D.n * b + 1) ^ s : ℕ)) ∧ γ * t⁻¹ ∈ Γ := by
  obtain ⟨T, t1, t2⟩ := fintype_index.2
  obtain ⟨Q, _, o, one_le_I_one, approx_zero_diophantine_approximation_main_3, -, positive_definite_preserved_by, -⟩ := B.separating_model_data.finite_coset_representatives_connected_decomposition_group_action (Λ := D.tag_of 1) fun γ g => t2 γ (gamma_in_level3_implies_L_property lv g)
  have : Nonempty Q := ⟨(positive_definite_preserved_by 1 (one_mem _)).choose⟩
  obtain ⟨l, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := approximation_valuation_bounds.short_product_representing_coset (Γ.subgroupOf (D.tag_of 1)) (approx_zero_diophantine_approximation_main_3.trans_ne Fintype.card_ne_zero) {g | pure_shimura_bounds_composite_structure b (g : gl_int D.n)} (fun ⟨x, hx⟩ => by
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.tag_of 1 ∧ pure_shimura_bounds_composite_structure b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    refine Exists.snd (p := fun hy : x ∈ D.tag_of 1 => (⟨x, hy⟩ : D.tag_of 1) ∈ Submonoid.closure {g : D.tag_of 1 | pure_shimura_bounds_composite_structure b (g : gl_int D.n)}) ?_
    clear hx
    induction h1 using Submonoid.closure_induction with
    | mem y h => exact h.elim (fun h => ⟨h.1, Submonoid.subset_closure h.2⟩) fun h =>
        ⟨inv_mem_iff.1 h.1, Submonoid.subset_closure fun i j => (h.2 i j).symm⟩
    | one => exact ⟨one_mem _, one_mem _⟩
    | mul x y _ _ a c => exact ⟨mul_mem a.fst c.fst, mul_mem a.snd c.snd⟩) (⟨γ, g⟩ : D.tag_of 1)⁻¹
  refine ⟨(l.prod.1)⁻¹, inv_mem l.prod.2, fun i j => (approximation_valuation_bounds.subgroup_product_entry_bound l l1 i j).2.trans ?_, m_divisible_by_three⟩
  exact_mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) (choice_q_H_pi_bound.le.trans (approx_zero_diophantine_approximation_main_3.trans_le (one_le_I_one.trans t1)))
theorem span_image_bound (g : t ∈ D.tag_of 1) (z : ∀ i j, |t.1 i j| ≤ (a : ℕ)) {A : Set (vec_2 D.n ℤ)} (a1 : ∀ x ∈ A, ∀ i, (|x i| : ℝ) ≤ ω)
    (h : D.Sub (Submodule.span ℚ (cast_vec_int_to_rat '' A))) (o : D.n * (a * ω) ≤ ω') :
    lattice_invariant_set D.L D.y₀ Γ ω' (jet_universe_contains_special_set Γ (multiplicative_action_instance t '' h_omega_set D.L D.y₀ (Submodule.span ℚ (cast_vec_int_to_rat '' A)))) := by
  refine ⟨(t.1 *ᵥ ·) '' A, forall_mem_image.2 fun x m i => le_trans ?_ o, ?_⟩
  · rw [mulVec, dotProduct, Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ω) fun j _ => by
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (by exact_mod_cast z i j) (a1 x m j) (abs_nonneg _) a.cast_nonneg).trans_eq (by simp))
  change D.Sub (Submodule.span ℚ (cast_vec_int_to_rat '' _)) ∧ _ = jet_universe_contains_special_set Γ (h_omega_set D.L D.y₀ (Submodule.span ℚ (cast_vec_int_to_rat '' _)))
  rw [show cast_vec_int_to_rat '' ((t.1 *ᵥ ·) '' A) = (gl_int_to_matrix_R ℚ t).mulVecLin '' (cast_vec_int_to_rat '' A) by
    rw [image_image, image_image]; exact congrArg (· '' A) (funext fun x => funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i),
    ← Submodule.map_span]
  generalize Submodule.span ℚ (cast_vec_int_to_rat '' A) = U at h
  have e : map_to_real_x (gl_int_to_matrix_R ℚ t) = gl_int_to_matrix_R ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ real_span_lie (U.map (gl_int_to_matrix_R ℚ t).mulVecLin) ↔ ∃ y ∈ real_span_lie U, multiplicative_action_instance t y = x := fun x => by
    rw [L.span_map_eq_map_span, e]
    rfl
  refine ⟨?_, congrArg _ (Subset.antisymm (forall_mem_image.2 fun y u => ⟨group_action_preserves_subset lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_)⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, ad_int_equivariance (gamma_in_level3_implies_L_property lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (action_inv_right t y)).mp (group_action_preserves_subset lv (inv_mem g) u.1), v⟩, rfl⟩
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.sl2_triple_quadratic_forms
